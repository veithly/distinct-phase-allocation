"""Independent exhaustive placement oracle for the public library and CLI."""
from itertools import product
import json
from math import lcm
from pathlib import Path
import random
import subprocess
import sys
import unittest

from phase_cover import phase_costs, optimize


def literal(q, strips, points, placement):
    return sum(w for n, w in points
               if any(n % q == a and n % d == r
                      for a, (d, r) in zip(placement, strips)))


def brute(q, strips, points, allowed):
    masses = [literal(q, strips, points, phases) for phases in product(*allowed)]
    return (min(masses), max(masses)) if masses else (None, None)


class PhaseCoverTest(unittest.TestCase):
    def verify_case(self, period, q, strips, points, allowed):
        costs = phase_costs(period, q, strips, points)
        expected = brute(q, strips, points, allowed)
        for mode, target in zip((False, True), expected):
            result = optimize(costs, allowed, maximize=mode)
            if target is None:
                self.assertIsNone(result)
            else:
                self.assertEqual(result.mass, target)
                self.assertEqual(len(result.phases), len(strips))
                self.assertTrue(all(a in xs for a, xs in zip(result.phases, allowed)))
                self.assertEqual(literal(q, strips, points, result.phases), target)
        for a, row in enumerate(costs):
            for mask, value in enumerate(row):
                selected = [strip for j, strip in enumerate(strips) if mask & (1 << j)]
                self.assertEqual(value, literal(q, selected, points, [a] * len(selected)))

    def test_exhaustive_tiny_binary_weights(self):
        p, q = 2, 3
        strips = ((1, 0), (2, 1))
        allowed_sets = [tuple(a for a in range(q) if bits & (1 << a)) for bits in range(1 << q)]
        for bits in range(1 << (p * q)):
            points = [(n, 1) for n in range(p * q) if bits & (1 << n)]
            for allowed in product(allowed_sets, repeat=2):
                self.verify_case(p, q, strips, points, allowed)

    def test_seeded_crt(self):
        rng = random.Random(240361)
        for _ in range(384):
            q = rng.choice([2, 3, 4, 5, 7, 8])
            ds = {2: [1, 3, 5], 3: [1, 2, 4], 4: [1, 3, 5], 5: [1, 2, 3],
                  7: [1, 2, 3, 4, 6], 8: [1, 3, 5]}[q]
            strips = [(d, rng.randrange(d)) for d in rng.choices(ds, k=rng.randrange(6))]
            allowed = [[a for a in range(q) if rng.randrange(6)]
                       for _ in strips]
            p = lcm(*(d for d, _ in strips))
            points = [(n, rng.randrange(100)) for n in range(p * q) if rng.randrange(3) == 0]
            if points:
                n, _ = points[-1]
                points.extend([(n, 2**160 + rng.randrange(1000)), (n, 0)])
            self.verify_case(p, q, strips, points, allowed)

    def test_t_bound_is_sharp_for_global_maximum(self):
        p, q = 6, 5
        strips = [(1, 0), (2, 0), (3, 0), (6, 0)]
        points = [(n, 1) for n in range(p*q) if n % p == 0]
        allowed = [range(q)] * len(strips)
        self.verify_case(p, q, strips, points, allowed)
        costs = phase_costs(p, q, strips, points)
        self.assertEqual(optimize(costs, allowed, True).mass, 4)
        self.assertEqual(optimize(costs[:3], [range(3)] * len(strips), True).mass, 3)

    def test_arbitrary_cost_tables(self):
        # Winner compression only uses additivity across distinct phases,
        # not monotonicity or nonnegativity of individual block costs.
        rng = random.Random(917)
        for _ in range(512):
            q, t = rng.randrange(1, 13), rng.randrange(1, 5)
            costs = [[0] + [rng.randrange(-20, 21) for _ in range((1 << t) - 1)]
                     for _ in range(q)]
            allowed = [tuple(a for a in range(q) if rng.randrange(4)) for _ in range(t)]
            def score(placement):
                return sum(costs[a][sum(1 << j for j, aa in enumerate(placement) if a == aa)]
                           for a in set(placement))
            masses = [score(x) for x in product(*allowed)]
            for maximize, select in ((False, min), (True, max)):
                result = optimize(costs, allowed, maximize)
                if masses:
                    self.assertEqual(result.mass, select(masses))
                    self.assertEqual(score(result.phases), result.mass)
                else:
                    self.assertIsNone(result)

    def test_deterministic_ties(self):
        costs = [[0, 1, 1, 1] for _ in range(4)]
        first, reversed_ = ([0, 1, 2, 3], [3, 2, 1, 0])
        for order in (first, reversed_):
            lo = optimize(costs, [order, order])
            hi = optimize(costs, [order, order], maximize=True)
            self.assertEqual((lo.mass, lo.phases), (1, (0, 0)))
            self.assertEqual((hi.mass, hi.phases), (2, (0, 1)))
        zeros = [[0, 0, 0, 0] for _ in range(4)]
        for maximize in (False, True):
            self.assertEqual(optimize(zeros, [first, reversed_], maximize).phases, (0, 0))

    def test_invalid(self):
        for params in [(2, 2, [(1, 0)], [(0, 1)]),
                       (2, 3, [(3, 0)], [(0, 1)]),
                       (2, 3, [(2, 2)], [(0, 1)]),
                       (2, 3, [(2, 1)], [(0, -1)]),
                       (2, 3, [(2, 1)], [(6, 1)])]:
            with self.assertRaises(ValueError):
                phase_costs(*params)
        with self.assertRaises(ValueError):
            optimize([[0, 1]], [[1]])
        with self.assertRaises(ValueError):
            optimize([[0] * 512], [[0]] * 9)
        with self.assertRaises(ValueError):
            phase_costs(6, 5, [(1, 0)] * 9, [])

    def test_cli_file_and_stdin(self):
        base = Path(__file__).resolve().parent
        problem = json.loads((base / "example.json").read_text())
        command = [sys.executable, str(base / "phase_cover.py")]
        file_result = subprocess.check_output(command + [str(base / "example.json")], text=True)
        std_result = subprocess.check_output(command + ["--maximize"],
                                             input=json.dumps(problem), text=True)
        low = json.loads(file_result)
        self.assertEqual(low["mass"], 0)
        self.assertEqual(literal(problem["phase_modulus"], problem["strips"],
                                 problem["weighted_void"], low["phases"]), 0)
        high = json.loads(std_result)
        self.assertEqual(high["mass"], 15)
        self.assertEqual(literal(problem["phase_modulus"], problem["strips"],
                                 problem["weighted_void"], high["phases"]), 15)
        problem["allowed"][0] = []
        result = subprocess.check_output(command, input=json.dumps(problem), text=True)
        self.assertIsNone(json.loads(result))


if __name__ == "__main__":
    unittest.main()
