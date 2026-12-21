"""Exact weighted union of additive residue strips. Python 3.10+; stdlib only."""
from dataclasses import dataclass
from functools import cache
from heapq import nsmallest
from math import gcd
from typing import Iterable

MAX_STRIPS = 8


@dataclass(frozen=True)
class Optimum:
    mass: int
    phases: tuple[int, ...]



def phase_costs(period: int, q: int, strips: Iterable[tuple[int, int]],
                weighted_void: Iterable[tuple[int, int]]) -> list[list[int]]:
    """cost[a][B]: weighted uncovered union added by B at phase a.

    Each strip (d,r) means n=r (mod d), further restricted by n=a (mod q).
    weighted_void supplies (n,weight) within one complete period [0,period*q),
    enumerating only points not yet covered. Weights must be nonnegative integers.
    Missing points have zero weight; repeated weighted contributions are added.
    """
    strips = tuple(strips)
    if len(strips) > MAX_STRIPS:
        raise ValueError(f"at most {MAX_STRIPS} strips are supported")
    if period < 1 or q < 2 or gcd(period, q) != 1:
        raise ValueError("need positive period coprime to the new phase modulus")
    if any(d < 1 or period % d or not 0 <= r < d for d, r in strips):
        raise ValueError("strip needs a divisor of period and canonical residue")
    width = 1 << len(strips)
    full = width - 1
    hist = [[0] * width for _ in range(q)]
    for n, w in weighted_void:
        if not 0 <= n < period * q or type(w) is not int or w < 0:
            raise ValueError("point outside period or invalid weight")
        sig = sum(1 << j for j, (d, r) in enumerate(strips) if n % d == r)
        hist[n % q][sig] += w
    for row in hist:
        for j in range(len(strips)):
            bit = 1 << j
            for block in range(width):
                if bit & block:
                    row[block] += row[block ^ bit]
        total = row[-1]
        row[:] = [total - row[full ^ block] for block in range(width)]
    return hist


def optimize(cost: list[list[int]], allowed: Iterable[Iterable[int]], maximize: bool = False
             ) -> Optimum | None:
    """Optimize exact union mass, or None if no complete placement is feasible.

    A class can use any phase from its allowed list; shared phases are allowed.
    Ties use deterministic traversal; costs are exact integers.
    """
    q = len(cost)
    allowed = tuple(frozenset(xs) for xs in allowed)
    t = len(allowed)
    if t > MAX_STRIPS:
        raise ValueError(f"at most {MAX_STRIPS} strips are supported")
    width = 1 << t
    if q < 1 or any(len(row) != width or row[0] != 0 for row in cost):
        raise ValueError("inconsistent phase-cost table")
    if any(any(not 0 <= a < q for a in xs) for xs in allowed):
        raise ValueError("invalid allowed phase")
    if t == 0:
        return Optimum(0, ())
    codecs = [0] * q
    for j, xs in enumerate(allowed):
        for a in xs:
            codecs[a] |= 1 << j
    sign = -1 if maximize else 1
    candidates: list[list[int]] = [[] for _ in range(width)]
    for block in range(1, width):
        candidates[block] = nsmallest(t, (a for a, m in enumerate(codecs) if m & block == block),
                                     key=lambda a: (sign * cost[a][block], a))
    # Search all feasible set partitions exactly once, selecting the block of
    # the least unprocessed class, and attach each retained phase at most once.
    @cache
    def solve(rem: int, used: frozenset[int]):
        if rem == 0:
            return 0, ()
        pivot = rem & -rem
        free = rem ^ pivot
        rest = free
        best = None
        while True:
            block = rest | pivot
            for a in candidates[block]:
                if a in used:
                    continue
                out = solve(rem ^ block, used | {a})
                if out is not None:
                    val = sign * cost[a][block] + out[0]
                    if best is None or val < best[0]:
                        best = val, ((block, a),) + out[1]
            if rest == 0:
                return best
            rest = (rest - 1) & free

    out = solve(width - 1, frozenset())
    if out is None:
        return None
    phases = [-1] * t
    for block, a in out[1]:
        for j in range(t):
            if (block >> j) & 1:
                phases[j] = a
    return Optimum(sign * out[0], tuple(phases))


def main() -> None:
    """Read one problem from a JSON file (or stdin) and print exact JSON."""
    import argparse
    import json
    import sys
    from dataclasses import asdict

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("file", nargs="?", default="-", help="problem JSON, or - for stdin")
    parser.add_argument("--maximize", action="store_true", help="maximize rather than minimize")
    args = parser.parse_args()
    try:
        if args.file == "-":
            problem = json.load(sys.stdin)
        else:
            with open(args.file, encoding="utf-8") as f:
                problem = json.load(f)
        result = optimize(phase_costs(problem["period"], problem["phase_modulus"],
                                      problem["strips"], problem["weighted_void"]),
                          problem["allowed"], args.maximize)
    except (ValueError, TypeError, KeyError, OSError) as exc:
        parser.error(str(exc))
    print(json.dumps(None if result is None else asdict(result), separators=(",", ":")))


if __name__ == "__main__":
    main()
