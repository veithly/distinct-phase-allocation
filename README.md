# Distinct Phase Allocation

Exact minimum and maximum added mass for additive congruence strips on one fresh coprime phase coordinate. Overlaps within a common phase count only once; the same phase may be used by multiple strips. There are no floating-point approximations and no dependencies outside Python 3.10+.

```sh
python phase_cover.py example.json
python phase_cover.py --maximize example.json
python -m unittest -v
```

Input: a positive period `P`, coprime phase modulus `q >= 2`, and strips `(d_j,r_j)` with `d_j | P` and `0 <= r_j < d_j`. One may use a fresh prime for `q`, but primality is unnecessary. Points are represented by integers in `[0,P*q)`. In `weighted_void`, list only points not already covered and their nonnegative integer weights. Omitted points have weight zero and repeated rows are summed. In `allowed`, specify the list of available phases for each strip. Placing strip `j` at phase `a` adds the points satisfying both `n mod d_j = r_j` and `n mod q = a`. The output reports an optimal total mass and a witnessing ordered vector of phases, or JSON `null` when no placement is possible. Ties are deterministic: prefer the first equal-scoring branch of the search, with candidate blocks containing the least remaining strip index visited in descending bitmask order, and phases within a block ordered by directed block cost then increasing phase. This is not a promise of a lexicographically smallest phase vector. Both entry points reject more than eight strips.

## Why the reduction is exact

Let there be `t` strips. For a phase `a` and a subset `B` of strips, let `c(a,B)` be the weighted union of the points on phase `a` hit by any strip of `B`. The phase is eligible for `B` if every constituent strip permits it.

Every placement gives a partition of the strips into nonempty blocks according to their assigned phase. The phases assigned to those blocks are pairwise distinct. Conversely, a partition with pairwise distinct eligible block phases gives a placement. Its cost is the sum of the block costs: their point sets are disjoint across phases. Internal overlap within a block is already absorbed by its union.

**Exact candidate compression.** For minimization, retain the first `t` eligible phases in order of increasing `c(a,B)` for each nonempty block `B` (or all if fewer). For maximization, retain the first `t` in the reverse cost order. Resolve ties by any fixed total order. In either case, some optimum uses only retained choices. Indeed, take an optimum having the fewest nonretained assignments. A nonretained choice has `t` retained eligible alternatives, and at most `t-1` are occupied by the other blocks. Move the whole block to an unoccupied retained alternative. Feasibility is unchanged, the objective cannot worsen, and the number of nonretained assignments decreases, a contradiction. Thus the total number of block/phase pairs used in the search is bounded by `t*(2^t-1)` independently of the size of `q`. Feasibility itself is also preserved by the same replacement argument with all costs tied.

The cap `t` cannot be universally replaced by `t-1` for maximizing with the stated tie order. For example, use `P=6`, `q=5` and the four distinct strips `(1,0),(2,0),(3,0),(6,0)`. Put weight one only on points with `n mod 6 = 0` and allow every phase. Every nonempty block has cost one at every phase. The maximum is four, achieved by distinct phases for all four strips. Keeping only the first three phases with common phase-order tie-breaking loses that maximum.

**Exact block cost.** On each phase, give a point the bitmask of all strips that hit it. The mass missed by block `B` is the sum of histogram entries whose mask is contained in its complement. A subset zeta transform computes all such sums. Subtraction from the phase total gives the exact added union mass for each block, without any disjointness assumption inside a phase.

## Scope

A direct witness is easy to verify by scanning points once. Finding the witness is exponential in the strip count: the implementation stores `q * 2^t` exact integer block costs, scans phase choices per subset, and searches set partitions with distinct retained phases. It is intended for at most eight given strips, not large strip families or enormous phase moduli. The lower-level optimizer accepts an explicit signed-integer phase-by-block cost table; after fixing a partition, the allocation is between those blocks and their eligible distinct phases. The code searches this bounded problem only.

The independent test oracle evaluates each actual point and all phase assignments directly, without subset transforms, block partitions, or phase compression. It includes all 4,096 weight/support-list configurations of a small two-strip fixture plus seeded wider CRT cases, infeasible cases and big exact weights.

## Formal check

`PhaseCompression.lean` proves the replacement lemma constructively for each input placement, including preservation of distinct phases and of the ordered list of blocks. It checks with Lean 4.36.0 and its bundled Std library:

```sh
lean --trust=0 PhaseCompression.lean
```

The Lean proof concerns the finite replacement theorem. The Python subset transform, partition walker and CLI are independently oracle-tested; they are not formally verified Lean programs.
