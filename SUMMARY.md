# Knight2026: Collatz High Cycles Do Not Exist

A Lean 4 formalization of Kevin Knight's proof that non-trivial Collatz high cycles
cannot consist entirely of integers.

**Paper:** "On the nonexistence of Collatz cycles with specific lengths"
Kevin Knight, *Discrete Mathematics* **349** (2026), 114425.
HAL preprint: hal-04206985v3 (2023).

## Build

Requires Lean 4 v4.28.0 and Mathlib v4.28.0.

```
lake build
```

## Main Result

```lean
-- Theorem 5.4: No high cycle consists of integers.
-- ZERO custom axiom dependencies.
theorem no_integer_high_cycles (k x : ℕ)
    (hx : 1 < x) (hxk : x < k) (hcop : Nat.Coprime k x)
    (hpos : 3 ^ x < 2 ^ k)
    (h_vh_int : bsIsInteger k x (highCycleBits k x))
    (h_vhR_int : bsIsInteger k x (highCycleBits k x).reverse) :
    False
```

**Translation:** For any Collatz cycle of length `k` with `x > 1` odd steps (where
`gcd(k,x) = 1` and `2^k > 3^x`), the Bohm-Sontacchi formula values for the
high-cycle Christoffel word `vh` and its reverse `vh^R` cannot both be integers.
Since every integer Collatz cycle would require this, no such cycle exists.

The theorem `no_integer_high_cycles` depends only on Lean's foundational axioms
(`propext`, `Classical.choice`, `Quot.sound`) -- no custom axioms.

## Proof Outline

The proof formalizes the paper's elementary algebraic argument:

1. **Bohm-Sontacchi formula.** Every Collatz cycle of length `k` with `x` odd steps
   corresponds to a parity vector `v` of length `k` with `x` ones, and the cycle's
   smallest element is `g(v) / (2^k - 3^x)` where `g(v)` is a weighted sum over
   one-positions.

2. **Christoffel word structure.** The high-cycle vector `vh` is a Christoffel word
   with `vh = 1 u 0` (starts with 1, ends with 0). Its inner word `u` is a
   palindrome. Its reverse `vh^R = 0 u 1`.

3. **Key identities.** From the decomposition:
   - `g(vh) = 2 g(u) + 3^{x-1}`
   - `g(vh^R) = 6 g(u) + 2^{k-1}`

4. **Cancellation.** Subtracting: `3 g(vh) - g(vh^R) + D = 2^{k-1}` where
   `D = 2^k - 3^x`.

5. **Contradiction.** If both `g(vh)` and `g(vh^R)` are divisible by `D`, then
   `D | 2^{k-1}`. But `D` is odd (since `3^x` is odd) and `D > 1` (for `x >= 2`),
   so an odd number greater than 1 cannot divide a power of 2.

## File Structure

| File | Lines | Description |
|------|-------|-------------|
| `Defs.lean` | 141 | Core definitions: `onePositions`, `bsNumerator`, `bsDenominator`, `bsIsInteger`, `ParityVec` |
| `ParityVec.lean` | 134 | Properties of `onePositions`, rotation/reversal preserve `ParityVec` structure |
| `BsLemmas.lean` | 152 | Structural lemmas for `bsNumerator`: cons/append decomposition for true/false |
| `Circuit.lean` | 180 | Circuit vector `vc = 1^x 0^{k-x}`, closed form `(3^x - 2^x)/(2^k - 3^x)`, Steiner's theorem (axiomatized) |
| `HighCycle.lean` | 565 | Christoffel word definition and properties: `vh = 1u0`, palindrome of `u`, reverse is rotation (Cohn), key algebraic identities |
| `NoHighCycles.lean` | 258 | **Main theorem**: rotation preserves integrality (Bohm-Sontacchi), cancellation identity, `D` is odd, `D > 1`, contradiction |
| **Total** | **1430** | |

## Status

- **0 sorry** -- all proofs are complete
- **4 axioms** -- none required by the main theorem
- **Build:** `lake build` completes successfully (3109 jobs)

## Axioms

Four axioms remain, **none required by the main theorem**:

| Axiom | File | Source | Purpose |
|-------|------|--------|---------|
| `ellison_bound` | Circuit.lean | Baker's transcendence theory | Ellison's bound: `2^k - 3^x > 2.56^x` for `x > 17` |
| `steiner_no_circuits` | Circuit.lean | Steiner 1977 | No non-trivial Collatz circuits exist |
| `highCycle_minimizes_rotation` | HighCycle.lean | Halbeisen-Hungerbuehler Thm 4.4 | `vh` minimizes `f` among rotations |
| `highCycle_maximizes_over_cycles` | HighCycle.lean | Halbeisen-Hungerbuehler Thm 4.7 | High cycle has largest smallest member |

These provide mathematical context (identifying `vh` with the actual high cycle) but
the algebraic contradiction does not depend on them.

## Key Proved Results

- **`rotation_preserves_bsIsInteger`** (Bohm-Sontacchi): If `D | g(v)` then
  `D | g(rotate v n)`. Proved by induction on `n`, splitting on `v[0]`:
  even case uses `g(0::rest) = 2 g(rest)` with odd-divisor argument;
  odd case uses `2 g(rest++[1]) = 3 g(1::rest) + D`.

- **`christoffel_inner_palindrome`**: The inner word of the Christoffel word is a
  palindrome. Proved using the floor identity `floor(ki/x) + floor(k(x-i)/x) = k-1`
  for coprime `k, x`.

- **`christoffel_reverse_is_rotation`** (Cohn 1972): The reverse of a Christoffel word
  is a rotation. Proved using Beatty sequence characterization of one-positions,
  modular arithmetic, and the multiplicative inverse of `x` modulo `k` via
  `ZMod.unitOfCoprime`.

## Verification

```
$ lake build
Build completed successfully (3109 jobs).

$ grep -rn "sorry" Knight2026/    # 0 results
$ grep -rn "^axiom " Knight2026/  # 4 axioms (listed above)
```
