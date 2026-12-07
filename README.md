# Three-variable Rado boundedness (`5 ≤ max minColours ≤ 12`, `≤ 4` for `|aᵢ| ≤ 8`, and 11-colour obstructions)

This repository contains a standalone Lean 4.35.0 formalization of four kernel-verified theorem groups on non-Rado homogeneous three-variable linear equations `a₀ x₀ + a₁ x₁ + a₂ x₂ = 0` (`a : Fin 3 → ℤ`) over the positive integers, verified using only standard Lean axioms (`propext`, `Quot.sound`, `Classical.choice`):

1. **Uniform 12-colour upper bound (`minColours a ≤ 12`):** Every non-Rado homogeneous three-variable linear equation admits a 12-colouring of the positive integers without monochromatic solutions (`avoidsColoring_twelve`, `minColours_le_twelve`). This halves the 2006 bound `minColours a ≤ 24` of Jacob Fox and Daniel J. Kleitman (*On Rado's boundedness conjecture*, J. Combin. Theory Ser. A 113 (2006), 84–100, [DOI: 10.1016/j.jcta.2005.07.004](https://doi.org/10.1016/j.jcta.2005.07.004), Theorem 2), with no small-case enumeration or brute-force search.
2. **Kernel-checked 4-regularity lower bound and `[5, 6]` bracket for `x + 14y = 2z`:** The equation `x + 14y = 2z` (`a = ![1, 14, -2]`) fails Rado's condition (`not_rado_one_fourteen_neg_two`) and satisfies `5 ≤ minColours ![1, 14, -2] ≤ 6` (`minColours_one_fourteen_neg_two_ge_five`, `minColours_one_fourteen_neg_two_le_six`). This settles affirmatively inside Lean's kernel the question noted by Yuan Chang, Jesús A. De Loera, and William J. Wesley ([arXiv:2210.03262](https://arxiv.org/abs/2210.03262), 2022) whether any non-regular homogeneous three-variable linear equation is 4-regular, and narrows the sharp homogeneous bound in Ben Green's Open Problem 21 (`Green21.green_21.variants.fox_kleitman_sharp`) from `[4, 24]` to **`[5, 12]`** entirely within Lean's kernel (without relying on any external SAT/DRAT checker or unformalized literature lower bound).
3. **Four colours for small coefficients (`minColours a ≤ 4` for `0 < |aᵢ| ≤ 8`):** Every non-Rado homogeneous three-variable linear equation with nonzero integer coefficients satisfying `|a i| ≤ 8` admits a 4-colouring of the positive integers without monochromatic solutions (`avoidsColoring_four_of_coeff_le_eight`, `minColours_le_four_of_coeff_le_eight`). No such equation is 4-regular, extending the `1 ≤ a, b, c ≤ 5` range of Chang, De Loera, and Wesley (2022) to `8`.
4. **Structural and arithmetic obstructions to an 11-colour counterexample:** Eleven colours suffice for every non-Rado `a : Fin 3 → ℤ` in each of the following regimes:
   - coefficient height `(a i).natAbs ≤ 10 ^ 126` (`minColours_le_eleven_of_height_le_ten_pow_126`, unrestricted signs, orderings, and shared prime factors);
   - some pair gcd at most `10 ^ 24` times the overall gcd (`minColours_le_eleven_of_small_pair_gcd`, unrestricted coefficient height);
   - all three normalized pair gcds fourth-power-free (`minColours_le_eleven_of_fourth_power_free_pair_gcds`, unrestricted height and singleton prime exponents);
   - every singleton prime of a primitive triple occurring to exponent at most `8` (`minColours_le_eleven_of_ninth_power_free_singletons`, unrestricted shared prime powers).
   Moreover, any non-Rado `a : Fin 3 → ℤ` with `11 < minColours a` yields a positive coprime abc triple `x + y` with `radical (x * y * (x + y)) ^ 17 < (x + y) ^ 5`, i.e., **abc quality strictly greater than `17 / 5 = 3.4`** (`exists_abc_quality_gt_seventeen_fifths`), so the explicit uniform abc inequality `(x + y) ^ 5 ≤ radical (x * y * (x + y)) ^ 17` implies `minColours a ≤ 11` universally (`minColours_le_eleven_of_abc_seventeen_fifths`).

Fox–Kleitman's Problem 1 concerns the general threshold `k(1, 3) ∈ [4, 36]` including inhomogeneous equations, whose upper bound `36` from their Theorem 3(1) is unchanged. Determining the exact sharp homogeneous constant in `[5, 12]`, deciding whether `minColours ![1, 14, -2]` is `5` or `6`, and deciding unconditionally whether `minColours a ≤ 11` holds for all non-Rado triples remain open.

## Main statements

The definitions `RadoCondition` and `minColours` match `Green21.RadoCondition` and `Green21.minColours` from `google-deepmind/formal-conjectures` (`FormalConjectures/GreensOpenProblems/21.lean`), up to the explicit `(x i : ℤ)` cast, and `UniqueFactorizationMonoid.radical` on `ℕ` is Mathlib's squarefree radical `∏ p ∈ n.primeFactors, p` (`Nat.radical_eq_prod_primeFactors`):

- `RadoCondition a`: `∃ I : Finset (Fin k), I.Nonempty ∧ ∑ i ∈ I, a i = 0`.
- `AvoidsColoring a r`: `∃ col : ℕ → Fin r, ∀ x : Fin k → ℕ, (∀ i, 0 < x i) → (∀ i j, col (x i) = col (x j)) → ∑ i, a i * (x i : ℤ) ≠ 0`.
- `minColours a`: `sInf {r | ∃ col : ℕ → Fin r, ∀ x : Fin k → ℕ, (∀ i, 0 < x i) → (∀ i j, col (x i) = col (x j)) → ∑ i, a i * (x i : ℤ) ≠ 0}`.

The thirteen compared theorems in [comparator.json](comparator.json) are:

1. `RadoBoundedness.avoidsColoring_twelve`: for every `a : Fin 3 → ℤ` with `¬ RadoCondition a`, `AvoidsColoring a 12` holds (directly ruling out `Nat.sInf` vacuity).
2. `RadoBoundedness.minColours_le_twelve`: for every `a : Fin 3 → ℤ` with `¬ RadoCondition a`, `minColours a ≤ 12`.
3. `RadoBoundedness.not_rado_one_fourteen_neg_two`: `¬ RadoCondition (![1, 14, -2] : Fin 3 → ℤ)`.
4. `RadoBoundedness.minColours_one_fourteen_neg_two_ge_five`: `5 ≤ minColours ![1, 14, -2]`.
5. `RadoBoundedness.minColours_one_fourteen_neg_two_le_six`: `minColours ![1, 14, -2] ≤ 6`.
6. `RadoBoundedness.avoidsColoring_four_of_coeff_le_eight`: for every `a : Fin 3 → ℤ` with `∀ i, a i ≠ 0 ∧ |a i| ≤ 8` and `¬ RadoCondition a`, `AvoidsColoring a 4` holds.
7. `RadoBoundedness.minColours_le_four_of_coeff_le_eight`: for every such `a : Fin 3 → ℤ`, `minColours a ≤ 4`.
8. `RadoBoundedness.minColours_le_eleven_of_height_le_ten_pow_126`: for every non-Rado `a : Fin 3 → ℤ` with `∀ i, (a i).natAbs ≤ 10 ^ 126`, `minColours a ≤ 11`.
9. `RadoBoundedness.exists_abc_quality_gt_seventeen_fifths`: for every non-Rado `a : Fin 3 → ℤ` with `11 < minColours a`, there exist positive coprime `x, y : ℕ` with `UniqueFactorizationMonoid.radical (x * y * (x + y)) ^ 17 < (x + y) ^ 5`.
10. `RadoBoundedness.minColours_le_eleven_of_abc_seventeen_fifths`: if `(x + y) ^ 5 ≤ UniqueFactorizationMonoid.radical (x * y * (x + y)) ^ 17` for all positive coprime `x, y : ℕ`, then `minColours a ≤ 11` for every non-Rado `a : Fin 3 → ℤ`.
11. `RadoBoundedness.minColours_le_eleven_of_small_pair_gcd`: for every non-Rado `a : Fin 3 → ℤ`, if some pair gcd is at most `10 ^ 24` times the common gcd of all three coefficients, then `minColours a ≤ 11`.
12. `RadoBoundedness.minColours_le_eleven_of_fourth_power_free_pair_gcds`: for every non-Rado `a : Fin 3 → ℤ`, if every pair gcd of the primitive normalized coefficients is fourth-power-free, then `minColours a ≤ 11`.
13. `RadoBoundedness.minColours_le_eleven_of_ninth_power_free_singletons`: for every primitive non-Rado `a : Fin 3 → ℤ`, if every prime dividing exactly one coefficient does not divide it to the ninth power, then `minColours a ≤ 11`.

`RadoBoundedness/MainBound.lean` also retains the corollaries `minColours_le_fifteen`, `avoidsColoring_sixteen`, `minColours_le_sixteen`, and `minColours_le_twentyFour`.

## Proof overview and computational components

See [PROOF.md](PROOF.md) for a mathematical exposition matching the Lean modules. Every computational component is checked inside Lean's kernel without compiler-trust axioms (`Lean.ofReduceBool` / `Lean.trustCompiler`):

- **12-colour uniform bound (`Defs`, `PadicColoring`, `ArchimedeanColoring`, `MainBound`):** Combines 3-fold circular additive `p`-adic colourings yielding three `M = 12` prime-product inequalities (`Q_sym`, `Q_S12`, `Q_hi23`), two-base product logarithmic colourings (`3 × 4` and `4 × 3`) plus single-base `k = 0` and two-sided `k = 1` logarithmic 12-colourings, and exact algebraic/box contradictions across all five sign/size regimes. (The degree-balance cutoff remark at `M = 12` is an unformalized heuristic.)
- **4-regularity and `[5, 6]` bracket for `x + 14y = 2z` (`PositiveTransfer`, `FourteenLower/{ClauseReplay,Model,Replay,Bound,DyadicSix}`):** An elaborator (`replay_fourteen`) reads the committed 21,241-clause LRAT refutation (`RadoBoundedness/FourteenLower/four-colour-refutation.lrat`) on `{1, …, 2000}` and constructs ordinary kernel theorem applications deriving `Model → False` from `Classical.byContradiction` and kernel-checked equation instances. `PositiveTransfer.lt_minColours_of_augmented` adapts Golowich's forward-shift colour-focusing method (via Mathlib's Hales–Jewett theorem) to lift the zero-allowing obstruction to positive solutions, proving `5 ≤ minColours ![1, 14, -2]`. `FourteenLower/DyadicSix.lean` proves `minColours ![1, 14, -2] ≤ 6` via `n ↦ (v_2(n) mod 3, u_2(n) mod 4)`.
- **4-colour bound for `0 < |aᵢ| ≤ 8` (`FourColours/{Basic,PadicClass,LogClass,Certificates,Main}`):** Reduces every triple to 187 normalized coprime equations checked exhaustively by `coverCheck_eq_true` (`decide +kernel`), discharging 4 equations by digit-count colourings `Nat.log R n mod M` and 183 equations by `p`-adic class tables verified against `padicColour_not_monochromatic` via `decide +kernel`.
- **11-colour obstructions (`TwoScaleEleven`, `SmallMinimum`, `Singleton*`, `Signed*`, `SparseAngularDigits`, `FiniteAngularLifts`, `Terminal*`, `TernarySignature*`, `AuxiliaryDigitCertificate`, `AuxiliaryUnitTiles`, `AuxiliaryPrime43..79`, `SubsetSum*`, `QuadraticAbc*`, `AbcQuality`, `CuspQuality`, `PairGcdHeight`, `SharedCancellation`, `SingletonCompensation`):** Combines two-scale logarithmic 11-colourings, a finite sieve for `min(a, c) ≤ 6` (`SmallMinimum`), prime-power angular/transversal and terminal digit lifts (`TerminalCarryTable` checked via `decide +kernel`), ternary signature tables, kernel-checked first-unit-digit certificates for auxiliary primes through `79` (`AuxiliaryUnitTiles`, `AuxiliaryPrime43..79` via `decide +kernel`), and quadratic pair-partition abc identities. In an 11-colour obstruction, the terminal divisor bound `2 (79#) Z^4 ∣ 3^11 5^5 S^3`, the cusp ratio `a S^12 ≤ 172^4 c Z^16`, and the coefficient height inequality `H^11 ≤ 40^11 a^29` force `H > 10^126`, `rad(ZS)^116 ≤ 10^1260 H^18`, `rad(xy(x+y))^17 < (x+y)^5`, every pair gcd `> 10^24`, a shared prime fourth power, and a singleton prime ninth power.

## Repository layout

- `Challenge.lean`: minimal Mathlib-only statement module (`RadoCondition`, `AvoidsColoring`, `minColours`, and the thirteen compared theorems with `sorry`).
- `Solution.lean`: imports `RadoBoundedness` and supplies sorry-free proofs of all thirteen compared theorems using only standard axioms (`propext`, `Quot.sound`, `Classical.choice`).
- `RadoBoundedness.lean` and `RadoBoundedness/`: 76 Lean 4.35.0 module-system source files plus the committed LRAT certificate `RadoBoundedness/FourteenLower/four-colour-refutation.lrat`.
- `comparator.json`: Palomar Comparator configuration for the thirteen compared theorems.
- `formalization.yaml`: structured provenance, scope, classification, automation, and review metadata (`version: v0.4`).
- `PROOF.md`: mathematical proof exposition with Lean declaration cross-references.

## Literature, prior art, and provenance

This package was extracted from [tomato414941/truth-mines](https://github.com/tomato414941/truth-mines/tree/f7e3e99d5a6c21b07b7503a9ab92c988dc60923a/TruthMines/RadoBoundedness) (commit `f7e3e99d5a6c21b07b7503a9ab92c988dc60923a`) and ported to Lean 4.35.0 module syntax for Palomar Registry verification.

- Richard Rado, *Studien zur Kombinatorik*, Math. Z. 36 (1933), 424–470 ([DOI: 10.1007/BF01188632](https://doi.org/10.1007/BF01188632)).
- Jacob Fox and Daniel J. Kleitman, *On Rado's boundedness conjecture*, J. Combin. Theory Ser. A 113 (2006), 84–100 ([DOI: 10.1016/j.jcta.2005.07.004](https://doi.org/10.1016/j.jcta.2005.07.004)), Theorem 2 (`minColours a ≤ 24`).
- Noah Golowich, *Resolving a Conjecture on Degree of Regularity of Linear Homogeneous Equations* ([arXiv:1404.3384](https://arxiv.org/abs/1404.3384), 2014), Corollary 2.3 (colour-focusing transfer adapted in `PositiveTransfer.lean`).
- Yuan Chang, Jesús A. De Loera, and William J. Wesley, *Rado Numbers and SAT Computations* ([arXiv:2210.03262](https://arxiv.org/abs/2210.03262), 2022), non-4-regularity for `1 ≤ a, b, c ≤ 5` and open question on 4-regularity.
- Ben Green's Open Problem 21 in `google-deepmind/formal-conjectures` (`FormalConjectures/GreensOpenProblems/21.lean`).
- Sai Smaran S B, *Halving the Fox-Kleitman Bound: Every Non-Regular Three-Variable Linear Equation Is Avoided by Twelve Colors* ([hexagon:2612.00228v1](https://hexagonmath.org/abs/2612.00228), December 2, 2026): contemporaneous independent proof of the 12-colour bound (and a 9-colour bound for pairwise coprime equations).
- Independent Lean 4 formalizations of Fox–Kleitman's 24-colour bound: `lefttosolve2/open-math-agents` and `yooeonwoo/green-open-problem-21-lean`.
- Review status: `agent-reviewed`. AI-assisted discovery, certificate generation, Lean formalization, and cross-vendor AI review under human supervision of `tomato414941`; no independent human mathematical peer review has been performed.

## Building and verifying

```sh
lake exe cache get
lake build Challenge Solution
lake comparator --config comparator.json
```
