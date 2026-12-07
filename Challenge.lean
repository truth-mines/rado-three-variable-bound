module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Order.Lattice.Nat
public import Mathlib.RingTheory.Radical.NatInt

/-!
# Three-Variable Rado Boundedness (`5 ≤ max minColours ≤ 12`, `≤ 4` for `|aᵢ| ≤ 8`, and 11-Colour Obstructions)

A homogeneous three-variable linear equation `a₀ x₀ + a₁ x₁ + a₂ x₂ = 0` (`a : Fin 3 → ℤ`)
satisfies **Rado's condition** (`RadoCondition a`) if some nonempty subset of its coefficients
sums to zero. By Richard Rado's 1933 regularity theorem, an equation with nonzero coefficients is
partition regular over the positive integers if and only if it satisfies `RadoCondition a`.

For every tuple `a : Fin k → ℤ` failing `RadoCondition a`, let `minColours a` denote the least
number of colours `r` such that `ℕ` can be `r`-coloured without a monochromatic positive solution
to `∑ i, a i * x i = 0`. Rado's boundedness conjecture asks whether `minColours a` is uniformly
bounded as a function of `k`. For `k = 3`, Jacob Fox and Daniel J. Kleitman (*On Rado's
boundedness conjecture*, J. Combin. Theory Ser. A 113 (2006), 84–100, Theorem 2) proved
`minColours a ≤ 24` over the positive integers (and even the nonzero rationals); Ben Green's Open
Problem 21 (`Green21.green_21.variants.fox_kleitman_sharp`) asks for the sharp homogeneous
constant, whereas Fox–Kleitman's Problem 1 concerns the general threshold `k(1, 3) ∈ [4, 36]`
including inhomogeneous equations.

The definitions `RadoCondition` and `minColours` match `Green21.RadoCondition` and
`Green21.minColours` from `google-deepmind/formal-conjectures`
(`FormalConjectures/GreensOpenProblems/21.lean`), up to the explicit `(x i : ℤ)` cast.
`UniqueFactorizationMonoid.radical` on `ℕ` is Mathlib's standard squarefree radical
`∏ p ∈ n.primeFactors, p` (`Nat.radical_eq_prod_primeFactors`).

This challenge states thirteen theorems in four groups:
1. **Uniform 12-colour upper bound**: `avoidsColoring_twelve` and `minColours_le_twelve` prove
   `minColours a ≤ 12` for every non-Rado `a : Fin 3 → ℤ`, halving Fox–Kleitman's 24-colour bound
   (and directly exhibiting the witnessing 12-colouring to rule out `Nat.sInf` vacuity).
2. **Kernel-checked 4-regularity lower bound (`x + 14y = 2z`)**: `not_rado_one_fourteen_neg_two`,
   `minColours_one_fourteen_neg_two_ge_five`, and `minColours_one_fourteen_neg_two_le_six` prove
   inside Lean's kernel that `![1, 14, -2]` fails `RadoCondition` and satisfies
   `5 ≤ minColours ![1, 14, -2] ≤ 6`, establishing that a 4-regular non-Rado homogeneous
   three-variable equation exists and narrowing Ben Green's Open Problem 21 to `[5, 12]` entirely
   within Lean's kernel.
3. **Small-coefficient 4-colour bound**: `avoidsColoring_four_of_coeff_le_eight` and
   `minColours_le_four_of_coeff_le_eight` prove `minColours a ≤ 4` for all non-Rado equations with
   nonzero coefficients satisfying `|a i| ≤ 8`, extending Chang–De Loera–Wesley (2022, `≤ 5`).
4. **Obstructions to an 11-colour counterexample**: `minColours_le_eleven_of_height_le_ten_pow_126`,
   `exists_abc_quality_gt_seventeen_fifths`, `minColours_le_eleven_of_abc_seventeen_fifths`,
   `minColours_le_eleven_of_small_pair_gcd`, `minColours_le_eleven_of_fourth_power_free_pair_gcds`,
   and `minColours_le_eleven_of_ninth_power_free_singletons` prove that 11 colours suffice unless a
   primitive non-Rado triple simultaneously has height `> 10^126`, yields a coprime positive abc
   triple of quality `> 17/5` (`rad(x y (x + y))^17 < (x + y)^5`), has every pair gcd `> 10^24`,
   has some pair gcd divisible by a prime fourth power, and has a singleton prime of exponent `≥ 9`.
-/

@[expose] public section

namespace RadoBoundedness

open Finset

/-- The coefficients `a₁, …, aₖ` satisfy Rado's condition if some nonempty subset sums to zero. -/
def RadoCondition {k : ℕ} (a : Fin k → ℤ) : Prop :=
  ∃ I : Finset (Fin k), I.Nonempty ∧ ∑ i ∈ I, a i = 0

/-- There exists an `r`-colouring of `ℕ` avoiding monochromatic positive solutions to
`∑ i, a i * x i = 0`. -/
def AvoidsColoring {k : ℕ} (a : Fin k → ℤ) (r : ℕ) : Prop :=
  ∃ col : ℕ → Fin r, ∀ x : Fin k → ℕ, (∀ i, 0 < x i) →
    (∀ i j, col (x i) = col (x j)) → ∑ i, a i * (x i : ℤ) ≠ 0

/-- The least number of colours required to colour `ℕ` without a monochromatic positive solution
to `∑ i, a i * x i = 0`. -/
noncomputable def minColours {k : ℕ} (a : Fin k → ℤ) : ℕ :=
  sInf {r | ∃ col : ℕ → Fin r, ∀ x : Fin k → ℕ, (∀ i, 0 < x i) →
    (∀ i j, col (x i) = col (x j)) → ∑ i, a i * (x i : ℤ) ≠ 0}

/-- Every non-Rado homogeneous three-variable linear equation `a₀ x₀ + a₁ x₁ + a₂ x₂ = 0`
admits a 12-colouring of `ℕ` without monochromatic positive solutions. -/
theorem avoidsColoring_twelve (a : Fin 3 → ℤ) (ha : ¬ RadoCondition a) :
    AvoidsColoring a 12 := by
  sorry

/-- Every non-Rado homogeneous three-variable linear equation `a₀ x₀ + a₁ x₁ + a₂ x₂ = 0`
satisfies `minColours a ≤ 12`, halving Fox–Kleitman (2006)'s 24-colour upper bound. -/
theorem minColours_le_twelve (a : Fin 3 → ℤ) (ha : ¬ RadoCondition a) :
    minColours a ≤ 12 := by
  sorry

/-- The coefficient triple `![1, 14, -2]` (representing `x + 14 y = 2 z`) fails Rado's
condition. -/
theorem not_rado_one_fourteen_neg_two :
    ¬ RadoCondition (![1, 14, -2] : Fin 3 → ℤ) := by
  sorry

/-- Every 4-colouring of the positive integers contains a monochromatic positive solution to
`x + 14 y = 2 z`, so `5 ≤ minColours ![1, 14, -2]`. Together with `not_rado_one_fourteen_neg_two`,
this proves the existence of a 4-regular non-Rado homogeneous three-variable linear equation. -/
theorem minColours_one_fourteen_neg_two_ge_five :
    5 ≤ minColours ![1, 14, -2] := by
  sorry

/-- The equation `x + 14 y = 2 z` admits an explicit 6-colour dyadic colouring avoiding
monochromatic positive solutions, pinning `minColours ![1, 14, -2] ∈ {5, 6}`. -/
theorem minColours_one_fourteen_neg_two_le_six :
    minColours ![1, 14, -2] ≤ 6 := by
  sorry

/-- Every non-Rado homogeneous three-variable linear equation with nonzero coefficients of absolute
value at most 8 admits a 4-colouring of `ℕ` without monochromatic positive solutions. -/
theorem avoidsColoring_four_of_coeff_le_eight (a : Fin 3 → ℤ) (hb : ∀ i, a i ≠ 0 ∧ |a i| ≤ 8)
    (ha : ¬ RadoCondition a) : AvoidsColoring a 4 := by
  sorry

/-- Every non-Rado homogeneous three-variable linear equation with nonzero coefficients of absolute
value at most 8 satisfies `minColours a ≤ 4`. -/
theorem minColours_le_four_of_coeff_le_eight (a : Fin 3 → ℤ) (hb : ∀ i, a i ≠ 0 ∧ |a i| ≤ 8)
    (ha : ¬ RadoCondition a) : minColours a ≤ 4 := by
  sorry

/-- Eleven colours suffice for every non-Rado homogeneous three-variable linear equation whose
coefficients satisfy `|a i| ≤ 10 ^ 126` (all signs, orderings, and shared prime factors). -/
theorem minColours_le_eleven_of_height_le_ten_pow_126 (a : Fin 3 → ℤ) (hn : ¬ RadoCondition a)
    (h : ∀ i, (a i).natAbs ≤ 10 ^ 126) : minColours a ≤ 11 := by
  sorry

/-- Every non-Rado homogeneous three-variable linear equation requiring more than 11 colours
yields a positive coprime integer sum `x + y` of abc quality strictly greater than `17 / 5`,
meaning `radical (x * y * (x + y)) ^ 17 < (x + y) ^ 5`. -/
theorem exists_abc_quality_gt_seventeen_fifths (a : Fin 3 → ℤ) (hn : ¬ RadoCondition a)
    (hcol : 11 < minColours a) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x.Coprime y ∧
      UniqueFactorizationMonoid.radical (x * y * (x + y)) ^ 17 < (x + y) ^ 5 := by
  sorry

/-- If `(x + y) ^ 5 ≤ radical (x * y * (x + y)) ^ 17` holds for all positive coprime integers
`x, y`, then every non-Rado homogeneous three-variable equation satisfies `minColours a ≤ 11`. -/
theorem minColours_le_eleven_of_abc_seventeen_fifths
    (habc : ∀ x y : ℕ, 0 < x → 0 < y → x.Coprime y →
      (x + y) ^ 5 ≤ UniqueFactorizationMonoid.radical (x * y * (x + y)) ^ 17)
    (a : Fin 3 → ℤ) (hn : ¬ RadoCondition a) : minColours a ≤ 11 := by
  sorry

/-- Eleven colours suffice whenever some pair gcd of coefficients is at most `10 ^ 24` times the
greatest common divisor of all three coefficients (with unrestricted coefficient height). -/
theorem minColours_le_eleven_of_small_pair_gcd (a : Fin 3 → ℤ) (hn : ¬ RadoCondition a)
    (h : ∃ i j : Fin 3, i ≠ j ∧ (a i).natAbs.gcd (a j).natAbs ≤
      10 ^ 24 * (((a 0).natAbs.gcd (a 1).natAbs).gcd (a 2).natAbs)) : minColours a ≤ 11 := by
  sorry

/-- Eleven colours suffice whenever all three pair gcds of the primitive normalized coefficients
are fourth-power-free (with unrestricted coefficient height and singleton prime exponents). -/
theorem minColours_le_eleven_of_fourth_power_free_pair_gcds (a : Fin 3 → ℤ) (hn : ¬ RadoCondition a)
    (h : let g := ((a 0).natAbs.gcd (a 1).natAbs).gcd (a 2).natAbs
         ∀ p : ℕ, p.Prime → ∀ i j : Fin 3, i ≠ j →
           ¬ p ^ 4 ∣ (a i / (g : ℤ)).natAbs.gcd (a j / (g : ℤ)).natAbs) : minColours a ≤ 11 := by
  sorry

/-- Eleven colours suffice for every primitive non-Rado triple in which every prime dividing
exactly one coefficient divides it to exponent at most 8 (with unrestricted shared prime powers
and coefficient height). -/
theorem minColours_le_eleven_of_ninth_power_free_singletons (a : Fin 3 → ℤ)
    (hn : ¬ RadoCondition a)
    (hg : ((a 0).natAbs.gcd (a 1).natAbs).gcd (a 2).natAbs = 1)
    (hs : ∀ p : ℕ, p.Prime → ∀ i : Fin 3,
      (∀ j : Fin 3, j ≠ i → ¬ p ∣ (a j).natAbs) → ¬ p ^ 9 ∣ (a i).natAbs) :
    minColours a ≤ 11 := by
  sorry

end RadoBoundedness
