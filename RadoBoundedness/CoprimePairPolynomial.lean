module

public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
-- Build-order serialization for bounded concurrent memory.
import RadoBoundedness.AuxiliaryDigitCertificate

/-!
# Polynomial inequalities for a coprime pair

On each of three coefficient regions the two projective coordinates are
nonnegative. After homogenization, the claimed difference has nonnegative
coefficients. The checker below multiplies dense bivariate polynomials and
tests the sign of every integer coefficient. Both signs of the product are
checked to bound its absolute value.
-/

set_option autoImplicit false
set_option Elab.async false

@[expose] public section

noncomputable section

namespace RadoBoundedness

/-- The degree-thirteen inequality used with the coprime-pair divisibility. -/
def pairArchIneq (s u v w : ℝ) : Prop :=
  s^2 * |(u+v)*(u+w)|^3 * |u+v+w|^5 ≤ 61 * |u|^3 * (|v| * |w|)^5

private def plus {α : Type} (add : α → α → α) : List α → List α → List α
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => add x y :: plus add xs ys

private def times {α : Type} (z : α) (add mul : α → α → α) :
    List α → List α → List α
  | [], _ => []
  | x :: xs, ys => plus add (ys.map (mul x)) (z :: times z add mul xs ys)

private def horner {α : Type} (f : α → ℝ) (t : ℝ) : List α → ℝ
  | [] => 0
  | x :: xs => f x + t * horner f t xs

private theorem horner_plus {α : Type} {f : α → ℝ} {add : α → α → α}
    (h : ∀ a b, f (add a b) = f a + f b) (t : ℝ) (xs ys : List α) :
    horner f t (plus add xs ys) = horner f t xs + horner f t ys := by
  induction xs generalizing ys with
  | nil => simp [plus, horner]
  | cons x xs ih =>
    cases ys with
    | nil => simp [plus, horner]
    | cons y ys => simp only [plus, horner, h, ih]; ring

private theorem horner_map {α : Type} {f : α → ℝ} (t k : ℝ) (g : α → α)
    (h : ∀ a, f (g a) = k * f a) (xs : List α) :
    horner f t (xs.map g) = k * horner f t xs := by
  induction xs with
  | nil => simp [horner]
  | cons x xs ih => simp only [List.map_cons, horner, h, ih]; ring

private theorem horner_times {α : Type} {f : α → ℝ} {z : α} {add mul : α → α → α}
    (hz : f z = 0) (ha : ∀ a b, f (add a b) = f a + f b)
    (hm : ∀ a b, f (mul a b) = f a * f b) (t : ℝ) (xs ys : List α) :
    horner f t (times z add mul xs ys) = horner f t xs * horner f t ys := by
  induction xs with
  | nil => simp [times, horner]
  | cons x xs ih =>
    simp only [times, horner_plus ha, horner_map t (f x) (mul x) (hm x),
      horner, hz, ih]; ring

private abbrev Poly := List (List ℤ)
private def value (p q : ℝ) : Poly → ℝ := horner (horner (fun n : ℤ => (n : ℝ)) q) p
private def pAdd : Poly → Poly → Poly := plus (plus (·+·))
private def pMul : Poly → Poly → Poly :=
  times [] (plus (·+·)) (times 0 (·+·) (·*·))

private theorem value_add (p q : ℝ) (a b : Poly) :
    value p q (pAdd a b) = value p q a + value p q b :=
  horner_plus (horner_plus (fun _ _ => Int.cast_add ..) q) p a b

private theorem value_mul (p q : ℝ) (a b : Poly) :
    value p q (pMul a b) = value p q a * value p q b :=
  horner_times (f := horner (fun n : ℤ => (n : ℝ)) q) (z := []) rfl (horner_plus (fun _ _ => Int.cast_add ..) q)
    (horner_times Int.cast_zero (fun _ _ => Int.cast_add ..) (fun _ _ => Int.cast_mul ..) q) p a b

private def pNeg : Poly → Poly := List.map (List.map (-·))

private def pPow (a : Poly) : ℕ → Poly
  | 0 => [[1]]
  | 1 => a
  | 2 => pMul a a
  | 3 => pMul (pMul a a) a
  | 4 => let q := pMul a a; pMul q q
  | 5 => let q := pMul a a; pMul (pMul q q) a
  | n + 1 => pMul (pPow a n) a

private theorem value_pNeg (p q : ℝ) (a : Poly) :
    value p q (pNeg a) = -value p q a := by
  have h1 : ∀ row : List ℤ, horner (fun n : ℤ => (n : ℝ)) q (row.map (-·)) =
      (-1 : ℝ) * horner (fun n : ℤ => (n : ℝ)) q row :=
    horner_map q (-1) (-·) (fun n => by simp)
  have h2 := horner_map p (-1) (List.map (-·)) h1 a
  simpa [value, pNeg] using h2

private theorem value_pPow (p q : ℝ) (a : Poly) (n : ℕ) :
    value p q (pPow a n) = value p q a ^ n := by
  induction n with
  | zero => simp [pPow, value, horner]
  | succ n ih =>
    match n with
    | 0 => simp [pPow]
    | 1 => simp [pPow, value_mul, pow_two]
    | 2 => simp [pPow, value_mul]; ring
    | 3 => simp [pPow, value_mul]; ring
    | 4 => simp [pPow, value_mul]; ring
    | n + 5 => simp [pPow, value_mul, ih, pow_succ]

private inductive Expr
  | lit (n : ℤ)
  | x
  | y
  | plus (a b : Expr)
  | times (a b : Expr)
  | pow (a : Expr) (n : ℕ)
  deriving Inhabited

private instance : Add Expr := ⟨Expr.plus⟩
private instance : Mul Expr := ⟨Expr.times⟩
private instance : Neg Expr := ⟨fun a => Expr.lit (-1) * a⟩
private instance : Sub Expr := ⟨fun a b => a + -b⟩
private instance (n : ℕ) : OfNat Expr n := ⟨Expr.lit n⟩
private instance : HPow Expr ℕ Expr := ⟨Expr.pow⟩

private def coeffs : Expr → Poly
  | .lit n => [[n]]
  | .x => [[],[1]]
  | .y => [[0,1]]
  | .plus a b => pAdd (coeffs a) (coeffs b)
  | .times a b => pMul (coeffs a) (coeffs b)
  | .pow a n => pPow (coeffs a) n

private def eval (p q : ℝ) : Expr → ℝ
  | .lit n => n
  | .x => p
  | .y => q
  | .plus a b => eval p q a + eval p q b
  | .times a b => eval p q a * eval p q b
  | .pow a n => eval p q a ^ n

private theorem coeffs_spec (e : Expr) (p q : ℝ) :
    value p q (coeffs e) = eval p q e := by
  induction e with
  | lit _ | x | y => simp [coeffs, value, horner, eval]
  | plus a b ha hb => simp only [coeffs, value_add, eval, ha, hb]
  | times a b ha hb => simp only [coeffs, value_mul, eval, ha, hb]
  | pow a n ha => simp only [coeffs, value_pPow, eval, ha]

private theorem horner_nonneg {α : Type} {f : α → ℝ} (t : ℝ) (ht : 0 ≤ t)
    (xs : List α) (h : ∀ x ∈ xs, 0 ≤ f x) : 0 ≤ horner f t xs := by
  induction xs with
  | nil => simp [horner]
  | cons x xs ih =>
    exact add_nonneg (h x (by simp)) (mul_nonneg ht (ih (fun y hy => h y (by simp [hy]))))

private def positivePoly (P : Poly) : Bool :=
  P.all fun a => a.all fun n => decide (0 ≤ n)

private theorem positivePoly_spec {P : Poly} (h : positivePoly P = true)
    {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) : 0 ≤ value p q P := by
  apply horner_nonneg p hp
  intro row hr
  apply horner_nonneg q hq
  intro n hn
  have h' := List.all_eq_true.mp (List.all_eq_true.mp h row hr) n hn
  exact_mod_cast (of_decide_eq_true h' : 0 ≤ n)

private def checkPair (s u v w U V W : Expr) : Bool :=
  let lc := coeffs (61*U^3*(V*W)^5)
  let rc := coeffs (s^2*((u+v)*(u+w))^3*(u+v+w)^5)
  positivePoly (pAdd lc rc) && positivePoly (pAdd lc (pNeg rc))

private theorem eval_add (p q : ℝ) (a b : Expr) : eval p q (a+b) = eval p q a + eval p q b := rfl
private theorem eval_mul (p q : ℝ) (a b : Expr) : eval p q (a*b) = eval p q a * eval p q b := rfl
private theorem eval_neg (p q : ℝ) (a : Expr) : eval p q (-a) = -eval p q a := by
  change ((-1 : ℤ):ℝ) * _ = _
  simp
private theorem eval_sub (p q : ℝ) (a b : Expr) : eval p q (a-b) = eval p q a - eval p q b := by
  change eval p q (a + -b) = _
  rw [eval_add, eval_neg, sub_eq_add_neg]
private theorem eval_nat (p q : ℝ) (n : ℕ) :
    eval p q (OfNat.ofNat n) = n := by change ((n:ℤ):ℝ) = _; simp
private theorem eval_pow (p q : ℝ) (a : Expr) (n : ℕ) :
    eval p q (a^n) = eval p q a ^ n := rfl

private theorem signTests_spec {s u v w U V W : Expr} (h : checkPair s u v w U V W = true)
    {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hU : eval p q U = |eval p q u|)
    (hV : eval p q V = |eval p q v|) (hW : eval p q W = |eval p q w|) :
    pairArchIneq (eval p q s) (eval p q u) (eval p q v) (eval p q w) := by
  obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp h
  have h₁ := positivePoly_spec hl hp hq
  have h₂ := positivePoly_spec hr hp hq
  rw [value_add, coeffs_spec, coeffs_spec] at h₁
  rw [value_add, value_pNeg, coeffs_spec, coeffs_spec] at h₂
  simp only [eval_add, eval_mul, eval_pow, hU, hV, hW] at h₁ h₂
  rw [show eval p q 61 = 61 by change ((61 : ℤ):ℝ) = 61; norm_num] at h₁ h₂
  have hmod : |(eval p q s)^2*((eval p q u+eval p q v)*(eval p q u+eval p q w))^3*
      (eval p q u+eval p q v+eval p q w)^5| ≤
      61 * |eval p q u|^3 * (|eval p q v| * |eval p q w|)^5 := by
    apply abs_le.mpr
    constructor <;> linarith
  rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (eval p q s)), abs_pow, abs_pow] at hmod
  exact hmod

/-- Multiplying all four arguments by the same nonnegative factor preserves
the inequality, since both sides have degree thirteen. -/
theorem pairArchIneq_scale {s u v w t : ℝ} (ht : 0 ≤ t) (h : pairArchIneq s u v w) :
    pairArchIneq (t*s) (t*u) (t*v) (t*w) := by
  unfold pairArchIneq at h ⊢
  convert mul_le_mul_of_nonneg_left h (pow_nonneg ht 13) using 1 <;>
    simp only [← mul_add, abs_mul, abs_of_nonneg ht, mul_pow] <;> ring

private inductive Region | below | between | above

private def triple {α : Type} [Add α] [Mul α] (region : Region) (p q r : α) : α × α × α :=
  match region with
  | .below =>
    let d := p+p+q+r
    let x := p+r
    let y := p+q+r
    (x*x,y*y,d*d)
  | .between =>
    let d := p+q+r
    let x := q+r
    let y := p+r
    (x*x*y,d*d*d,d*d*y)
  | .above =>
    let d := p+p+q+r
    let x := p+q+r
    let y := p+r
    (d*y,d*x,x*y)

private def checkRegion (region : Region) : Bool :=
  let (a,b,c) := triple region Expr.x Expr.y 1
  match region with
  | .below =>
    checkPair a a b (-c) a b c && checkPair a b a (-c) b a c
  | .between =>
    checkPair a a b (-c) a b c && checkPair a (-c) a b c a b
  | .above =>
    checkPair c a b (-c) a b c && checkPair c (-c) a b c a b

set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

private theorem below_1 :
    let (a,b,c) := triple .below Expr.x Expr.y 1
    checkPair a a b (-c) a b c = true := by decide +kernel

private theorem below_2 :
    let (a,b,c) := triple .below Expr.x Expr.y 1
    checkPair a b a (-c) b a c = true := by decide +kernel

private theorem between_1 :
    let (a,b,c) := triple .between Expr.x Expr.y 1
    checkPair a a b (-c) a b c = true := by decide +kernel

private theorem between_2 :
    let (a,b,c) := triple .between Expr.x Expr.y 1
    checkPair a (-c) a b c a b = true := by decide +kernel

private theorem above_1 :
    let (a,b,c) := triple .above Expr.x Expr.y 1
    checkPair c a b (-c) a b c = true := by decide +kernel

private theorem above_2 :
    let (a,b,c) := triple .above Expr.x Expr.y 1
    checkPair c (-c) a b c a b = true := by decide +kernel

private theorem regions_checked (region : Region) : checkRegion region = true := by
  cases region
  · exact Bool.and_eq_true_iff.mpr ⟨below_1, below_2⟩
  · exact Bool.and_eq_true_iff.mpr ⟨between_1, between_2⟩
  · exact Bool.and_eq_true_iff.mpr ⟨above_1, above_2⟩

private def conclusions (region : Region) (a b c : ℝ) : Prop :=
  match region with
  | .below => pairArchIneq a a b (-c) ∧ pairArchIneq a b a (-c)
  | .between => pairArchIneq a a b (-c) ∧ pairArchIneq a (-c) a b
  | .above => pairArchIneq c a b (-c) ∧ pairArchIneq c (-c) a b

private theorem region_at_one (region : Region) {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    let (a,b,c) := triple region p q 1
    conclusions region a b c := by
  have check := regions_checked region
  cases region <;> (
    simp only [checkRegion, triple, Bool.and_eq_true_iff] at check
    obtain ⟨h₁,h₂⟩ := check
    constructor
    · convert signTests_spec h₁ hp hq ?_ ?_ ?_ using 1 <;>
        simp only [triple, eval_add, eval_mul, eval_neg, eval_nat, eval, abs_neg] <;>
        simp (disch := positivity) only [Int.cast_natCast, Nat.cast_one, Int.cast_ofNat,
          Int.cast_neg, Int.cast_one, neg_one_mul, abs_neg, abs_of_nonneg]
    · convert signTests_spec h₂ hp hq ?_ ?_ ?_ using 1 <;>
        simp only [triple, eval_add, eval_mul, eval_neg, eval_nat, eval, abs_neg] <;>
        simp (disch := positivity) only [Int.cast_natCast, Nat.cast_one, Int.cast_ofNat,
          Int.cast_neg, Int.cast_one, neg_one_mul, abs_neg, abs_of_nonneg])

private theorem scale_conclusions (region : Region) {a b c t : ℝ} (ht : 0 ≤ t)
    (h : conclusions region a b c) : conclusions region (t*a) (t*b) (t*c) := by
  cases region <;> exact ⟨by simpa only [mul_neg] using pairArchIneq_scale ht h.1,
    by simpa only [mul_neg] using pairArchIneq_scale ht h.2⟩

private theorem homogeneous_region (region : Region) {p q r : ℝ}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 < r) :
    let (a,b,c) := triple region p q r
    conclusions region a b c := by
  have h := region_at_one region (div_nonneg hp hr.le) (div_nonneg hq hr.le)
  cases region <;> dsimp only [triple] at h ⊢
  · convert scale_conclusions .below (sq_nonneg r) h using 1 <;> field_simp [hr.ne'] <;> ring
  · convert scale_conclusions .between (pow_nonneg hr.le 3) h using 1 <;> field_simp [hr.ne'] <;> ring
  · convert scale_conclusions .above (sq_nonneg r) h using 1 <;> field_simp [hr.ne'] <;> ring

theorem coprime_pair_projective_I (p q r : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 < r) :
    let D := 2*p+q+r
    let X := p+r
    let Y := p+q+r
    let a := X^2
    let b := Y^2
    let c := D^2
    pairArchIneq a a b (-c) ∧ pairArchIneq a b a (-c) := by
  simpa only [triple, conclusions, sq, two_mul] using homogeneous_region .below hp hq hr

theorem coprime_pair_projective_II (p q r : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 < r) :
    let D := p+q+r
    let X := q+r
    let Y := p+r
    let a := X^2*Y
    let b := D^3
    let c := D^2*Y
    pairArchIneq a a b (-c) ∧ pairArchIneq a (-c) a b := by
  simpa only [triple, conclusions, pow_succ, pow_zero, one_mul] using homogeneous_region .between hp hq hr

theorem coprime_pair_projective_III (p q r : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 < r) :
    let D := 2*p+q+r
    let X := p+q+r
    let Y := p+r
    let a := D*Y
    let b := D*X
    let c := X*Y
    pairArchIneq c a b (-c) ∧ pairArchIneq c (-c) a b := by
  simpa only [triple, conclusions, two_mul] using homogeneous_region .above hp hq hr

end RadoBoundedness
