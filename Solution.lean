module

public import RadoBoundedness

@[expose] public section

namespace RadoBoundedness

theorem exists_abc_quality_gt_seventeen_fifths (a : Fin 3 → ℤ) (hn : ¬ RadoCondition a)
    (hcol : 11 < minColours a) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x.Coprime y ∧
      UniqueFactorizationMonoid.radical (x * y * (x + y)) ^ 17 < (x + y) ^ 5 :=
  QuadraticAbc.exists_abc_quality_gt_seventeen_fifths a hn hcol

theorem minColours_le_eleven_of_ninth_power_free_singletons (a : Fin 3 → ℤ)
    (hn : ¬ RadoCondition a)
    (hg : ((a 0).natAbs.gcd (a 1).natAbs).gcd (a 2).natAbs = 1)
    (hs : ∀ p : ℕ, p.Prime → ∀ i : Fin 3,
      (∀ j : Fin 3, j ≠ i → ¬ p ∣ (a j).natAbs) → ¬ p ^ 9 ∣ (a i).natAbs) :
    minColours a ≤ 11 := by
  apply minColours_le_eleven_of_bounded_singletons_eight a hn hg
  have hN := nonRadoThree_of_not_radoCondition hn
  have h0 : (a 0).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hN.h₁
  have h1 : (a 1).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hN.h₂
  have h2 : (a 2).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hN.h₃
  have not_dvd_of_vp_zero {p : ℕ} (hp : p.Prime) {x : ℤ} (hx : x.natAbs ≠ 0) (hv : vp p x = 0) :
      ¬ p ∣ x.natAbs := by
    intro hd
    have h1' : 1 ≤ x.natAbs.factorization p :=
      (hp.pow_dvd_iff_le_factorization hx).mp (by simpa using hd)
    unfold vp at hv
    omega
  have vp_le_eight {p : ℕ} (hp : p.Prime) {x : ℤ} (hx : x.natAbs ≠ 0) (hnd : ¬ p ^ 9 ∣ x.natAbs) :
      vp p x ≤ 8 := by
    by_contra! hgt
    exact hnd ((hp.pow_dvd_iff_le_factorization hx).mpr hgt)
  intro p hp
  refine ⟨fun hb hc => vp_le_eight hp h0 (hs p hp 0 (fun j hj => ?_)),
          fun ha hc => vp_le_eight hp h1 (hs p hp 1 (fun j hj => ?_)),
          fun ha hb => vp_le_eight hp h2 (hs p hp 2 (fun j hj => ?_))⟩
  · fin_cases j
    · exact (hj rfl).elim
    · exact not_dvd_of_vp_zero hp h1 hb
    · exact not_dvd_of_vp_zero hp h2 hc
  · fin_cases j
    · exact not_dvd_of_vp_zero hp h0 ha
    · exact (hj rfl).elim
    · exact not_dvd_of_vp_zero hp h2 hc
  · fin_cases j
    · exact not_dvd_of_vp_zero hp h0 ha
    · exact not_dvd_of_vp_zero hp h1 hb
    · exact (hj rfl).elim

end RadoBoundedness
