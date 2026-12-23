/-
At most three slopes are at mutual distance at most one.
-/
import Canon.Manifold3.SlopeDistance
import Mathlib.Algebra.Group.Int.Units
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases

/-!
# Slopes at mutual distance at most one

Two slopes at distance zero are equal up to sign.  Reduced modulo two, a slope is one of the three
non-zero vectors of `(ℤ/2)²`, and two slopes with the same reduction are at an even distance.  So
of four slopes at mutual distance at most one, two are equal up to sign.

## Main results

* `Manifold3.eq_or_eq_neg_of_slopeDistance_eq_zero`: slopes at distance zero are equal up to sign.
* `Manifold3.exists_eq_or_eq_neg_of_slopeDistance_le_one`: of four slopes at mutual distance at
  most one, two are equal up to sign.
-/

namespace Manifold3

/-- Two slopes at distance zero are equal up to sign. -/
theorem eq_or_eq_neg_of_slopeDistance_eq_zero {r s : ℤ × ℤ} (hr : IsCoprime r.1 r.2)
    (hs : IsCoprime s.1 s.2) (h : slopeDistance r s = 0) : s = r ∨ s = -r := by
  obtain ⟨p, q⟩ := r
  obtain ⟨p', q'⟩ := s
  simp only at hr hs ⊢
  have h0 : p * q' = q * p' := by
    simp only [slopeDistance, Int.natAbs_eq_zero, sub_eq_zero] at h
    exact h
  obtain ⟨a, b, hab⟩ := hr
  obtain ⟨a', b', hab'⟩ := hs
  -- `s` is the multiple `k` of `r`
  set k := a * p' + b * q' with hk
  have h1 : p' = k * p := by linear_combination (-p') * hab - b * h0
  have h2 : q' = k * q := by linear_combination (-q') * hab + a * h0
  have hu : k * (a' * p + b' * q) = 1 := by
    rw [h1, h2] at hab'
    linear_combination hab'
  rcases Int.isUnit_iff.1 (IsUnit.of_mul_eq_one _ hu) with hk1 | hk1
  · exact Or.inl (by simp [h1, h2, hk1])
  · exact Or.inr (by simp [h1, h2, hk1])

/-- Two slopes with the same reduction modulo two are at an even distance. -/
theorem two_dvd_slopeDistance {r s : ℤ × ℤ} (h1 : r.1 % 2 = s.1 % 2) (h2 : r.2 % 2 = s.2 % 2) :
    2 ∣ slopeDistance r s := by
  obtain ⟨a, ha⟩ : (2 : ℤ) ∣ r.1 - s.1 := by omega
  obtain ⟨b, hb⟩ : (2 : ℤ) ∣ r.2 - s.2 := by omega
  have h : r.1 * s.2 - r.2 * s.1 = 2 * (a * s.2 - b * s.1) := by
    linear_combination s.2 * ha - s.1 * hb
  rw [slopeDistance, h, Int.natAbs_mul]
  exact ⟨_, rfl⟩

/-- Of four slopes at mutual distance at most one, two are equal up to sign. -/
theorem exists_eq_or_eq_neg_of_slopeDistance_le_one (r : Fin 4 → ℤ × ℤ)
    (hr : ∀ i, IsCoprime (r i).1 (r i).2)
    (hd : ∀ i j, i ≠ j → slopeDistance (r i) (r j) ≤ 1) :
    ∃ i j, i ≠ j ∧ (r j = r i ∨ r j = -r i) := by
  have hnz : ∀ i, ¬ ((r i).1 % 2 = 0 ∧ (r i).2 % 2 = 0) := fun i h =>
    absurd (Int.eq_one_of_dvd_one (by norm_num) (isUnit_iff_dvd_one.1 ((hr i).isUnit_of_dvd'
      (Int.dvd_of_emod_eq_zero h.1) (Int.dvd_of_emod_eq_zero h.2)))) (by norm_num)
  obtain ⟨i, j, hij, h1, h2⟩ :
      ∃ i j, i ≠ j ∧ (r i).1 % 2 = (r j).1 % 2 ∧ (r i).2 % 2 = (r j).2 % 2 := by
    by_contra! hc
    have hb : ∀ i, 0 ≤ (r i).1 % 2 ∧ (r i).1 % 2 < 2 ∧ 0 ≤ (r i).2 % 2 ∧ (r i).2 % 2 < 2 :=
      fun i => by omega
    have := hb 0; have := hb 1; have := hb 2; have := hb 3
    have := hnz 0; have := hnz 1; have := hnz 2; have := hnz 3
    have := hc 0 1 (by decide); have := hc 0 2 (by decide); have := hc 0 3 (by decide)
    have := hc 1 2 (by decide); have := hc 1 3 (by decide); have := hc 2 3 (by decide)
    omega
  refine ⟨i, j, hij, eq_or_eq_neg_of_slopeDistance_eq_zero (hr i) (hr j) ?_⟩
  have := two_dvd_slopeDistance h1 h2
  have := hd i j hij
  omega

end Manifold3
