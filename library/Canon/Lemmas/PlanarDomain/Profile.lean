import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# The radial profile of the polar collars of a planar domain

The collars of the round boundary circles of a planar domain are written in polar coordinates
`(t, w) ↦ a + r κ(t) w`, where `κ : ℝ → (1/2, 3/2)` is the increasing analytic diffeomorphism
`κ t = 1 + arctan t / π`.  This file collects the elementary properties of `κ` and of its inverse
`u ↦ tan (π (u - 1))`.
-/

open Set
open scoped ContDiff

namespace PlanarDomain

/-- The radial profile `κ t = 1 + arctan t / π`, an increasing diffeomorphism of `ℝ` onto the
interval `(1/2, 3/2)` with `κ 0 = 1`. -/
noncomputable def kappa (t : ℝ) : ℝ := 1 + Real.arctan t / Real.pi

/-- The inverse of the radial profile, `u ↦ tan (π (u - 1))`, meaningful on `(1/2, 3/2)`. -/
noncomputable def kappaInv (u : ℝ) : ℝ := Real.tan (Real.pi * (u - 1))

/-- The profile takes the value `1` at `0`. -/
theorem kappa_zero : kappa 0 = 1 := by simp [kappa]

/-- The profile is strictly increasing. -/
theorem kappa_strictMono : StrictMono kappa := fun _ _ h =>
  add_lt_add_right (div_lt_div_of_pos_right (Real.arctan_strictMono h) Real.pi_pos) 1

/-- The profile is injective. -/
theorem kappa_injective : Function.Injective kappa := kappa_strictMono.injective

/-- The profile stays below `3/2`. -/
theorem kappa_lt (t : ℝ) : kappa t < 3 / 2 := by
  have h := Real.arctan_lt_pi_div_two t
  have hpi := Real.pi_pos
  have : Real.arctan t / Real.pi < 1 / 2 := by
    rw [div_lt_iff₀ hpi]; linarith
  unfold kappa; linarith

/-- The profile stays above `1/2`. -/
theorem half_lt_kappa (t : ℝ) : 1 / 2 < kappa t := by
  have h := Real.neg_pi_div_two_lt_arctan t
  have hpi := Real.pi_pos
  have : -(1 / 2) < Real.arctan t / Real.pi := by
    rw [lt_div_iff₀ hpi]; linarith
  unfold kappa; linarith

/-- The profile is positive. -/
theorem kappa_pos (t : ℝ) : 0 < kappa t := lt_trans (by norm_num) (half_lt_kappa t)

/-- The profile is at least `1` exactly on the non-negative half-line. -/
theorem one_le_kappa_iff {t : ℝ} : 1 ≤ kappa t ↔ 0 ≤ t := by
  rw [← kappa_zero]; exact kappa_strictMono.le_iff_le

/-- The profile is larger than `1` exactly on the positive half-line. -/
theorem one_lt_kappa_iff {t : ℝ} : 1 < kappa t ↔ 0 < t := by
  rw [← kappa_zero]; exact kappa_strictMono.lt_iff_lt

/-- The profile is at most `1` exactly on the non-positive half-line. -/
theorem kappa_le_one_iff {t : ℝ} : kappa t ≤ 1 ↔ t ≤ 0 := by
  rw [← kappa_zero]; exact kappa_strictMono.le_iff_le

/-- Reflection of the argument reflects the profile about `1`. -/
theorem kappa_neg (t : ℝ) : kappa (-t) = 2 - kappa t := by
  simp only [kappa, Real.arctan_neg, neg_div]; ring

/-- The profile is smooth. -/
theorem contDiff_kappa {n : WithTop ℕ∞} : ContDiff ℝ n kappa :=
  contDiff_const.add (Real.contDiff_arctan.div_const _)

/-- The derivative of the profile. -/
theorem hasDerivAt_kappa (t : ℝ) : HasDerivAt kappa (1 / (1 + t ^ 2) / Real.pi) t :=
  ((Real.hasDerivAt_arctan t).div_const Real.pi).const_add 1

/-- The derivative of the profile is positive. -/
theorem deriv_kappa_pos (t : ℝ) : 0 < 1 / (1 + t ^ 2) / Real.pi := by
  have : 0 < 1 + t ^ 2 := by positivity
  positivity

/-- The inverse profile undoes the profile. -/
theorem kappaInv_kappa (t : ℝ) : kappaInv (kappa t) = t := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  unfold kappaInv kappa
  have : Real.pi * (1 + Real.arctan t / Real.pi - 1) = Real.arctan t := by
    field_simp; ring
  rw [this, Real.tan_arctan]

/-- The profile undoes the inverse profile on `(1/2, 3/2)`. -/
theorem kappa_kappaInv {u : ℝ} (h₁ : 1 / 2 < u) (h₂ : u < 3 / 2) : kappa (kappaInv u) = u := by
  have hpi := Real.pi_pos
  unfold kappaInv kappa
  rw [Real.arctan_tan (by nlinarith) (by nlinarith)]
  field_simp; ring

/-- Every value in `(1/2, 3/2)` is taken by the profile. -/
theorem exists_kappa_eq {u : ℝ} (h₁ : 1 / 2 < u) (h₂ : u < 3 / 2) : ∃ t, kappa t = u :=
  ⟨kappaInv u, kappa_kappaInv h₁ h₂⟩

/-- The inverse profile is non-negative on `[1, 3/2)`. -/
theorem kappaInv_nonneg {u : ℝ} (h₁ : 1 ≤ u) (h₂ : u < 3 / 2) : 0 ≤ kappaInv u := by
  rw [← one_le_kappa_iff, kappa_kappaInv (by linarith) h₂]; exact h₁

/-- The inverse profile is positive on `(1, 3/2)`. -/
theorem kappaInv_pos {u : ℝ} (h₁ : 1 < u) (h₂ : u < 3 / 2) : 0 < kappaInv u := by
  rw [← one_lt_kappa_iff, kappa_kappaInv (by linarith) h₂]; exact h₁

/-- The inverse profile is smooth on `(1/2, 3/2)`. -/
theorem contDiffOn_kappaInv {n : WithTop ℕ∞} : ContDiffOn ℝ n kappaInv (Ioo (1 / 2) (3 / 2)) := by
  intro u hu
  have hpi := Real.pi_pos
  have hcos : Real.cos (Real.pi * (u - 1)) ≠ 0 := by
    apply ne_of_gt
    apply Real.cos_pos_of_mem_Ioo
    constructor <;> nlinarith [hu.1, hu.2]
  have h : ContDiffAt ℝ n kappaInv u :=
    (Real.contDiffAt_tan.2 hcos).comp u
      (contDiffAt_const.mul (contDiffAt_id.sub contDiffAt_const))
  exact h.contDiffWithinAt

end PlanarDomain
