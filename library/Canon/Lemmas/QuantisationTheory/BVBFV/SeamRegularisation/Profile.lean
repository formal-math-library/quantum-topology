/-
Smooth profiles of the absolute value of the normal coordinate at a seam.
-/
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Smooth profiles of the absolute value

The absolute value averaged against an even bump supported in `[-1, 1]` is smooth, even, positive
and 1-Lipschitz, is at least the absolute value and equals it outside `(-1, 1)`.  Scaled to width
`ε` it regularises the normal coordinate `|t|` of the image of a point reflected at a seam.

## Main definitions

* `QuantisationTheory.BVBFV.SeamRegularisation.profile ε`: the profile of width `ε`.

## Main results

* `QuantisationTheory.BVBFV.SeamRegularisation.contDiff_profile`
* `QuantisationTheory.BVBFV.SeamRegularisation.abs_le_profile`
* `QuantisationTheory.BVBFV.SeamRegularisation.profile_of_le_abs`
* `QuantisationTheory.BVBFV.SeamRegularisation.abs_profile_sub_abs_le`

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Filter
open scoped ContDiff Topology Convolution

noncomputable section

namespace QuantisationTheory.BVBFV.SeamRegularisation

/-- An even bump supported in `[-1, 1]`. -/
def smoothingBump : ContDiffBump (0 : ℝ) :=
  ⟨1 / 2, 1, by norm_num, by norm_num⟩

/-- The absolute value averaged against the normalised bump. -/
def unitProfile : ℝ → ℝ :=
  smoothingBump.normed volume ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] fun t : ℝ => |t|

/-- The profile of width `ε`. -/
def profile (ε t : ℝ) : ℝ :=
  ε * unitProfile (t / ε)

theorem unitProfile_apply (t : ℝ) :
    unitProfile t = ∫ s, smoothingBump.normed volume s * |t - s| := by
  simp [unitProfile, convolution_def]

theorem contDiff_unitProfile : ContDiff ℝ ∞ unitProfile :=
  smoothingBump.hasCompactSupport_normed.contDiff_convolution_left _ smoothingBump.contDiff_normed
    continuous_abs.locallyIntegrable

theorem integrable_normed_mul {h : ℝ → ℝ} (hh : Continuous h) :
    Integrable fun s => smoothingBump.normed volume s * h s :=
  (smoothingBump.continuous_normed.mul hh).integrable_of_hasCompactSupport
    smoothingBump.hasCompactSupport_normed.mul_right

/-- The bump has barycentre zero. -/
theorem integral_normed_mul_self : ∫ s, smoothingBump.normed volume s * s = 0 := by
  set I := ∫ s, smoothingBump.normed volume s * s with hI
  have h : I = -I := by
    rw [hI, ← integral_neg]
    refine (integral_neg_eq_self (fun s => smoothingBump.normed volume s * s) volume).symm.trans ?_
    simp [ContDiffBump.normed_neg]
  linarith

/-- The average is at least the absolute value. -/
theorem abs_le_unitProfile (t : ℝ) : |t| ≤ unitProfile t := by
  have hint := integrable_normed_mul (h := fun s => t - s) (by fun_prop)
  have h : ∫ s, smoothingBump.normed volume s * (t - s) = t := by
    simp only [mul_sub]
    rw [integral_sub (integrable_normed_mul continuous_const)
        (integrable_normed_mul (h := fun s => s) continuous_id), integral_mul_const,
      smoothingBump.integral_normed, integral_normed_mul_self, one_mul, sub_zero]
  calc |t| = |∫ s, smoothingBump.normed volume s * (t - s)| := by rw [h]
    _ ≤ ∫ s, |smoothingBump.normed volume s * (t - s)| := abs_integral_le_integral_abs
    _ = unitProfile t := by
        simp [unitProfile_apply, abs_mul, abs_of_nonneg (smoothingBump.nonneg_normed _)]

/-- Where the bump does not reach it is the absolute value. -/
theorem unitProfile_of_one_le_abs {t : ℝ} (ht : 1 ≤ |t|) : unitProfile t = |t| := by
  obtain ⟨c, hc, hct⟩ : ∃ c : ℝ, |t| = c * t ∧ ∀ s, |s| ≤ 1 → |t - s| = c * (t - s) := by
    rcases le_total 0 t with h | h
    · refine ⟨1, by rw [one_mul, abs_of_nonneg h], fun s hs => ?_⟩
      rw [abs_of_nonneg h] at ht
      rw [one_mul, abs_of_nonneg (by linarith [le_abs_self s])]
    · refine ⟨-1, by rw [abs_of_nonpos h]; ring, fun s hs => ?_⟩
      rw [abs_of_nonpos h] at ht
      rw [abs_of_nonpos (by linarith [neg_abs_le s])]
      ring
  have heq : ∀ s, smoothingBump.normed volume s * |t - s| =
      c * (smoothingBump.normed volume s * t) - c * (smoothingBump.normed volume s * s) :=
    fun s => by
    by_cases hs : smoothingBump.normed volume s = 0
    · simp [hs]
    · have hmem : s ∈ tsupport (smoothingBump.normed volume) := subset_tsupport _ hs
      rw [smoothingBump.tsupport_normed_eq] at hmem
      rw [hct s (by simpa [smoothingBump, Real.norm_eq_abs] using hmem)]
      ring
  simp only [unitProfile_apply, heq]
  rw [integral_sub ((integrable_normed_mul continuous_const).const_mul c)
      ((integrable_normed_mul (h := fun s => s) continuous_id).const_mul c), integral_const_mul,
    integral_const_mul, integral_mul_const, smoothingBump.integral_normed, integral_normed_mul_self,
    one_mul, mul_zero, sub_zero, hc]

/-- It is 1-Lipschitz. -/
theorem abs_unitProfile_sub_le (t u : ℝ) : |unitProfile t - unitProfile u| ≤ |t - u| := by
  have h1 := integrable_normed_mul (h := fun s => |t - s|) (by fun_prop)
  have h2 := integrable_normed_mul (h := fun s => |u - s|) (by fun_prop)
  calc |unitProfile t - unitProfile u|
      = |∫ s, (smoothingBump.normed volume s * |t - s| -
          smoothingBump.normed volume s * |u - s|)| := by
        rw [unitProfile_apply, unitProfile_apply, integral_sub h1 h2]
    _ ≤ ∫ s, |(smoothingBump.normed volume s * |t - s| -
        smoothingBump.normed volume s * (|u - s|))| :=
        abs_integral_le_integral_abs
    _ ≤ ∫ s, smoothingBump.normed volume s * |t - u| := by
        refine integral_mono (h1.sub h2).abs (integrable_normed_mul continuous_const) fun s => ?_
        rw [← mul_sub, abs_mul, abs_of_nonneg (smoothingBump.nonneg_normed s)]
        refine mul_le_mul_of_nonneg_left ?_ (smoothingBump.nonneg_normed s)
        simpa using abs_abs_sub_abs_le_abs_sub (t - s) (u - s)
    _ = |t - u| := by rw [integral_mul_const, smoothingBump.integral_normed, one_mul]

theorem unitProfile_neg (t : ℝ) : unitProfile (-t) = unitProfile t := by
  rw [unitProfile_apply, unitProfile_apply,
    ← integral_neg_eq_self (fun s => smoothingBump.normed volume s * |-t - s|) volume]
  refine integral_congr_ae (Eventually.of_forall fun s => ?_)
  simp only [ContDiffBump.normed_neg]
  rw [← abs_neg (-t - -s)]
  ring_nf

theorem unitProfile_pos (t : ℝ) : 0 < unitProfile t := by
  rw [unitProfile_apply]
  have hint := integrable_normed_mul (h := fun s => |t - s|) (by fun_prop)
  have hcont : Continuous fun s => smoothingBump.normed volume s * |t - s| :=
    smoothingBump.continuous_normed.mul (by fun_prop)
  obtain ⟨s, hs, hst⟩ : ∃ s ∈ Function.support (smoothingBump.normed volume), t ≠ s := by
    rw [smoothingBump.support_normed_eq]
    rcases eq_or_ne t 0 with rfl | ht
    · exact ⟨1 / 2, by simp [smoothingBump]; norm_num, by norm_num⟩
    · exact ⟨0, by simp [smoothingBump], ht⟩
  exact integral_pos_of_integrable_nonneg_nonzero hcont hint
    (fun s => mul_nonneg (smoothingBump.nonneg_normed s) (abs_nonneg _))
    (x := s) (mul_ne_zero hs (abs_ne_zero.2 (sub_ne_zero.2 hst)))

/-- The profile is smooth. -/
theorem contDiff_profile (ε : ℝ) : ContDiff ℝ ∞ (profile ε) :=
  contDiff_const.mul (contDiff_unitProfile.comp (contDiff_id.div_const ε))

/-- It is even. -/
theorem profile_neg (ε t : ℝ) : profile ε (-t) = profile ε t := by
  rw [profile, profile, neg_div, unitProfile_neg]

/-- It is positive. -/
theorem profile_pos {ε : ℝ} (hε : 0 < ε) (t : ℝ) : 0 < profile ε t :=
  mul_pos hε (unitProfile_pos _)

/-- It is at least the absolute value. -/
theorem abs_le_profile {ε : ℝ} (hε : 0 < ε) (t : ℝ) : |t| ≤ profile ε t := by
  have h := mul_le_mul_of_nonneg_left (abs_le_unitProfile (t / ε)) hε.le
  rwa [abs_div, abs_of_pos hε, mul_div_cancel₀ _ hε.ne'] at h

/-- Outside its width it is the absolute value. -/
theorem profile_of_le_abs {ε t : ℝ} (hε : 0 < ε) (ht : ε ≤ |t|) : profile ε t = |t| := by
  rw [profile, unitProfile_of_one_le_abs (by rwa [abs_div, abs_of_pos hε, le_div_iff₀ hε, one_mul]),
    abs_div, abs_of_pos hε, mul_div_cancel₀ _ hε.ne']

/-- It is 1-Lipschitz. -/
theorem abs_profile_sub_le {ε : ℝ} (hε : 0 < ε) (t u : ℝ) :
    |profile ε t - profile ε u| ≤ |t - u| := by
  have h := mul_le_mul_of_nonneg_left (abs_unitProfile_sub_le (t / ε) (u / ε)) hε.le
  rwa [← sub_div, abs_div, abs_of_pos hε, mul_div_cancel₀ _ hε.ne',
    ← abs_of_pos hε, ← abs_mul, mul_sub, abs_of_pos hε] at h

/-- It differs from the absolute value by at most a constant times the width. -/
theorem abs_profile_sub_abs_le {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    |profile ε t - (|t|)| ≤ ε * (unitProfile 0) := by
  rw [abs_of_nonneg (sub_nonneg.2 (abs_le_profile hε t))]
  have h := abs_profile_sub_le hε t 0
  rw [sub_zero] at h
  have h0 : profile ε 0 = ε * unitProfile 0 := by simp [profile]
  linarith [le_abs_self (profile ε t - profile ε 0)]

end QuantisationTheory.BVBFV.SeamRegularisation
