/-
The logarithm of a holomorphic function and its averages over discs.
-/
import Mathlib.Analysis.Complex.JensenFormula
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Group.Integral

/-!
# Averages of the logarithm of a holomorphic function

The logarithm of the absolute value of a holomorphic function is at most its average over a disc.

## Main results

* `Supplements.SeveralVariables.log_norm_le_circleAverage`: the inequality for circles.
* `Supplements.SeveralVariables.log_norm_mul_le_setIntegral`: the inequality for discs.
-/

open Set Filter Metric Topology MeasureTheory
open scoped Real

namespace Supplements.SeveralVariables

variable {a : ℂ → ℂ} {z : ℂ} {r s C : ℝ} {g : ℂ → ℝ}

/-- The logarithm of a holomorphic function is at most the average over a circle of a function that
bounds it off its zeros. -/
theorem log_norm_le_circleAverage (hr : 0 < r) (ha : AnalyticOnNhd ℂ a (closedBall z r))
    (h0 : a z ≠ 0) (hg : Measurable g) (hC : ∀ w, |g w| ≤ C)
    (hag : ∀ w ∈ closedBall z r, a w ≠ 0 → Real.log ‖a w‖ ≤ g w) :
    Real.log ‖a z‖ ≤ Real.circleAverage g z r := by
  have hr' : |r| = r := abs_of_pos hr
  rw [← hr'] at ha hag
  have h1 := ha.circleAverage_log_norm hr.ne' h0
  have h2 : 0 ≤ ∑ᶠ u, MeromorphicOn.divisor a (closedBall z |r|) u *
      Real.log (r * ‖z - u‖⁻¹) := by
    refine finsum_nonneg fun u => ?_
    by_cases hu : u ∈ closedBall z |r|
    · refine mul_nonneg (by exact_mod_cast (MeromorphicOn.AnalyticOnNhd.divisor_nonneg ha u)) ?_
      rcases eq_or_ne z u with rfl | hzu
      · simp
      · refine Real.log_nonneg ?_
        rw [← div_eq_mul_inv, one_le_div (norm_pos_iff.2 (sub_ne_zero.2 hzu)), ← dist_eq_norm,
          dist_comm]
        simpa [hr'] using hu
    · rw [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hu]
      simp
  set g' : ℂ → ℝ := fun w => if a w = 0 then 0 else g w
  have h3 : g' =ᶠ[codiscreteWithin (sphere z |r|)] g := by
    refine codiscreteWithin_mono sphere_subset_closedBall ?_
    filter_upwards [ha.preimage_zero_mem_codiscreteWithin h0 (by simp)
      ((isConnected_closedBall (by positivity)))] with w hw
    exact if_neg hw
  have h4 : CircleIntegrable g z r := by
    refine (intervalIntegrable_const (c := C)).mono_fun
      (hg.comp (continuous_circleMap z r).measurable).aestronglyMeasurable
      (ae_of_all _ fun θ => ?_)
    exact (hC _).trans (le_abs_self C)
  have h5 : CircleIntegrable g' z r := h4.congr_codiscreteWithin h3.symm
  rw [← Real.circleAverage_congr_codiscreteWithin h3 hr.ne']
  refine (le_add_of_nonneg_left h2).trans (h1.symm.le.trans ?_)
  refine Real.circleAverage_mono
    (ha.mono sphere_subset_closedBall).meromorphicOn.circleIntegrable_log_norm h5 fun w hw => ?_
  by_cases h : a w = 0
  · simp [g', h]
  · simp only [g', h, if_false]
    exact hag w (sphere_subset_closedBall hw) h

/-- The logarithm of a holomorphic function is at most the average over a disc of a function that
bounds it off its zeros. -/
theorem log_norm_mul_le_setIntegral (hs : 0 < s) (ha : AnalyticOnNhd ℂ a (closedBall z s))
    (h0 : a z ≠ 0) (hg : Measurable g) (hC : ∀ w, |g w| ≤ C)
    (hag : ∀ w ∈ closedBall z s, a w ≠ 0 → Real.log ‖a w‖ ≤ g w) :
    π * s ^ 2 * Real.log ‖a z‖ ≤ ∫ w in ball z s, g w := by
  have h1 : ∫ w in ball z s, g w = ∫ w, (ball 0 s).indicator (fun w => g (z + w)) w := by
    rw [← integral_indicator measurableSet_ball, ← integral_add_left_eq_self _ z]
    refine integral_congr_ae (ae_of_all _ fun w => ?_)
    have hw : z + w ∈ ball z s ↔ w ∈ ball (0 : ℂ) s := by simp
    beta_reduce
    by_cases h : w ∈ ball (0 : ℂ) s
    · rw [indicator_of_mem h, indicator_of_mem (hw.2 h)]
    · rw [indicator_of_notMem h, indicator_of_notMem fun h' => h (hw.1 h')]
  have h2 : ∫ w in ball z s, g w =
      ∫ p in Ioo 0 s ×ˢ Ioo (-π) π, p.1 * g (circleMap z p.1 p.2) := by
    rw [h1, ← Complex.integral_comp_polarCoord_symm]
    refine (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
      (measurableSet_Ioi.prod measurableSet_Ioo) (prod_mono_left Ioo_subset_Ioi_self)
        fun p hp => ?_).trans (setIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo)
          fun p hp => ?_)
    · have hp' : s ≤ p.1 := not_lt.1 fun h => hp.2 ⟨⟨hp.1.1, h⟩, hp.1.2⟩
      rw [indicator_of_notMem, smul_zero]
      rw [mem_ball_zero_iff, Complex.norm_polarCoord_symm, not_lt]
      exact hp'.trans (le_abs_self _)
    · have hmem : Complex.polarCoord.symm p ∈ ball (0 : ℂ) s := by
        rw [mem_ball_zero_iff, Complex.norm_polarCoord_symm, abs_of_pos hp.1.1]
        exact hp.1.2
      rw [indicator_of_mem hmem, smul_eq_mul, Complex.polarCoord_symm_apply, circleMap,
        Complex.exp_mul_I]
      push_cast
      rfl
  have h3 : IntegrableOn (fun p : ℝ × ℝ => p.1 * g (circleMap z p.1 p.2))
      (Ioo 0 s ×ˢ Ioo (-π) π) := by
    refine Measure.integrableOn_of_bounded (M := s * C) ?_ ?_ ?_
    · rw [Measure.volume_eq_prod, Measure.prod_prod]
      exact ENNReal.mul_ne_top (by simp) (by simp)
    · have : Continuous fun p : ℝ × ℝ => circleMap z p.1 p.2 := by
        simp only [circleMap]
        fun_prop
      exact (measurable_fst.mul (hg.comp this.measurable)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with p hp
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hp.1.1]
      exact mul_le_mul hp.1.2.le (hC _) (abs_nonneg _) hs.le
  have h4 : ∀ r ∈ Ioo 0 s, 2 * π * Real.log ‖a z‖ * r ≤
      ∫ θ in Ioo (-π) π, r * g (circleMap z r θ) := fun r hr => by
    have h6 := log_norm_le_circleAverage hr.1 (ha.mono (closedBall_subset_closedBall hr.2.le)) h0 hg
      hC fun w hw => hag w (closedBall_subset_closedBall hr.2.le hw)
    rw [Real.circleAverage_eq_integral_add (-π),
      intervalIntegral.integral_comp_add_right fun θ => g (circleMap z r θ), smul_eq_mul,
      show (0 : ℝ) + -π = -π by ring, show 2 * π + -π = π by ring,
      intervalIntegral.integral_of_le (by linarith [Real.pi_pos]), integral_Ioc_eq_integral_Ioo,
      ← div_eq_inv_mul, le_div_iff₀ (by positivity)] at h6
    rw [integral_const_mul, mul_comm _ r]
    exact mul_le_mul_of_nonneg_left (by linarith) hr.1.le
  have h5 : ∫ r in Ioo 0 s, 2 * π * Real.log ‖a z‖ * r = π * s ^ 2 * Real.log ‖a z‖ := by
    rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hs.le, integral_id]
    ring
  rw [h2, Measure.volume_eq_prod, setIntegral_prod _ h3, ← h5]
  refine setIntegral_mono_on ?_ ?_ measurableSet_Ioo h4
  · exact ((continuous_const.mul continuous_id).continuousOn.integrableOn_Icc).mono_set
      Ioo_subset_Icc_self
  · rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at h3
    exact h3.integral_prod_left

end Supplements.SeveralVariables
