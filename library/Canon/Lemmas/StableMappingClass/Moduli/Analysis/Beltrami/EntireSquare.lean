/-
Square integrable entire functions vanish.
-/
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Square integrable entire functions

The integral of an entire function over a disc is the area times the value at the centre, so by
the inequality of Cauchy and Schwarz the value is `O(R⁻¹)` for a square integrable one.

## Main statements

* `StableMappingClass.Moduli.setIntegral_ball_eq_of_differentiable`: the mean value on discs.
* `StableMappingClass.Moduli.eq_zero_of_differentiable_of_integrable_sq`: vanishing.
-/

open Complex MeasureTheory Metric Set
open scoped Real

noncomputable section

namespace StableMappingClass.Moduli

variable {f : ℂ → ℂ}

/-- The mean value property on discs about the origin, for a function differentiable on the
closed disc. -/
theorem setIntegral_ball_eq_of_differentiableOn {R : ℝ}
    (hf : DifferentiableOn ℂ f (closedBall 0 R)) (hR : 0 < R) :
    ∫ z in ball (0 : ℂ) R, f z = (π * R ^ 2 : ℝ) • f 0 := by
  have hp : ∀ p ∈ polarCoord.target,
      p.1 • (ball (0 : ℂ) R).indicator f (Complex.polarCoord.symm p) =
      (Ioo 0 R ×ˢ Ioo (-π) π).indicator (fun q => q.1 • f (circleMap 0 q.1 q.2)) p := by
    rintro ⟨r, θ⟩ ⟨hr : 0 < r, hθ⟩
    have he : Complex.polarCoord.symm (r, θ) = circleMap 0 r θ := by
      rw [Complex.polarCoord_symm_apply, circleMap, zero_add, exp_mul_I]
      simp [ofReal_cos, ofReal_sin]
    have hb : circleMap 0 r θ ∈ ball (0 : ℂ) R ↔ r < R := by simp [abs_of_pos hr]
    rw [he]
    by_cases h : r < R
    · rw [indicator_of_mem (hb.2 h),
        indicator_of_mem (show (r, θ) ∈ Ioo 0 R ×ˢ Ioo (-π) π from ⟨⟨hr, h⟩, hθ⟩)]
    · rw [indicator_of_notMem (mt hb.1 h), indicator_of_notMem (fun hq => h hq.1.2), smul_zero]
  rw [← integral_indicator measurableSet_ball, ← Complex.integral_comp_polarCoord_symm,
    setIntegral_congr_fun polarCoord.open_target.measurableSet hp,
    setIntegral_indicator (measurableSet_Ioo.prod measurableSet_Ioo),
    inter_eq_self_of_subset_right (by
      rw [polarCoord_target]
      exact prod_mono Ioo_subset_Ioi_self Subset.rfl), Measure.volume_eq_prod]
  have hc : ContinuousOn (fun q : ℝ × ℝ => q.1 • f (circleMap 0 q.1 q.2))
      (Icc 0 R ×ˢ Icc (-π) π) :=
    continuousOn_fst.smul (hf.continuousOn.comp (by unfold circleMap; fun_prop)
      fun q hq => by simpa [abs_of_nonneg hq.1.1] using hq.1.2)
  have hint : IntegrableOn (fun q : ℝ × ℝ => q.1 • f (circleMap 0 q.1 q.2))
      (Ioo 0 R ×ˢ Ioo (-π) π) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact (hc.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  rw [setIntegral_prod _ hint]
  have hcirc : ∀ r ∈ Ioo 0 R, ∫ θ in Ioo (-π) π, f (circleMap 0 r θ) = (2 * π) • f 0 := by
    intro r hr
    have h := (hf.diffContOnCl_ball (U := closedBall 0 R)
      (closedBall_subset_closedBall (show |r| ≤ R by rw [abs_of_pos hr.1]; exact hr.2.le))).circleAverage
    rw [Real.circleAverage_def] at h
    rw [← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -π ≤ π), ← h,
      smul_inv_smul₀ (by positivity)]
    have hper : Function.Periodic (fun θ => f (circleMap 0 r θ)) (2 * π) :=
      (periodic_circleMap 0 r).comp f
    simpa [two_mul, neg_add_eq_sub] using hper.intervalIntegral_add_eq (-π) 0
  simp_rw [integral_smul]
  rw [setIntegral_congr_fun measurableSet_Ioo fun r hr => congrArg (r • ·) (hcirc r hr)]
  rw [integral_smul_const, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hR.le, integral_id, smul_smul]
  congr 1
  ring

/-- The mean value property on discs about the origin, for an entire function. -/
theorem setIntegral_ball_eq_of_differentiable (hf : Differentiable ℂ f) {R : ℝ} (hR : 0 < R) :
    ∫ z in ball (0 : ℂ) R, f z = (π * R ^ 2 : ℝ) • f 0 :=
  setIntegral_ball_eq_of_differentiableOn hf.differentiableOn hR

/-- An entire function with integrable square is zero. -/
theorem eq_zero_of_differentiable_of_integrable_sq (hf : Differentiable ℂ f)
    (hi : Integrable fun z => ‖f z‖ ^ 2) : f = 0 := by
  refine funext fun c => norm_le_zero_iff.1 ?_
  set M := ∫ z, ‖f z‖ ^ 2
  have key : ∀ R : ℝ, 0 < R → ‖f c‖ * R ≤ (1 + M / π) / 2 := by
    intro R hR
    have hg : Differentiable ℂ fun z => f (z + c) := hf.comp (differentiable_id.add_const c)
    have hgi : Integrable fun z => ‖f (z + c)‖ ^ 2 := hi.comp_add_right c
    have hM : ∫ z, ‖f (z + c)‖ ^ 2 = M := integral_add_right_eq_self (fun z => ‖f z‖ ^ 2) c
    have h1 : π * R ^ 2 * ‖f c‖ ≤ ∫ z in ball (0 : ℂ) R, ‖f (z + c)‖ := by
      have h := norm_integral_le_integral_norm (μ := volume.restrict (ball (0 : ℂ) R))
        fun z => f (z + c)
      rwa [setIntegral_ball_eq_of_differentiable hg hR, norm_smul,
        Real.norm_of_nonneg (by positivity), zero_add] at h
    have h2 : ∀ z, ‖f (z + c)‖ ≤ 1 / (2 * R) + R / 2 * ‖f (z + c)‖ ^ 2 := by
      intro z
      have : 0 ≤ (1 - R * ‖f (z + c)‖) ^ 2 / (2 * R) := by positivity
      have he : (1 - R * ‖f (z + c)‖) ^ 2 / (2 * R) =
          1 / (2 * R) + R / 2 * ‖f (z + c)‖ ^ 2 - ‖f (z + c)‖ := by field_simp; ring
      linarith
    have hfin : volume (ball (0 : ℂ) R) ≠ ⊤ := measure_ball_lt_top.ne
    have h3 : ∫ z in ball (0 : ℂ) R, ‖f (z + c)‖ ≤
        π * R ^ 2 / (2 * R) + R / 2 * M := by
      refine (setIntegral_mono_on ?_ (((integrableOn_const hfin).add
        (hgi.integrableOn.const_mul (R / 2)))) measurableSet_ball fun z _ => h2 z).trans ?_
      · exact (hg.continuous.norm.continuousOn.integrableOn_compact
          (isCompact_closedBall 0 R)).mono_set ball_subset_closedBall
      simp only [Pi.add_apply]
      rw [integral_add (integrableOn_const (C := 1 / (2 * R)) hfin) (hgi.integrableOn.const_mul _),
        setIntegral_const, integral_const_mul, measureReal_def, Complex.volume_ball, ← hM]
      refine add_le_add ?_ (mul_le_mul_of_nonneg_left
        (setIntegral_le_integral hgi (ae_of_all _ fun z => by positivity)) (by positivity))
      simp [ENNReal.toReal_mul, ENNReal.toReal_ofReal hR.le]
      exact le_of_eq (by field_simp)
    have h4 : π * R * (‖f c‖ * R) ≤ π * R * ((1 + M / π) / 2) := by
      have e : π * R * ((1 + M / π) / 2) = π * R ^ 2 / (2 * R) + R / 2 * M := by
        field_simp
      rw [e]
      linarith
    exact le_of_mul_le_mul_left h4 (by positivity)
  by_contra h
  push Not at h
  obtain ⟨n, hn⟩ := exists_nat_gt (max 0 ((1 + M / π) / 2 / ‖f c‖))
  have := key n (lt_of_le_of_lt (le_max_left _ _) hn)
  have hq := lt_of_le_of_lt (le_max_right _ _) hn
  rw [div_lt_iff₀ h] at hq
  linarith

end StableMappingClass.Moduli
