/-
Inequalities for functions with compact support on the plane.
-/
import Canon.Lemmas.Analysis.PeriodicLinearEquation
import Canon.Lemmas.SeibergWitten.VortexLine.LinearEstimate

/-!
# Inequalities on the plane

For functions with compact support on the plane the derivative is bounded by one half of it. Hardy's
inequality bounds `u / z` by the derivative of `u` if `u` is odd, and the inequality for the
oscillator bounds `u` near zero by its values away from zero and its derivative.

## Main results

* `SeibergWitten.PlaneVortex.integral_norm_fderiv_sq_le`: the bound of the derivative.
* `SeibergWitten.PlaneVortex.integral_norm_sq_div_le`: Hardy's inequality for odd functions.
* `SeibergWitten.PlaneVortex.integral_mul_norm_sq_le`: the inequality for the oscillator.
-/

open Complex Metric MeasureTheory Set SeibergWitten.VortexLine StableMappingClass.Moduli
open scoped ComplexConjugate ContDiff

noncomputable section

namespace SeibergWitten.PlaneVortex

variable {u : ℂ → ℂ}

/-- Both halves of the derivative of a function with compact support have the same norm. -/
theorem integral_norm_wirtinger_sq (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u) :
    ∫ z, ‖2 * wirtinger u z‖ ^ 2 = ∫ z, ‖2 * wirtingerBar u z‖ ^ 2 := by
  have h1 := integral_norm_sq_del (q := fun _ => 0) contDiff_const hu hc
  have h0 (z : ℂ) : wirtinger (fun _ => 0) z = 0 := by simp [wirtinger]
  simpa only [del, dbar, map_zero, mul_zero, zero_mul, sub_zero, h0, zero_im, add_zero] using h1

theorem integrable_norm_wirtinger_sq (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u) :
    Integrable (fun z => ‖2 * wirtinger u z‖ ^ 2) ∧
      Integrable fun z => ‖2 * wirtingerBar u z‖ ^ 2 := by
  have h {f : ℂ → ℂ} (hf : Continuous f) (hc : HasCompactSupport f) :
      Integrable fun z => ‖2 * f z‖ ^ 2 := by
    have h1 : HasCompactSupport fun z => ‖2 * f z‖ ^ 2 :=
      hc.comp_left (g := fun a : ℂ => ‖2 * a‖ ^ 2) (by simp)
    exact ((continuous_const.mul hf).norm.pow 2).integrable_of_hasCompactSupport h1
  exact ⟨h (contDiff_wirtinger hu).1.continuous (hasCompactSupport_wirtinger hc).1,
    h (contDiff_wirtinger hu).2.continuous (hasCompactSupport_wirtinger hc).2⟩

/-- **The derivative of a function with compact support** is bounded by one half of it. -/
theorem integral_norm_fderiv_sq_le (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u) :
    ∫ z, ‖fderiv ℝ u z‖ ^ 2 ≤ ∫ z, ‖2 * wirtingerBar u z‖ ^ 2 := by
  obtain ⟨hi1, hi2⟩ := integrable_norm_wirtinger_sq hu hc
  have h1 := integral_mono_of_nonneg (.of_forall fun z => by positivity)
    ((hi1.fun_add hi2).const_mul (1 / 2)) (.of_forall fun z => (norm_fderiv_sq_le u z).trans_eq
      (show _ = 1 / 2 * (‖2 * wirtinger u z‖ ^ 2 + ‖2 * wirtingerBar u z‖ ^ 2) by
        rw [norm_mul, norm_mul, norm_ofNat]
        ring))
  rw [integral_const_mul, integral_add hi1 hi2, integral_norm_wirtinger_sq hu hc] at h1
  linarith

/-- **Hardy's inequality** for odd functions. -/
theorem integral_norm_sq_div_le (hu : ContDiff ℝ 1 u) (hc : HasCompactSupport u)
    (ho : ∀ z, u (-z) = -u z) : Integrable (fun z => ‖u z‖ ^ 2 / ‖z‖ ^ 2) ∧
      ∫ z, ‖u z‖ ^ 2 / ‖z‖ ^ 2 ≤ 4 * ∫ z, ‖fderiv ℝ u z‖ ^ 2 := by
  have hd := hu.continuous_fderiv one_ne_zero
  let F (φ : ℝ) (z : ℂ) : ℝ := ‖fderiv ℝ u (exp (φ * I) * z)‖ ^ 2
  have hF : Continuous fun p : ℝ × ℂ => F p.1 p.2 := (hd.comp (by fun_prop)).norm.pow 2
  have hpt (z : ℂ) : ‖u z‖ ^ 2 / ‖z‖ ^ 2 ≤ Real.pi / 4 * ∫ φ in 0..Real.pi, F φ z := by
    have h1 (φ : ℝ) : HasDerivAt (fun φ : ℝ => u (exp (φ * I) * z))
        (fderiv ℝ u (exp (φ * I) * z) (exp (φ * I) * I * z)) φ := by
      have h2 : HasDerivAt (fun φ : ℝ => exp (φ * I) * z) (exp (φ * I) * I * z) φ := by
        simpa using (((hasDerivAt_id (φ : ℂ)).mul_const I).cexp.comp_ofReal).mul_const z
      exact (hu.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt φ h2
    have h3 : Continuous fun φ : ℝ => fderiv ℝ u (exp (φ * I) * z) (exp (φ * I) * I * z) :=
      (hd.comp (by fun_prop)).clm_apply (by fun_prop)
    have h4 : Continuous fun φ : ℝ => ‖fderiv ℝ u (exp (φ * I) * z)‖ := (hd.comp (by fun_prop)).norm
    have h5 := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun φ _ => h1 φ)
      (h3.intervalIntegrable 0 Real.pi)
    have h6 : 2 * ‖u z‖ ≤ ‖z‖ * ∫ φ in 0..Real.pi, ‖fderiv ℝ u (exp (φ * I) * z)‖ := by
      have h7 := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) Real.pi_pos.le
        (f := fun φ : ℝ => fderiv ℝ u (exp (φ * I) * z) (exp (φ * I) * I * z))
        (g := fun φ : ℝ => ‖z‖ * ‖fderiv ℝ u (exp (φ * I) * z)‖)
        (.of_forall fun φ _ => (ContinuousLinearMap.le_opNorm _ _).trans_eq (by
          rw [norm_mul, norm_mul, norm_exp_ofReal_mul_I, norm_I, one_mul, one_mul, mul_comm]))
        ((continuous_const.mul h4).intervalIntegrable 0 Real.pi)
      rw [h5, exp_pi_mul_I, ofReal_zero, zero_mul, exp_zero, one_mul, neg_one_mul, ho, ← neg_add',
        norm_neg, ← two_mul, norm_mul, norm_ofNat] at h7
      rwa [← intervalIntegral.integral_const_mul]
    have h7 := PeriodicLinearEquation.sq_integral_le h4 Real.pi_pos
    refine div_le_of_le_mul₀ (by positivity) ?_ ?_
    · exact mul_nonneg (by positivity) (intervalIntegral.integral_nonneg Real.pi_pos.le
        fun φ _ => sq_nonneg _)
    · have h8 := pow_le_pow_left₀ (by positivity) h6 2
      rw [mul_pow, mul_pow] at h8
      have h9 := mul_le_mul_of_nonneg_left h7 (sq_nonneg ‖z‖)
      linarith
  obtain ⟨R, hR, hsupp⟩ := hc.isBounded.subset_ball_lt 0 0
  have hFR (φ : ℝ) (z : ℂ) (hz : R ≤ ‖z‖) : F φ z = 0 := by
    have h1 : exp (φ * I) * z ∉ tsupport u := fun h => by
      have h2 := mem_ball_zero_iff.1 (hsupp h)
      rw [norm_mul, norm_exp_ofReal_mul_I, one_mul] at h2
      exact h2.not_ge hz
    simp [F, fderiv_of_notMem_tsupport ℝ h1]
  have hFi : Integrable (fun p : ℝ × ℂ => F p.1 p.2)
      ((volume.restrict (Ioc 0 Real.pi)).prod volume) := by
    rw [← Measure.restrict_univ (μ := (volume : Measure ℂ)), Measure.prod_restrict]
    refine IntegrableOn.of_forall_sdiff_eq_zero (s := Icc 0 Real.pi ×ˢ closedBall 0 R)
      (hF.continuousOn.integrableOn_compact (isCompact_Icc.prod (isCompact_closedBall 0 R)))
      (measurableSet_Ioc.prod MeasurableSet.univ) fun p hp => hFR p.1 p.2 ?_
    by_contra! h
    exact hp.2 ⟨Ioc_subset_Icc_self hp.1.1, mem_closedBall_zero_iff.2 h.le⟩
  have hFz (φ : ℝ) : ∫ z, F φ z = ∫ z, ‖fderiv ℝ u z‖ ^ 2 := by
    have h1 := (rotation (Circle.exp φ)).measurePreserving.integral_comp
      (rotation (Circle.exp φ)).toHomeomorph.measurableEmbedding fun z => ‖fderiv ℝ u z‖ ^ 2
    simpa only [rotation_apply, Circle.coe_exp] using h1
  have h1 : ∫ z, Real.pi / 4 * ∫ φ in 0..Real.pi, F φ z =
      Real.pi / 4 * (Real.pi * ∫ z, ‖fderiv ℝ u z‖ ^ 2) := by
    rw [integral_const_mul]
    simp only [intervalIntegral.integral_of_le Real.pi_pos.le]
    rw [← integral_integral_swap hFi]
    simp only [hFz]
    rw [setIntegral_const, measureReal_def, Real.volume_Ioc, sub_zero,
      ENNReal.toReal_ofReal Real.pi_pos.le, smul_eq_mul]
  have h2 : Integrable fun z => Real.pi / 4 * ∫ φ in 0..Real.pi, F φ z := by
    simp only [intervalIntegral.integral_of_le Real.pi_pos.le]
    exact hFi.integral_prod_right.const_mul _
  have h3 : Integrable fun z => ‖u z‖ ^ 2 / ‖z‖ ^ 2 := by
    refine h2.mono' ?_ (.of_forall fun z => ?_)
    · exact ((hu.continuous.norm.pow 2).measurable.div
        (continuous_norm.pow 2).measurable).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (by positivity)]
      exact hpt z
  refine ⟨h3, (integral_mono h3 h2 hpt).trans (h1.trans_le ?_)⟩
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (integral_nonneg fun _ => sq_nonneg _)
  nlinarith [Real.pi_le_four, Real.pi_pos]

/-- The function `z / (1 + l |z|²)`. -/
private theorem exists_wirtinger_eq {l : ℝ} (hl : 0 < l) : ∃ h : ℂ → ℂ, ContDiff ℝ ∞ h ∧
    ∀ z, wirtinger h z = (((1 + l * ‖z‖ ^ 2)⁻¹ ^ 2 : ℝ) : ℂ) ∧
      ‖h z‖ = ‖z‖ * (1 + l * ‖z‖ ^ 2)⁻¹ := by
  have h0 (z : ℂ) : 0 < 1 + l * ‖z‖ ^ 2 := by positivity
  have hh : ContDiff ℝ ∞ fun z : ℂ => z * ((1 + l * ‖z‖ ^ 2)⁻¹ : ℝ) :=
    contDiff_id.mul (ofRealCLM.contDiff.comp ((contDiff_const.add
      (contDiff_const.mul (contDiff_norm_sq ℝ))).inv fun z => (h0 z).ne'))
  refine ⟨_, hh, fun z => ⟨?_, ?_⟩⟩
  · have hd : DifferentiableAt ℝ (fun w : ℂ => w) z := differentiableAt_fun_id
    have hdc : DifferentiableAt ℝ (fun w : ℂ => conj w) z := conjCLE.differentiableAt
    have hid := wirtinger_of_differentiableAt (f := fun w : ℂ => w) (z := z) differentiableAt_fun_id
    have hq0 (w : ℂ) : ((1 + l * ‖w‖ ^ 2)⁻¹ : ℝ) * (1 + l * (w * conj w)) = 1 := by
      rw [mul_conj']
      have h1 := inv_mul_cancel₀ (h0 w).ne'
      exact_mod_cast h1
    have h1 : (fun w : ℂ => w * ((1 + l * ‖w‖ ^ 2)⁻¹ : ℝ) * (1 + l * (w * conj w))) = fun w => w :=
      funext fun w => by rw [mul_assoc, hq0, mul_one]
    have h2 := congrFun (congrArg wirtinger h1) z
    rw [(wirtinger_mul (hh.differentiable (by simp) z) ((differentiableAt_const (1 : ℂ)).fun_add
      ((hd.fun_mul hdc).const_mul (l : ℂ)))).1, (wirtinger_add (differentiableAt_const (1 : ℂ))
        ((hd.fun_mul hdc).const_mul (l : ℂ))).1, (wirtinger_const_mul _ (hd.fun_mul hdc)).1,
      (wirtinger_mul hd hdc).1, (wirtinger_conj hd).1, hid.1, hid.2,
      (wirtinger_of_differentiableAt (differentiableAt_const _)).1, deriv_const, deriv_id''] at h2
    simp only [map_zero, mul_zero, add_zero, zero_add, one_mul] at h2
    rw [ofReal_pow]
    linear_combination (((1 + l * ‖z‖ ^ 2)⁻¹ : ℝ) : ℂ) * h2 - (((1 + l * ‖z‖ ^ 2)⁻¹ : ℝ) +
      wirtinger (fun z : ℂ => z * ((1 + l * ‖z‖ ^ 2)⁻¹ : ℝ)) z) * hq0 z
  · rw [norm_mul, norm_real, Real.norm_of_nonneg (inv_pos.2 (h0 z)).le]

/-- The inequality for the oscillator at a point. -/
private theorem mul_norm_sq_le {h : ℂ → ℂ} {l p : ℝ} {z : ℂ} (hl : 0 < l)
    (hh : DifferentiableAt ℝ h z) (hu : DifferentiableAt ℝ u z)
    (h1 : wirtinger h z = ((p ^ 2 : ℝ) : ℂ)) (h2 : ‖h z‖ = ‖z‖ * p) : l * p ^ 2 * ‖u z‖ ^ 2 ≤
      l * (wirtinger (fun z => h z * (u z * conj (u z))) z).re +
        (1 / 2 * ((l * ‖z‖ * p) ^ 2 * ‖u z‖ ^ 2) +
          1 / 4 * (‖2 * wirtinger u z‖ ^ 2 + ‖2 * wirtingerBar u z‖ ^ 2)) := by
  have hus : DifferentiableAt ℝ (fun z => conj (u z)) z := conjCLE.differentiableAt.comp z hu
  have h4 : ‖h z * (wirtinger u z * conj (u z) + u z * conj (wirtingerBar u z))‖ ≤
      ‖z‖ * p * (‖u z‖ * (‖wirtinger u z‖ + ‖wirtingerBar u z‖)) := by
    rw [norm_mul, h2]
    refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans_eq ?_) (h2 ▸ norm_nonneg _)
    rw [norm_mul, norm_mul, norm_conj, norm_conj]
    ring
  have h5 := (neg_le_abs _).trans ((abs_re_le_norm _).trans h4)
  rw [(wirtinger_mul hh (hu.fun_mul hus)).1, h1, (wirtinger_mul hu hus).1, (wirtinger_conj hu).1,
    mul_conj', ← ofReal_pow, ← ofReal_mul, add_re, ofReal_re, norm_mul, norm_mul, norm_ofNat]
  have h6 := mul_le_mul_of_nonneg_left h5 hl.le
  linarith [sq_nonneg (l * (‖z‖ * p * ‖u z‖) - (‖wirtinger u z‖ + ‖wirtingerBar u z‖)),
    sq_nonneg (‖wirtinger u z‖ - ‖wirtingerBar u z‖)]

/-- **The inequality for the oscillator**: a function is bounded near zero by its values away from
zero and its derivative. -/
theorem integral_mul_norm_sq_le (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u) {l : ℝ}
    (hl : 0 < l) : ∫ z, l * (1 + l * ‖z‖ ^ 2)⁻¹ ^ 2 * ‖u z‖ ^ 2 ≤
      ∫ z, ((l * ‖z‖ * (1 + l * ‖z‖ ^ 2)⁻¹) ^ 2 * ‖u z‖ ^ 2 + ‖2 * wirtingerBar u z‖ ^ 2) := by
  obtain ⟨h, hh, hz⟩ := exists_wirtinger_eq hl
  have hF : ContDiff ℝ ∞ fun z => h z * (u z * conj (u z)) :=
    hh.mul (hu.mul (conjCLE.contDiff.comp hu))
  have hFc : HasCompactSupport fun z => h z * (u z * conj (u z)) := hc.mul_right.mul_left
  have hW := (contDiff_wirtinger hF).1.continuous.integrable_of_hasCompactSupport (μ := volume)
    (hasCompactSupport_wirtinger hFc).1
  have hi1 : Integrable fun z => (wirtinger (fun z => h z * (u z * conj (u z))) z).re := hW.re
  have hq : Continuous fun z : ℂ => (l * ‖z‖ * (1 + l * ‖z‖ ^ 2)⁻¹) ^ 2 :=
    ((continuous_const.mul continuous_norm).mul ((by fun_prop : Continuous fun z : ℂ =>
      1 + l * ‖z‖ ^ 2).inv₀ fun z => by positivity)).pow 2
  have hus2 : HasCompactSupport fun z => ‖u z‖ ^ 2 :=
    hc.comp_left (g := fun a : ℂ => ‖a‖ ^ 2) (by simp)
  have hi2 : Integrable fun z => (l * ‖z‖ * (1 + l * ‖z‖ ^ 2)⁻¹) ^ 2 * ‖u z‖ ^ 2 :=
    (hq.mul (hu.continuous.norm.pow 2)).integrable_of_hasCompactSupport hus2.mul_left
  obtain ⟨hi3, hi4⟩ := integrable_norm_wirtinger_sq hu hc
  have h5 : ∫ z, (wirtinger (fun z => h z * (u z * conj (u z))) z).re = 0 := by
    rw [← Complex.zero_re, ← (integral_wirtinger_eq_zero (hF.of_le (by simp)) hFc).1]
    exact integral_re hW
  have h4 := integral_mono_of_nonneg (μ := volume) (.of_forall fun z => by positivity)
    ((hi1.const_mul l).fun_add ((hi2.const_mul (1 / 2)).fun_add
      ((hi3.fun_add hi4).const_mul (1 / 4)))) (.of_forall fun z => mul_norm_sq_le hl
        (hh.differentiable (by simp) z) (hu.differentiable (by simp) z) (hz z).1 (hz z).2)
  have h6 : 0 ≤ ∫ z, (l * ‖z‖ * (1 + l * ‖z‖ ^ 2)⁻¹) ^ 2 * ‖u z‖ ^ 2 :=
    integral_nonneg fun z => by positivity
  have h7 : 0 ≤ ∫ z, ‖2 * wirtingerBar u z‖ ^ 2 := integral_nonneg fun z => by positivity
  rw [integral_add (hi1.const_mul l) ((hi2.const_mul (1 / 2)).fun_add
    ((hi3.fun_add hi4).const_mul (1 / 4))), integral_add (hi2.const_mul (1 / 2))
      ((hi3.fun_add hi4).const_mul (1 / 4)), integral_const_mul, integral_const_mul,
    integral_const_mul, integral_add hi3 hi4, integral_norm_wirtinger_sq hu hc, h5] at h4
  rw [integral_add hi2 hi4]
  linarith

end SeibergWitten.PlaneVortex
