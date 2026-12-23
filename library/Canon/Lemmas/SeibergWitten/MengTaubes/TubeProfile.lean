/-
A map of the plane to the unit sphere which covers it once and is the north pole far out.
-/
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# A map of degree minus one from the plane to the sphere

The map `SeibergWitten.tubeSphereMap` sends the plane to the unit sphere of `ℝ³`: the small disc
goes to the south pole, the circle of squared radius `ρ` goes to a parallel, turned positively,
whose height rises with `ρ`, and everything outside the unit disc goes to the north pole.  The
pull-back of the area form has integral `-4π`.

## Main results

* `SeibergWitten.area_tubeSphereMap`: the pull-back of the area form.
* `SeibergWitten.integral_area_tubeSphereMap`: its integral.
-/

open Real Set MeasureTheory Metric Module
open scoped ContDiff Matrix Topology

noncomputable section

namespace SeibergWitten

/-- The angle from the south pole of the parallel over the squared radius `ρ`. -/
def tubeAngle (ρ : ℝ) : ℝ := π * smoothTransition (2 * ρ - 1 / 2)

/-- The height of the parallel over the squared radius `ρ`. -/
def tubeHeight (ρ : ℝ) : ℝ := -cos (tubeAngle ρ)

/-- The radius of the parallel over the squared radius `ρ`, divided by `√ρ`. -/
def tubeRadial (ρ : ℝ) : ℝ := sin (tubeAngle ρ) / √ρ

/-- The map of the plane to the unit sphere. -/
def tubeSphereMap (w : ℂ) : Fin 3 → ℝ :=
  ![w.re * tubeRadial (Complex.normSq w), w.im * tubeRadial (Complex.normSq w),
    tubeHeight (Complex.normSq w)]

/-- The angle is zero up to squared radius `1/4`. -/
theorem tubeAngle_of_le {ρ : ℝ} (h : ρ ≤ 1 / 4) : tubeAngle ρ = 0 := by
  rw [tubeAngle, smoothTransition.zero_of_nonpos (by linarith), mul_zero]

/-- The angle is `π` from squared radius `3/4` on. -/
theorem tubeAngle_of_ge {ρ : ℝ} (h : 3 / 4 ≤ ρ) : tubeAngle ρ = π := by
  rw [tubeAngle, smoothTransition.one_of_one_le (by linarith), mul_one]

/-- The angle is smooth. -/
theorem contDiff_tubeAngle : ContDiff ℝ ∞ tubeAngle :=
  contDiff_const.mul
    (smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const))

/-- The height is smooth. -/
theorem contDiff_tubeHeight : ContDiff ℝ ∞ tubeHeight :=
  (contDiff_cos.comp contDiff_tubeAngle).neg

/-- The radial factor is smooth: it vanishes near the origin. -/
theorem contDiff_tubeRadial : ContDiff ℝ ∞ tubeRadial := by
  refine contDiff_iff_contDiffAt.2 fun ρ => ?_
  rcases lt_or_ge ρ (1 / 4) with h | h
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds h] with r hr
    simp [tubeRadial, tubeAngle_of_le (le_of_lt hr)]
  · exact (contDiff_sin.comp contDiff_tubeAngle).contDiffAt.div
      (contDiffAt_sqrt (by linarith : ρ ≠ 0)) (sqrt_ne_zero'.2 (by linarith))

/-- The parallels lie on the unit sphere. -/
theorem mul_tubeRadial_sq_add (ρ : ℝ) : ρ * tubeRadial ρ ^ 2 + tubeHeight ρ ^ 2 = 1 := by
  rcases le_or_gt ρ (1 / 4) with h | h
  · simp [tubeRadial, tubeHeight, tubeAngle_of_le h]
  · rw [tubeRadial, tubeHeight, div_pow, sq_sqrt (by linarith), mul_div_cancel₀ _ (by linarith),
      neg_sq, sin_sq_add_cos_sq]

/-- The derivative of the identity of the sphere. -/
theorem tubeRadial_deriv_eq (ρ : ℝ) :
    tubeRadial ρ ^ 2 + 2 * ρ * tubeRadial ρ * deriv tubeRadial ρ +
      2 * tubeHeight ρ * deriv tubeHeight ρ = 0 := by
  have ha := ((contDiff_tubeRadial.differentiable (by simp)) ρ).hasDerivAt
  have hb := ((contDiff_tubeHeight.differentiable (by simp)) ρ).hasDerivAt
  have h := ((hasDerivAt_id ρ).mul (ha.pow 2)).add (hb.pow 2)
  have h' : HasDerivAt (fun r => r * tubeRadial r ^ 2 + tubeHeight r ^ 2) 0 ρ := by
    simp only [mul_tubeRadial_sq_add]
    exact hasDerivAt_const _ _
  have e := h.unique (h' : HasDerivAt (id * tubeRadial ^ 2 + tubeHeight ^ 2) 0 ρ)
  simp only [id_eq, Nat.cast_ofNat, Pi.pow_apply] at e
  linear_combination e

/-- The map is smooth. -/
theorem contDiff_tubeSphereMap : ContDiff ℝ ∞ tubeSphereMap := by
  have hn : ContDiff ℝ ∞ fun w : ℂ => Complex.normSq w := by
    simp only [Complex.normSq_apply]
    exact (Complex.reCLM.contDiff.mul Complex.reCLM.contDiff).add
      (Complex.imCLM.contDiff.mul Complex.imCLM.contDiff)
  refine contDiff_pi.2 fun i => ?_
  fin_cases i
  · exact Complex.reCLM.contDiff.mul (contDiff_tubeRadial.comp hn)
  · exact Complex.imCLM.contDiff.mul (contDiff_tubeRadial.comp hn)
  · exact contDiff_tubeHeight.comp hn

/-- The values lie on the unit sphere. -/
theorem sum_sq_tubeSphereMap (w : ℂ) : ∑ i, tubeSphereMap w i ^ 2 = 1 := by
  have h := mul_tubeRadial_sq_add (Complex.normSq w)
  rw [Fin.sum_univ_three]
  simp only [tubeSphereMap, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Complex.normSq_apply] at h ⊢
  linear_combination h

/-- Outside the unit disc the map is the north pole. -/
theorem tubeSphereMap_of_one_le {w : ℂ} (h : 1 ≤ ‖w‖) : tubeSphereMap w = ![0, 0, 1] := by
  have hρ : 3 / 4 ≤ Complex.normSq w := by
    rw [Complex.normSq_eq_norm_sq]
    nlinarith
  simp [tubeSphereMap, tubeRadial, tubeHeight, tubeAngle_of_ge hρ]

/-- **The pull-back of the area form.** -/
theorem area_tubeSphereMap (w : ℂ) :
    tubeSphereMap w ⬝ᵥ (fderiv ℝ tubeSphereMap w 1 ⨯₃ fderiv ℝ tubeSphereMap w Complex.I) =
      -2 * deriv tubeHeight (Complex.normSq w) := by
  have key : ∀ v, fderiv ℝ tubeSphereMap w v =
      ![v.re * tubeRadial (Complex.normSq w) +
          w.re * (deriv tubeRadial (Complex.normSq w) * (2 * (w.re * v.re + w.im * v.im))),
        v.im * tubeRadial (Complex.normSq w) +
          w.im * (deriv tubeRadial (Complex.normSq w) * (2 * (w.re * v.re + w.im * v.im))),
        deriv tubeHeight (Complex.normSq w) * (2 * (w.re * v.re + w.im * v.im))] := by
    intro v
    have hre : HasFDerivAt (fun z : ℂ => z.re) Complex.reCLM w := Complex.reCLM.hasFDerivAt
    have him : HasFDerivAt (fun z : ℂ => z.im) Complex.imCLM w := Complex.imCLM.hasFDerivAt
    have hn : HasFDerivAt (fun z : ℂ => Complex.normSq z)
        ((w.re • Complex.reCLM + w.re • Complex.reCLM) +
          (w.im • Complex.imCLM + w.im • Complex.imCLM)) w := by
      simp only [Complex.normSq_apply]
      exact (hre.mul hre).add (him.mul him)
    have hD := ((contDiff_tubeSphereMap.differentiable (by simp)) w).hasFDerivAt
    have hi : ∀ i, HasFDerivAt (fun z => tubeSphereMap z i)
        ((ContinuousLinearMap.proj i).comp (fderiv ℝ tubeSphereMap w)) w :=
      fun i => (hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ => ℝ) i (tubeSphereMap w)).comp w hD
    have ha := ((contDiff_tubeRadial.differentiable (by simp))
      (Complex.normSq w)).hasDerivAt.comp_hasFDerivAt w hn
    have hb := ((contDiff_tubeHeight.differentiable (by simp))
      (Complex.normSq w)).hasDerivAt.comp_hasFDerivAt w hn
    funext i
    fin_cases i
    · refine (congrArg (fun L : ℂ →L[ℝ] ℝ => L v) ((hi 0).unique (hre.mul ha))).trans ?_
      simp
      ring
    · refine (congrArg (fun L : ℂ →L[ℝ] ℝ => L v) ((hi 1).unique (him.mul ha))).trans ?_
      simp
      ring
    · refine (congrArg (fun L : ℂ →L[ℝ] ℝ => L v) ((hi 2).unique hb)).trans ?_
      simp
      ring
  rw [key, key]
  have h1 := tubeRadial_deriv_eq (Complex.normSq w)
  have h2 := mul_tubeRadial_sq_add (Complex.normSq w)
  simp only [cross_apply, tubeSphereMap, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Complex.one_re, Complex.one_im, Complex.I_re,
    Complex.I_im]
  rw [Complex.normSq_apply] at *
  linear_combination tubeHeight (w.re * w.re + w.im * w.im) * h1 -
    2 * deriv tubeHeight (w.re * w.re + w.im * w.im) * h2

/-- The pull-back of the area form vanishes outside the unit disc. -/
theorem deriv_tubeHeight_of_one_le {ρ : ℝ} (h : 1 ≤ ρ) : deriv tubeHeight ρ = 0 := by
  have : tubeHeight =ᶠ[𝓝 ρ] fun _ => 1 := by
    filter_upwards [Ioi_mem_nhds (show (3 / 4 : ℝ) < ρ by linarith)] with r hr
    simp [tubeHeight, tubeAngle_of_ge (le_of_lt hr)]
  rw [this.deriv_eq, deriv_const]

/-- **The integral of the pull-back of the area form is `-4π`.** -/
theorem integral_area_tubeSphereMap :
    ∫ w : ℂ, -2 * deriv tubeHeight (Complex.normSq w) = -(4 * π) := by
  have hc : Continuous (deriv tubeHeight) :=
    contDiff_tubeHeight.continuous_deriv (by simp)
  simp only [Complex.normSq_eq_norm_sq]
  rw [integral_fun_norm_addHaar volume fun r => -2 * deriv tubeHeight (r ^ 2),
    Complex.finrank_real_complex]
  have hball : (volume : Measure ℂ).real (ball 0 1) = π := by
    simp [measureReal_def, Complex.volume_ball]
  have hrad : ∫ y in Ioi (0 : ℝ), y ^ (2 - 1) • (-2 * deriv tubeHeight (y ^ 2)) = -2 := by
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
      (Ioc_subset_Ioi_self : Ioc (0 : ℝ) 1 ⊆ Ioi 0) fun y hy => ?_]
    swap
    · have h1 : 1 ≤ y := le_of_lt (not_le.1 fun h => hy.2 ⟨hy.1, h⟩)
      rw [deriv_tubeHeight_of_one_le (one_le_pow₀ h1)]
      simp
    rw [← intervalIntegral.integral_of_le zero_le_one]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun r => -tubeHeight (r ^ 2))
      (fun r _ => ?_) (Continuous.intervalIntegrable (by fun_prop) _ _)]
    · simp [tubeHeight, tubeAngle_of_le (show (0 : ℝ) ≤ 1 / 4 by norm_num),
        tubeAngle_of_ge (show (3 / 4 : ℝ) ≤ 1 by norm_num)]
      norm_num
    · have h := (((contDiff_tubeHeight.differentiable (by simp)) (r ^ 2)).hasDerivAt.comp r
        (hasDerivAt_pow 2 r)).neg
      refine h.congr_deriv ?_
      simp
      ring
  rw [hrad, hball, nsmul_eq_mul, smul_eq_mul]
  push_cast
  ring

end SeibergWitten
