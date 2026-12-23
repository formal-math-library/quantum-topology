import Canon.Other.Proofs.Lemmas.Analysis.PlaneWedge
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Stokes' theorem in the plane for a form which is a multiple of the angle far out

The curl of a one-form on the plane which equals `c dθ` outside a disc has integral `2π c`.

## Main results

* `Canon.integral_profileDensity`;
* `Canon.planeCurl`, `Canon.integral_planeCurl`.
-/

noncomputable section

open MeasureTheory Filter Set Complex
open scoped ContDiff Topology

namespace Canon

/-- The two-form `d(h(|z|²) dθ)` has integral `2π`. -/
theorem integral_profileDensity {h : ℝ → ℝ} (hh : IsProfile h) :
    ∫ z, profileDensity h z = 2 * Real.pi := by
  rw [← Complex.integral_comp_polarCoord_symm, polarCoord_target]
  have e : ∀ p : ℝ × ℝ, p.1 • profileDensity h (Complex.polarCoord.symm p) =
      deriv h (p.1 ^ 2) * (2 * p.1) * 1 := fun p => by
    rw [profileDensity, normSq_eq_norm_sq, Complex.norm_polarCoord_symm, sq_abs, smul_eq_mul]
    ring
  simp only [e]
  rw [Measure.volume_eq_prod,
    setIntegral_prod_mul (fun r : ℝ => deriv h (r ^ 2) * (2 * r)) (fun _ : ℝ => (1 : ℝ))]
  have hd : ∀ r : ℝ, HasDerivAt (fun r => h (r ^ 2)) (deriv h (r ^ 2) * (2 * r)) r := fun r =>
    ((hh.contDiff.differentiable (by simp) _).hasDerivAt.comp r
      (hasDerivAt_pow 2 r)).congr_deriv (by simp)
  have hone : ∀ r : ℝ, 1 < r → h (r ^ 2) = 1 := fun r hr =>
    hh.one.self_of_nhds _ (one_le_pow₀ hr.le)
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' (f := fun r => h (r ^ 2)) (fun r _ => hd r) ?_
      (tendsto_const_nhds.congr' ((eventually_gt_atTop (1 : ℝ)).mono fun r hr => (hone r hr).symm))]
  · simp [hh.eventually_zero.self_of_nhds,
      max_eq_left (show (0 : ℝ) ≤ Real.pi + Real.pi by positivity)]
    ring
  have hcont : Continuous fun r : ℝ => deriv h (r ^ 2) * (2 * r) :=
    ((hh.contDiff.continuous_deriv (by simp)).comp (continuous_pow 2)).mul
      (continuous_const.mul continuous_id)
  refine ((hcont.continuousOn (s := Icc 0 2)).integrableOn_Icc).of_forall_sdiff_eq_zero
    measurableSet_Ioi fun r hr => ?_
  obtain ⟨hr0, hr1⟩ := hr
  have hr1' : 2 < r := not_le.1 fun h' => hr1 ⟨(mem_Ioi.1 hr0).le, h'⟩
  have he : (fun r => h (r ^ 2)) =ᶠ[𝓝 r] fun _ => (1 : ℝ) :=
    (eventually_gt_nhds (show 1 < r by linarith)).mono hone
  rw [← (hd r).deriv, he.deriv_eq, deriv_const]

/-- The curl of a one-form on the plane, given by its values on vectors. -/
def planeCurl (f : ℂ → ℂ → ℝ) (z : ℂ) : ℝ :=
  fderiv ℝ (fun y => f y I) z 1 - fderiv ℝ (fun y => f y 1) z I

theorem planeCurl_congr {f g : ℂ → ℂ → ℝ} {z : ℂ} (h : f =ᶠ[𝓝 z] g) :
    planeCurl f z = planeCurl g z := by
  have e : ∀ v, (fun y => f y v) =ᶠ[𝓝 z] fun y => g y v := fun v =>
    h.mono fun y hy => congrFun hy v
  simp [planeCurl, (e 1).fderiv_eq, (e I).fderiv_eq]

variable {f : ℂ → ℂ → ℝ} {R c : ℝ}

/-- The curl of a form which is `c dθ` outside a disc has integral `2π c`. -/
theorem integral_planeCurl (hf : ∀ v, ContDiff ℝ 1 fun z => f z v)
    (hfar : ∀ z w, R ≤ ‖z‖ → f z w = c * (w / z).im) :
    ∫ z, planeCurl f z = 2 * Real.pi * c := by
  obtain ⟨h, hh, hh1, -⟩ := exists_integral_profileDensity_pos one_pos le_rfl
  have key : ∀ z, max R 1 ≤ ‖z‖ →
      f z 1 = c * profileFormRe h z ∧ f z I = c * profileFormIm h z := fun z hz => by
    have h1 : h (normSq z) = 1 := hh1 _ (by
      rw [normSq_eq_norm_sq]; nlinarith [le_max_right R 1])
    rw [hfar z 1 (le_trans (le_max_left _ _) hz), hfar z I (le_trans (le_max_left _ _) hz),
      profileFormRe, profileFormIm, profileQuotient, h1]
    constructor <;> simp only [div_im, one_im, one_re, I_im, I_re] <;> ring
  have hR : ContDiff ℝ 1 fun z => f z 1 - c * profileFormRe h z :=
    (hf 1).sub (contDiff_const.mul (hh.contDiff_profileFormRe.of_le (by simp)))
  have hI : ContDiff ℝ 1 fun z => f z I - c * profileFormIm h z :=
    (hf I).sub (contDiff_const.mul (hh.contDiff_profileFormIm.of_le (by simp)))
  have hRc : HasCompactSupport fun z => f z 1 - c * profileFormRe h z :=
    HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) (max R 1)) fun z hz => by
      rw [Metric.mem_closedBall, dist_zero_right, not_le] at hz
      simp [(key z hz.le).1]
  have hIc : HasCompactSupport fun z => f z I - c * profileFormIm h z :=
    HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) (max R 1)) fun z hz => by
      rw [Metric.mem_closedBall, dist_zero_right, not_le] at hz
      simp [(key z hz.le).2]
  have h0 := integral_curl_eq_zero hR hI hRc hIc
  have e : ∀ z, planeCurl f z = (fderiv ℝ (fun z => f z I - c * profileFormIm h z) z 1 -
      fderiv ℝ (fun z => f z 1 - c * profileFormRe h z) z I) + c * profileDensity h z := fun z => by
    have dR := (hh.contDiff_profileFormRe.differentiable (by simp) z)
    have dI := (hh.contDiff_profileFormIm.differentiable (by simp) z)
    rw [planeCurl, ← hh.curl_profileForm z,
      fderiv_fun_sub ((hf I).differentiable one_ne_zero z) (dI.const_mul c),
      fderiv_fun_sub ((hf 1).differentiable one_ne_zero z) (dR.const_mul c),
      fderiv_const_mul dR, fderiv_const_mul dI]
    simp only [sub_apply, smul_apply, smul_eq_mul]
    ring
  simp only [e]
  rw [integral_add ?_ ?_, h0, integral_const_mul, integral_profileDensity hh]
  · ring
  · exact (((hI.continuous_fderiv one_ne_zero).clm_apply continuous_const).sub
      ((hR.continuous_fderiv one_ne_zero).clm_apply
        continuous_const)).integrable_of_hasCompactSupport
        ((hIc.fderiv_apply ℝ 1).sub (hRc.fderiv_apply ℝ I))
  · exact ((continuous_profileDensity hh).integrable_of_hasCompactSupport
      (hasCompactSupport_profileDensity hh)).const_mul c

end Canon

end
