/-
The area of the round sphere in stereographic coordinates.
-/
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.PolarCoord

/-!
# The total curvature of the round sphere, read on the plane

* `Riemannian.Conformal.roundPotential`: `log (1 + |z|²)`, whose Laplacian is the area density of
  the round sphere of radius one.
* `Riemannian.Conformal.integral_laplacian_roundPotential`: `∫ Δ log (1 + |z|²) = 4π`.
-/

open Complex Filter MeasureTheory Set
open scoped ContDiff Topology Real
open InnerProductSpace

set_option maxSynthPendingDepth 3

noncomputable section

namespace Riemannian

namespace Conformal

/-- The Laplacian as the sum of the two second derivatives. -/
theorem laplacian_eq (f : ℂ → ℝ) (z : ℂ) :
    Laplacian.laplacian f z =
      fderiv ℝ (fderiv ℝ f) z 1 1 + fderiv ℝ (fderiv ℝ f) z I I := by
  simp [laplacian_eq_iteratedFDeriv_complexPlane, iteratedFDeriv_two_apply]

/-- The potential of the round metric in stereographic coordinates. -/
def roundPotential (z : ℂ) : ℝ := Real.log (1 + Complex.normSq z)

/-- The potential is smooth. -/
theorem contDiff_roundPotential : ContDiff ℝ ∞ roundPotential := by
  have h : ContDiff ℝ ∞ fun z : ℂ => z.re * z.re + z.im * z.im :=
    (Complex.reCLM.contDiff.mul Complex.reCLM.contDiff).add
      (Complex.imCLM.contDiff.mul Complex.imCLM.contDiff)
  refine (contDiff_const.add h).log fun z => ?_
  have := Complex.normSq_nonneg z
  rw [Complex.normSq_apply] at this
  linarith

/-- The Laplacian of the potential. -/
theorem laplacian_roundPotential (z : ℂ) :
    Laplacian.laplacian roundPotential z = 4 / (1 + Complex.normSq z) ^ 2 := by
  have hpos : ∀ w : ℂ, (1 : ℝ) + (w.re * w.re + w.im * w.im) ≠ 0 := fun w => by
    nlinarith [mul_self_nonneg w.re, mul_self_nonneg w.im]
  have h1 : ∀ w u : ℂ, fderiv ℝ roundPotential w u =
      2 * (w.re * u.re + w.im * u.im) / (1 + (w.re * w.re + w.im * w.im)) := by
    intro w u
    have hd := (((Complex.reCLM.hasFDerivAt (x := w)).mul Complex.reCLM.hasFDerivAt).add
      ((Complex.imCLM.hasFDerivAt (x := w)).mul Complex.imCLM.hasFDerivAt)).const_add (1 : ℝ)
      |>.log (hpos w)
    rw [show roundPotential = fun z : ℂ => Real.log (1 + (z.re * z.re + z.im * z.im)) from
      funext fun z => by rw [roundPotential, Complex.normSq_apply]]
    rw [(show HasFDerivAt (fun z : ℂ => Real.log (1 + (z.re * z.re + z.im * z.im))) _ w
      from hd).fderiv]
    simp
    field_simp
    ring
  have h2 : ∀ u : ℂ, fderiv ℝ (fderiv ℝ roundPotential) z u u =
      (2 * (u.re * u.re + u.im * u.im) * (1 + (z.re * z.re + z.im * z.im)) -
        4 * (z.re * u.re + z.im * u.im) ^ 2) / (1 + (z.re * z.re + z.im * z.im)) ^ 2 := by
    intro u
    have hτ1 : DifferentiableAt ℝ (fderiv ℝ roundPotential) z :=
      (contDiff_roundPotential.fderiv_right (m := ∞) (by simp)).differentiable (by simp) z
    have hl : fderiv ℝ (fun y => fderiv ℝ roundPotential y u) z u =
        fderiv ℝ (fderiv ℝ roundPotential) z u u := by
      rw [fderiv_clm_apply hτ1 (differentiableAt_const u)]
      simp
    have hnum := (((Complex.reCLM.hasFDerivAt (x := z)).mul_const u.re).add
      ((Complex.imCLM.hasFDerivAt (x := z)).mul_const u.im)).const_mul (2 : ℝ)
    have hden := (((Complex.reCLM.hasFDerivAt (x := z)).mul Complex.reCLM.hasFDerivAt).add
      ((Complex.imCLM.hasFDerivAt (x := z)).mul Complex.imCLM.hasFDerivAt)).const_add (1 : ℝ)
    have hinv := (hasDerivAt_inv (hpos z)).comp_hasFDerivAt z hden
    have hd := hnum.mul hinv
    rw [← hl, show (fun y => fderiv ℝ roundPotential y u) = fun y : ℂ =>
      2 * (y.re * u.re + y.im * u.im) * (1 + (y.re * y.re + y.im * y.im))⁻¹ from
      funext fun y => by rw [h1, div_eq_mul_inv]]
    rw [(show HasFDerivAt (fun y : ℂ =>
      2 * (y.re * u.re + y.im * u.im) * (1 + (y.re * y.re + y.im * y.im))⁻¹) _ z from hd).fderiv]
    simp
    field_simp
    ring
  rw [laplacian_eq, h2, h2, Complex.normSq_apply]
  have := hpos z
  simp only [Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im]
  field_simp
  ring

/-- The area of the round sphere of radius one: `∫ Δ log (1 + |z|²) = 4π`. -/
theorem integral_laplacian_roundPotential :
    Integrable (Laplacian.laplacian roundPotential) ∧
      ∫ z, Laplacian.laplacian roundPotential z = 4 * π := by
  have hpt : ∀ p : ℝ × ℝ, p ∈ _root_.polarCoord.target →
      p.1 • Laplacian.laplacian roundPotential (Complex.polarCoord.symm p) =
        4 * p.1 / (1 + p.1 ^ 2) ^ 2 * 1 := by
    intro p hp
    rw [laplacian_roundPotential, Complex.normSq_eq_norm_sq, Complex.norm_polarCoord_symm,
      sq_abs, smul_eq_mul]
    ring
  have hd : ∀ r : ℝ, r ∈ Ici (0 : ℝ) →
      HasDerivAt (fun s => -2 / (1 + s ^ 2)) (4 * r / (1 + r ^ 2) ^ 2) r := fun r _ => by
    have hne : (1 : ℝ) + r ^ 2 ≠ 0 := by positivity
    refine ((((hasDerivAt_id' r).pow 2).const_add 1).inv hne |>.const_mul (-2)).congr_deriv ?_
      |>.congr_of_eventuallyEq (Eventually.of_forall fun s => div_eq_mul_inv _ _)
    simp only [Pi.pow_apply]
    field_simp
    ring
  have hlim : Tendsto (fun s : ℝ => -2 / (1 + s ^ 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left _ 1 (tendsto_pow_atTop two_ne_zero))
  have hi : IntegrableOn (fun r : ℝ => 4 * r / (1 + r ^ 2) ^ 2) (Ioi 0) :=
    integrableOn_Ioi_deriv_of_nonneg' hd (fun r hr => by
      have : (0 : ℝ) < r := hr
      positivity) hlim
  have hI : ∫ r in Ioi (0 : ℝ), 4 * r / (1 + r ^ 2) ^ 2 = 2 := by
    rw [integral_Ioi_of_hasDerivAt_of_tendsto' hd hi hlim]
    norm_num
  have hint : ∫ z, Laplacian.laplacian roundPotential z = 4 * π := by
    rw [← Complex.integral_comp_polarCoord_symm,
      setIntegral_congr_fun _root_.polarCoord.open_target.measurableSet hpt,
      _root_.polarCoord_target, Measure.volume_eq_prod,
      setIntegral_prod_mul (fun r : ℝ => 4 * r / (1 + r ^ 2) ^ 2) (fun _ : ℝ => (1 : ℝ))
        (Ioi 0) (Ioo (-π) π), hI]
    simp [Real.pi_pos.le]
    ring
  refine ⟨?_, hint⟩
  by_contra h
  rw [integral_undef h] at hint
  linarith [Real.pi_pos]

end Conformal

end Riemannian

end
