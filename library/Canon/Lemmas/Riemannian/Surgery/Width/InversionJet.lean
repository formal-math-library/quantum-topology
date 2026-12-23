/-
The derivatives of a map of the sphere in its two charts.
-/
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Basic

/-!
# The derivatives of a map of the sphere in the two charts

A map `u` of the sphere is `v (1 / z)` near infinity.  Its first derivative is that of `v` on the
vector multiplied by `-1 / z²` and its second derivative gains the term `dv (2 a b / z³)`.

* `Riemannian.Width.fderiv_comp_inv`, `Riemannian.Width.fderiv_fderiv_comp_inv`: the two
  derivatives.
-/

open Complex Filter Set
open scoped Topology ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Riemannian.Width

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {u v : ℂ → E} {z : ℂ}

/-- The first derivative in the chart at infinity. -/
theorem fderiv_comp_inv (hv : ContDiff ℝ 2 v) (huv : ∀ x ≠ 0, u x = v x⁻¹) (hz : z ≠ 0) (a : ℂ) :
    fderiv ℝ u z a = fderiv ℝ v z⁻¹ (a * -(z ^ 2)⁻¹) := by
  have hi : HasFDerivAt (fun y : ℂ => y⁻¹)
      ((ContinuousLinearMap.toSpanSingleton ℂ (-(z ^ 2)⁻¹)).restrictScalars ℝ) z :=
    (hasDerivAt_inv hz).hasFDerivAt.restrictScalars ℝ
  have hc := ((hv.differentiable two_ne_zero) z⁻¹).hasFDerivAt.comp z hi
  have he : u =ᶠ[𝓝 z] v ∘ (fun y : ℂ => y⁻¹) :=
    eventually_of_mem (isOpen_ne.mem_nhds hz) fun y hy => huv y hy
  rw [he.fderiv_eq, hc.fderiv]
  simp

/-- The second derivative in the chart at infinity. -/
theorem fderiv_fderiv_comp_inv (hv : ContDiff ℝ 2 v) (huv : ∀ x ≠ 0, u x = v x⁻¹) (hz : z ≠ 0)
    (a b : ℂ) :
    fderiv ℝ (fderiv ℝ u) z a b =
      fderiv ℝ (fderiv ℝ v) z⁻¹ (a * -(z ^ 2)⁻¹) (b * -(z ^ 2)⁻¹) +
        fderiv ℝ v z⁻¹ (a * b * (2 / z ^ 3)) := by
  have hi : HasFDerivAt (fun y : ℂ => y⁻¹)
      ((ContinuousLinearMap.toSpanSingleton ℂ (-(z ^ 2)⁻¹)).restrictScalars ℝ) z :=
    (hasDerivAt_inv hz).hasFDerivAt.restrictScalars ℝ
  have hsq : HasDerivAt (fun y : ℂ => b * -(y ^ 2)⁻¹) (b * (2 / z ^ 3)) z := by
    refine ((((hasDerivAt_id' z).pow 2).inv (pow_ne_zero 2 hz)).neg.const_mul b).congr_deriv ?_
    simp
    field_simp
  have hv1 : ContDiff ℝ 1 (fderiv ℝ v) := hv.fderiv_right le_rfl
  have hc := ((hv1.differentiable one_ne_zero z⁻¹).hasFDerivAt.comp z hi).clm_apply
    (hsq.hasFDerivAt.restrictScalars ℝ)
  have he : (fun y => fderiv ℝ u y b) =ᶠ[𝓝 z] fun y => fderiv ℝ v y⁻¹ (b * -(y ^ 2)⁻¹) :=
    eventually_of_mem (isOpen_ne.mem_nhds hz) fun y hy => fderiv_comp_inv hv huv hy b
  have hu1 : DifferentiableAt ℝ (fderiv ℝ u) z := by
    have hu2 : ContDiffAt ℝ 2 u z :=
      (hv.contDiffAt.comp z (contDiffAt_inv ℝ hz)).congr_of_eventuallyEq
        (eventually_of_mem (isOpen_ne.mem_nhds hz) fun y hy => huv y hy)
    exact (hu2.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hl : fderiv ℝ (fun y => fderiv ℝ u y b) z a = fderiv ℝ (fderiv ℝ u) z a b := by
    rw [fderiv_clm_apply hu1 (differentiableAt_const b)]
    simp
  rw [← hl, he.fderiv_eq,
    (show HasFDerivAt (fun y => fderiv ℝ v y⁻¹ (b * -(y ^ 2)⁻¹)) _ z from hc).fderiv]
  simp only [add_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.coe_restrictScalars',
    ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
  rw [add_comm, mul_assoc]

end Riemannian.Width

end
