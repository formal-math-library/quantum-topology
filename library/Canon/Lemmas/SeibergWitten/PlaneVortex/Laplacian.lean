/-
The Laplacian of the squared norm of a function with a connection on the plane.
-/
import Canon.Lemmas.LowDimensionalTopology.TwistedHodge.Plane
import Canon.Lemmas.SeibergWitten.PlaneVortex.Basic
import Mathlib.Analysis.InnerProductSpace.Laplacian

/-!
# Covariant derivatives and the Laplacian

The operators `D₁ ± i D₂` of a connection on the plane obey a product rule, and their commutator
is the curvature. They compute the Laplacian of the squared norm of a function.

## Main results

* `SeibergWitten.PlaneVortex.dbar_del`: the commutator.
* `SeibergWitten.PlaneVortex.laplacian_norm_sq`: the Laplacian of the squared norm.
* `SeibergWitten.PlaneVortex.IsVortex.laplacian_norm_sq`: the case of a vortex.
-/

open Complex InnerProductSpace Laplacian StableMappingClass.Moduli
open scoped ComplexConjugate ContDiff

noncomputable section

namespace SeibergWitten.PlaneVortex

variable {κ : ℝ} {q α η ξ f : ℂ → ℂ} {z : ℂ}

/-- The Laplacian is four times the mixed Wirtinger derivative. -/
theorem laplacian_eq_wirtinger (hf : ContDiffAt ℝ 2 f z) :
    Δ f z = 4 * wirtingerBar (wirtinger f) z := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) z :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have h (v : ℂ) : HasFDerivAt (fun w => fderiv ℝ f w v) ((fderiv ℝ (fderiv ℝ f) z).flip v) z := by
    simpa using hd.hasFDerivAt.clm_apply (hasFDerivAt_const v z)
  have hw (v : ℂ) : fderiv ℝ (wirtinger f) z v =
      (fderiv ℝ (fderiv ℝ f) z v 1 - I * fderiv ℝ (fderiv ℝ f) z v I) / 2 := by
    have h' := ((h 1).sub ((h I).const_mul I)).mul_const (2⁻¹ : ℂ)
    rw [HasFDerivAt.fderiv (f := wirtinger f) h']
    simp [div_eq_inv_mul]
  rw [laplacian_eq_iteratedFDeriv_complexPlane]
  simp only [iteratedFDeriv_two_apply]
  change fderiv ℝ (fderiv ℝ f) z 1 1 + fderiv ℝ (fderiv ℝ f) z I I = _
  rw [wirtingerBar, hw, hw, (hf.isSymmSndFDerivAt (by simp)).eq I 1]
  linear_combination fderiv ℝ (fderiv ℝ f) z I I * I_mul_I

/-- The covariant derivatives of smooth functions are smooth. -/
theorem contDiff_del (hq : ContDiff ℝ ∞ q) (hη : ContDiff ℝ ∞ η) :
    ContDiff ℝ ∞ (del q η) ∧ ContDiff ℝ ∞ (dbar q η) :=
  ⟨(contDiff_const.mul (contDiff_wirtinger hη).1).sub
      ((contDiff_const.mul (conjCLE.contDiff.comp hq)).mul hη),
    (contDiff_const.mul (contDiff_wirtinger hη).2).sub ((contDiff_const.mul hq).mul hη)⟩

/-- The product rule for the covariant derivatives. -/
theorem del_mul (hf : DifferentiableAt ℝ f z) (hη : DifferentiableAt ℝ η z) :
    del q (fun w => f w * η w) z = 2 * wirtinger f z * η z + f z * del q η z ∧
      dbar q (fun w => f w * η w) z = 2 * wirtingerBar f z * η z + f z * dbar q η z := by
  simp only [del, dbar, wirtinger_mul hf hη]
  constructor <;> ring

theorem del_add (hη : DifferentiableAt ℝ η z) (hξ : DifferentiableAt ℝ ξ z) :
    del q (fun w => η w + ξ w) z = del q η z + del q ξ z := by
  rw [del, (wirtinger_add hη hξ).1, del, del]
  ring

/-- The Wirtinger derivatives of a hermitian product. -/
theorem wirtinger_mul_conj (hη : DifferentiableAt ℝ η z) (hξ : DifferentiableAt ℝ ξ z) :
    2 * wirtinger (fun w => η w * conj (ξ w)) z =
        del q η z * conj (ξ z) + η z * conj (dbar q ξ z) ∧
      2 * wirtingerBar (fun w => η w * conj (ξ w)) z =
        dbar q η z * conj (ξ z) + η z * conj (del q ξ z) := by
  have hc : DifferentiableAt ℝ (fun w => conj (ξ w)) z := conjCLE.differentiableAt.comp z hξ
  simp only [wirtinger_mul hη hc, wirtinger_conj hξ, del, dbar, map_sub, map_mul, conj_I,
    Complex.conj_ofNat, conj_conj]
  constructor <;> ring

/-- **The commutator of the covariant derivatives is the curvature.** -/
theorem dbar_del (hq : ContDiff ℝ ∞ q) (hη : ContDiff ℝ ∞ η) :
    dbar q (del q η) z = del q (dbar q η) z - 4 * (wirtinger q z).im * η z := by
  have hη' := hη.differentiable (by simp) z
  have hq' := hq.differentiable (by simp) z
  have hc : DifferentiableAt ℝ (fun w => conj (q w)) z := conjCLE.differentiableAt.comp z hq'
  have h1 : del q η = fun w => 2 * wirtinger η w + -I * (conj (q w) * η w) := by
    funext w; rw [del]; ring
  have h2 : dbar q η = fun w => 2 * wirtingerBar η w + -I * (q w * η w) := by
    funext w; rw [dbar]; ring
  have hd := (contDiff_wirtinger hη).1.differentiable (by simp) z
  have hb := (contDiff_wirtinger hη).2.differentiable (by simp) z
  have h3 : conj (wirtinger q z) - wirtinger q z = -(2 * (wirtinger q z).im * I) := by
    apply Complex.ext <;> simp
    ring
  rw [dbar, h1, del, h2, (wirtinger_add (hd.const_mul 2) ((hc.fun_mul hη').const_mul (-I))).2,
    (wirtinger_add (hb.const_mul 2) ((hq'.fun_mul hη').const_mul (-I))).1,
    (wirtinger_const_mul _ hd).2, (wirtinger_const_mul _ hb).1,
    (wirtinger_const_mul _ (hc.fun_mul hη')).2, (wirtinger_const_mul _ (hq'.fun_mul hη')).1,
    (wirtinger_mul hc hη').2, (wirtinger_mul hq' hη').1, (wirtinger_conj hq').2,
    LowDimensionalTopology.TwistedHodge.wirtinger_wirtingerBar_comm (contDiff_infty.1 hη 2)]
  linear_combination (-2 * I * η z) * h3 + 4 * (wirtinger q z).im * η z * I_mul_I

/-- **The Laplacian of the squared norm.** -/
theorem laplacian_norm_sq (hq : ContDiff ℝ ∞ q) (hη : ContDiff ℝ ∞ η) :
    Δ (fun w => ‖η w‖ ^ 2) z = ‖del q η z‖ ^ 2 + ‖dbar q η z‖ ^ 2 +
      2 * (del q (dbar q η) z * conj (η z)).re - 4 * (wirtinger q z).im * ‖η z‖ ^ 2 := by
  obtain ⟨hd, hb⟩ := contDiff_del hq hη
  have hη' := hη.differentiable (by simp)
  have hd' := hd.differentiable (by simp)
  have hb' := hb.differentiable (by simp)
  have hN : (fun w => ((‖η w‖ ^ 2 : ℝ) : ℂ)) = fun w => η w * conj (η w) := by
    funext w; rw [mul_conj', ofReal_pow]
  have hc : ContDiff ℝ ∞ fun w => η w * conj (η w) := hη.mul (conjCLE.contDiff.comp hη)
  have h1 : ((Δ (fun w => ‖η w‖ ^ 2) z : ℝ) : ℂ) = Δ (fun w => η w * conj (η w)) z := by
    rw [← hN]
    exact ((contDiff_infty.1 (hη.norm_sq ℝ) 2).contDiffAt.laplacian_CLM_comp_left
      (l := ofRealCLM)).symm
  have h2 : wirtinger (fun w => η w * conj (η w)) =
      fun w => 2⁻¹ * (del q η w * conj (η w) + η w * conj (dbar q η w)) := by
    funext w
    rw [← (wirtinger_mul_conj (hη' w) (hη' w)).1]
    ring
  have hcη : DifferentiableAt ℝ (fun w => conj (η w)) z := conjCLE.differentiableAt.comp z (hη' z)
  have hcb : DifferentiableAt ℝ (fun w => conj (dbar q η w)) z :=
    conjCLE.differentiableAt.comp z (hb' z)
  have h3 := (wirtinger_mul_conj (q := q) (hd' z) (hη' z)).2
  have h4 := (wirtinger_mul_conj (q := q) (hη' z) (hb' z)).2
  rw [dbar_del hq hη, mul_conj'] at h3
  rw [mul_conj'] at h4
  rw [laplacian_eq_wirtinger (contDiff_infty.1 hc 2).contDiffAt, h2, (wirtinger_const_mul _
    (((hd' z).fun_mul hcη).fun_add ((hη' z).fun_mul hcb))).2,
    (wirtinger_add ((hd' z).fun_mul hcη) ((hη' z).fun_mul hcb)).2] at h1
  have h5 := add_conj (del q (dbar q η) z * conj (η z))
  rw [map_mul, conj_conj] at h5
  apply ofReal_injective
  push_cast at h5 ⊢
  linear_combination h1 + h3 + h4 + h5 - 4 * (wirtinger q z).im * mul_conj' (η z)

theorem IsVortex.del_dbar (h : IsVortex κ q α) (z : ℂ) : del q (dbar q α) z = 0 := by
  rw [show dbar q α = fun _ => 0 from funext h.dbar_eq_zero, del, wirtinger]
  simp

/-- The second covariant derivative of a vortex. -/
theorem IsVortex.dbar_del (h : IsVortex κ q α) (z : ℂ) :
    dbar q (del q α) z = -(2 * κ * (1 - ‖α z‖ ^ 2)) * α z := by
  have h1 : ((2 * (wirtinger q z).im : ℝ) : ℂ) = (κ * (1 - ‖α z‖ ^ 2) : ℝ) := by
    rw [h.curvature_eq]
  push_cast at h1
  rw [PlaneVortex.dbar_del h.contDiff_connection h.contDiff_section, h.del_dbar]
  linear_combination -2 * α z * h1

/-- **The Laplacian of the squared norm of a vortex.** -/
theorem IsVortex.laplacian_norm_sq (h : IsVortex κ q α) (z : ℂ) :
    Δ (fun w => ‖α w‖ ^ 2) z = ‖del q α z‖ ^ 2 - 2 * κ * (1 - ‖α z‖ ^ 2) * ‖α z‖ ^ 2 := by
  rw [PlaneVortex.laplacian_norm_sq h.contDiff_connection h.contDiff_section, h.dbar_eq_zero,
    h.del_dbar, norm_zero, zero_mul, zero_re]
  linear_combination (-2 * ‖α z‖ ^ 2) * h.curvature_eq z

end SeibergWitten.PlaneVortex
