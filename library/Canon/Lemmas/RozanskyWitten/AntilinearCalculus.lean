/-
Conjugate linear and complex linear parts of real derivatives.
-/
import Canon.Manifold.Dolbeault
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# The operators `∂` and `∂̄` on functions of a complex vector variable

## Main definitions

* `Manifold.conjLinearPart L`, `Manifold.linearPart L`: the parts of a real linear map between
  complex spaces that are conjugate linear and complex linear.
* `Manifold.dbarAt f z`, `Manifold.dholAt f z`: these parts of the derivative of `f` at `z`.

The chain rules with holomorphic maps on either side and the commutation of the two operators are
proved here.
-/

open Complex (I)
open scoped ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold

variable {E E' V W : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup E'] [NormedSpace ℂ E'] [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W]

section Pointwise

/-- The conjugate linear part of a real linear map between complex spaces. -/
def conjLinearPart (L : E →L[ℝ] V) : E →L[ℝ] V :=
  (2 : ℂ)⁻¹ • (L + I • L.comp ((I • ContinuousLinearMap.id ℂ E).restrictScalars ℝ))

theorem conjLinearPart_apply (L : E →L[ℝ] V) (u : E) :
    conjLinearPart L u = (2 : ℂ)⁻¹ • (L u + I • L (I • u)) := rfl

theorem conjLinearPart_I_smul (L : E →L[ℝ] V) (u : E) :
    conjLinearPart L (I • u) = -(I • conjLinearPart L u) := by
  simp only [conjLinearPart_apply, smul_smul, Complex.I_mul_I, neg_smul, one_smul, map_neg,
    smul_neg]
  match_scalars <;> (ring_nf; try norm_num [Complex.I_sq])

theorem conjLinearPart_add (L L' : E →L[ℝ] V) :
    conjLinearPart (L + L') = conjLinearPart L + conjLinearPart L' := by
  ext u
  simp only [conjLinearPart_apply, add_apply]
  module

theorem conjLinearPart_restrictScalars (B : E →L[ℂ] V) :
    conjLinearPart (B.restrictScalars ℝ) = 0 := by
  ext u
  simp [conjLinearPart_apply, smul_smul]

theorem conjLinearPart_comp_left (B : V →L[ℂ] W) (L : E →L[ℝ] V) :
    conjLinearPart ((B.restrictScalars ℝ).comp L) =
      (B.restrictScalars ℝ).comp (conjLinearPart L) := by
  ext u
  simp [conjLinearPart_apply]

theorem conjLinearPart_comp_right (L : E →L[ℝ] V) (J : E' →L[ℂ] E) :
    conjLinearPart (L.comp (J.restrictScalars ℝ)) =
      (conjLinearPart L).comp (J.restrictScalars ℝ) := by
  ext u
  simp [conjLinearPart_apply]

/-- The complex linear part of a real linear map between complex spaces. -/
def linearPart (L : E →L[ℝ] V) : E →L[ℂ] V where
  toFun u := (2 : ℂ)⁻¹ • (L u - I • L (I • u))
  map_add' u v := by simp only [smul_add, map_add]; module
  map_smul' c u := by
    have h : ∀ w : E, L (c • w) = (c.re : ℂ) • L w + (c.im : ℂ) • L (I • w) := fun w => by
      conv_lhs => rw [← Complex.re_add_im c, add_smul, mul_smul, map_add]
      simp only [Complex.coe_smul, map_smul]
    simp only [RingHom.id_apply, smul_comm I c u, h, smul_smul I I, Complex.I_mul_I, neg_smul,
      one_smul, map_neg]
    conv_rhs => rw [← Complex.re_add_im c]
    match_scalars <;> (ring_nf; try simp [Complex.I_sq]; try ring)
  cont := by fun_prop

theorem linearPart_apply (L : E →L[ℝ] V) (u : E) :
    linearPart L u = (2 : ℂ)⁻¹ • (L u - I • L (I • u)) := rfl

theorem linearPart_restrictScalars (B : E →L[ℂ] V) : linearPart (B.restrictScalars ℝ) = B := by
  ext u
  simp only [linearPart_apply, ContinuousLinearMap.coe_restrictScalars', map_smul, smul_smul,
    Complex.I_mul_I, neg_smul, one_smul, sub_neg_eq_add, ← two_smul ℂ, inv_mul_cancel₀,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true]

theorem linearPart_comp_left (B : V →L[ℂ] W) (L : E →L[ℝ] V) :
    linearPart ((B.restrictScalars ℝ).comp L) = B.comp (linearPart L) := by
  ext u
  simp [linearPart_apply]

theorem linearPart_comp_right (L : E →L[ℝ] V) (J : E' →L[ℂ] E) :
    linearPart (L.comp (J.restrictScalars ℝ)) = (linearPart L).comp J := by
  ext u
  simp [linearPart_apply]

end Pointwise

/-- `∂̄f` at `z`: the conjugate linear part of the real derivative. -/
def dbarAt (f : E → V) (z : E) : E →L[ℝ] V := conjLinearPart (fderiv ℝ f z)

/-- `∂f` at `z`: the complex linear part of the real derivative. -/
def dholAt (f : E → V) (z : E) : E →L[ℂ] V := linearPart (fderiv ℝ f z)

variable {f g : E → V} {z : E}

theorem dbarAt_apply (f : E → V) (z u : E) :
    dbarAt f z u = (2 : ℂ)⁻¹ • (fderiv ℝ f z u + I • fderiv ℝ f z (I • u)) := rfl

theorem dholAt_apply (f : E → V) (z u : E) :
    dholAt f z u = (2 : ℂ)⁻¹ • (fderiv ℝ f z u - I • fderiv ℝ f z (I • u)) := rfl

theorem _root_.Filter.EventuallyEq.dbarAt_eq (h : f =ᶠ[𝓝 z] g) : dbarAt f z = dbarAt g z := by
  rw [dbarAt, h.fderiv_eq, dbarAt]

theorem _root_.Filter.EventuallyEq.dholAt_eq (h : f =ᶠ[𝓝 z] g) : dholAt f z = dholAt g z := by
  rw [dholAt, h.fderiv_eq, dholAt]

theorem dbarAt_const (c : V) : dbarAt (fun _ : E => c) z = 0 := by
  ext u; simp [dbarAt_apply]

theorem dbarAt_add (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    dbarAt (f + g) z = dbarAt f z + dbarAt g z := by
  rw [dbarAt, fderiv_add hf hg, conjLinearPart_add, dbarAt, dbarAt]

/-- A holomorphic function is killed by `∂̄`. -/
theorem dbarAt_eq_zero (h : DifferentiableAt ℂ f z) : dbarAt f z = 0 := by
  rw [dbarAt, h.fderiv_restrictScalars ℝ, conjLinearPart_restrictScalars]

theorem dholAt_eq_fderiv (h : DifferentiableAt ℂ f z) : dholAt f z = fderiv ℂ f z := by
  rw [dholAt, h.fderiv_restrictScalars ℝ, linearPart_restrictScalars]

/-- The chain rule for `∂̄` with a holomorphic map after `f`. -/
theorem dbarAt_comp_left {Ψ : V → W} (hΨ : DifferentiableAt ℂ Ψ (f z))
    (hf : DifferentiableAt ℝ f z) (u : E) :
    dbarAt (fun y => Ψ (f y)) z u = fderiv ℂ Ψ (f z) (dbarAt f z u) := by
  rw [dbarAt, fderiv_fun_comp z (hΨ.restrictScalars ℝ) hf, hΨ.fderiv_restrictScalars ℝ,
    conjLinearPart_comp_left]
  rfl

/-- The chain rule for `∂` with a holomorphic map after `f`. -/
theorem dholAt_comp_left {Ψ : V → W} (hΨ : DifferentiableAt ℂ Ψ (f z))
    (hf : DifferentiableAt ℝ f z) (u : E) :
    dholAt (fun y => Ψ (f y)) z u = fderiv ℂ Ψ (f z) (dholAt f z u) := by
  rw [dholAt, fderiv_fun_comp z (hΨ.restrictScalars ℝ) hf, hΨ.fderiv_restrictScalars ℝ,
    linearPart_comp_left]
  rfl

/-- The chain rule for `∂̄` with a holomorphic map before `f`. -/
theorem dbarAt_comp_right {h : E' → E} {w : E'} (hh : DifferentiableAt ℂ h w)
    (hf : DifferentiableAt ℝ f (h w)) (u : E') :
    dbarAt (fun y => f (h y)) w u = dbarAt f (h w) (fderiv ℂ h w u) := by
  rw [dbarAt, fderiv_fun_comp w hf (hh.restrictScalars ℝ), hh.fderiv_restrictScalars ℝ,
    conjLinearPart_comp_right]
  rfl

/-- `∂̄` of a pair. -/
theorem dbarAt_prodMk {f : E → V} {g : E → W} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) (u : E) :
    dbarAt (fun y => (f y, g y)) z u = (dbarAt f z u, dbarAt g z u) := by
  rw [dbarAt_apply, hf.fderiv_prodMk hg]
  rfl

/-- `∂` of a pair. -/
theorem dholAt_prodMk {f : E → V} {g : E → W} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) (u : E) :
    dholAt (fun y => (f y, g y)) z u = (dholAt f z u, dholAt g z u) := by
  rw [dholAt_apply, hf.fderiv_prodMk hg]
  rfl

theorem differentiableAt_dbarAt_apply (hf : ContDiffAt ℝ 2 f z) (u : E) :
    DifferentiableAt ℝ (fun y => dbarAt f y u) z := by
  have h := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  exact ((h.clm_apply (differentiableAt_const u)).add
    ((h.clm_apply (differentiableAt_const (I • u))).const_smul I)).const_smul (2 : ℂ)⁻¹

theorem differentiableAt_dholAt_apply (hf : ContDiffAt ℝ 2 f z) (u : E) :
    DifferentiableAt ℝ (fun y => dholAt f y u) z := by
  have h := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  exact ((h.clm_apply (differentiableAt_const u)).sub
    ((h.clm_apply (differentiableAt_const (I • u))).const_smul I)).const_smul (2 : ℂ)⁻¹

theorem fderiv_dbarAt_apply (hf : ContDiffAt ℝ 2 f z) (u w : E) :
    fderiv ℝ (fun y => dbarAt f y u) z w =
      (2 : ℂ)⁻¹ • (fderiv ℝ (fderiv ℝ f) z w u + I • fderiv ℝ (fderiv ℝ f) z w (I • u)) := by
  have h := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hd := (((h.hasFDerivAt.clm_apply (hasFDerivAt_const u z)).add
    ((h.hasFDerivAt.clm_apply (hasFDerivAt_const (I • u) z)).const_smul I)).const_smul (2 : ℂ)⁻¹)
  replace hd : HasFDerivAt (fun y => dbarAt f y u) _ z := hd
  rw [hd.fderiv]
  simp

theorem fderiv_dholAt_apply (hf : ContDiffAt ℝ 2 f z) (u w : E) :
    fderiv ℝ (fun y => dholAt f y u) z w =
      (2 : ℂ)⁻¹ • (fderiv ℝ (fderiv ℝ f) z w u - I • fderiv ℝ (fderiv ℝ f) z w (I • u)) := by
  have h := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hd := (((h.hasFDerivAt.clm_apply (hasFDerivAt_const u z)).sub
    ((h.hasFDerivAt.clm_apply (hasFDerivAt_const (I • u) z)).const_smul I)).const_smul (2 : ℂ)⁻¹)
  replace hd : HasFDerivAt (fun y => dholAt f y u) _ z := hd
  rw [hd.fderiv]
  simp

/-- `∂̄∂̄ = 0`: the second conjugate linear derivative is symmetric. -/
theorem dbarAt_dbarAt_symm (hf : ContDiffAt ℝ 2 f z) (u w : E) :
    dbarAt (fun y => dbarAt f y u) z w = dbarAt (fun y => dbarAt f y w) z u := by
  have hs := fun a b => (hf.isSymmSndFDerivAt (by simp)).eq a b
  simp only [dbarAt_apply _ z, fderiv_dbarAt_apply hf]
  rw [hs w u, hs w (I • u), hs (I • w) u, hs (I • w) (I • u)]
  module

/-- The operators `∂` and `∂̄` commute. -/
theorem dbarAt_dholAt (hf : ContDiffAt ℝ 2 f z) (a u : E) :
    dbarAt (fun y => dholAt f y a) z u = dholAt (fun y => dbarAt f y u) z a := by
  have hs := fun a b => (hf.isSymmSndFDerivAt (by simp)).eq a b
  simp only [dbarAt_apply _ z, dholAt_apply _ z, fderiv_dbarAt_apply hf, fderiv_dholAt_apply hf]
  rw [hs u a, hs u (I • a), hs (I • u) a, hs (I • u) (I • a)]
  module

end Manifold

end
