/-
The one-forms `dᶜ f` and `Im (dg / g)`.
-/
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# `dᶜ` and the derivative of the argument

On a complex normed space the one-form `dᶜ f` of a real function `f` is minus its derivative
composed with the multiplication by `i`, and the derivative of the argument of a complex function
`g` without zero is `Im (dg / g)`, a closed form.  For holomorphic `g` one has
`dᶜ log |g|² = 2 Im (dg / g)`.

## Main definitions and results

* `HodgeRiemann.dc`, `HodgeRiemann.argDeriv`: the two one-forms.
* `HodgeRiemann.antiDeriv_argDeriv`: the derivative of the argument is closed.
* `HodgeRiemann.dc_log_norm_sq`: `dᶜ` of the logarithm of the squared norm of a holomorphic
  function.
-/

open scoped InnerProductSpace Topology ComplexConjugate
open Filter

namespace HodgeRiemann

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The exterior derivative of a one-form, evaluated on two vectors. -/
noncomputable def antiDeriv (θ : E → E →L[ℝ] ℝ) (x u u' : E) : ℝ :=
  fderiv ℝ θ x u u' - fderiv ℝ θ x u' u

/-- The one-form `dᶜ f`: minus the derivative composed with the multiplication by `i`. -/
noncomputable def dc (f : E → ℝ) (x : E) : E →L[ℝ] ℝ :=
  -(fderiv ℝ f x).comp (Complex.I • ContinuousLinearMap.id ℝ E)

/-- The derivative of the argument of a nonzero complex function. -/
noncomputable def argDeriv (g : E → ℂ) (x : E) : E →L[ℝ] ℝ :=
  Complex.imCLM.comp ((g x)⁻¹ • fderiv ℝ g x)

theorem dc_apply (f : E → ℝ) (x u : E) : dc f x u = -fderiv ℝ f x (Complex.I • u) := by
  simp [dc]

theorem argDeriv_apply (g : E → ℂ) (x u : E) :
    argDeriv g x u = ((g x)⁻¹ * fderiv ℝ g x u).im := by
  simp [argDeriv]

theorem differentiableAt_dc {f : E → ℝ} {x : E} (h : ContDiffAt ℝ 2 f x) :
    DifferentiableAt ℝ (dc f) x :=
  ((((ContinuousLinearMap.compL ℝ E E ℝ).flip
    (Complex.I • ContinuousLinearMap.id ℝ E)).contDiff.contDiffAt.comp x
      (h.fderiv_right (m := 1) le_rfl)).neg).differentiableAt one_ne_zero

theorem differentiableAt_argDeriv {g : E → ℂ} {x : E} (h : ContDiffAt ℝ 2 g x) (hx : g x ≠ 0) :
    DifferentiableAt ℝ (argDeriv g) x :=
  (((ContinuousLinearMap.compL ℝ E ℂ ℝ Complex.imCLM).contDiff.contDiffAt.comp x
    (((h.of_le one_le_two).inv hx).smul
      (h.fderiv_right (m := 1) le_rfl)))).differentiableAt one_ne_zero

/-- The derivative of the argument is closed. -/
theorem antiDeriv_argDeriv {g : E → ℂ} {x : E} (h : ContDiffAt ℝ 2 g x) (hx : g x ≠ 0)
    (u u' : E) : antiDeriv (argDeriv g) x u u' = 0 := by
  have hev : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 g y := h.eventually (by simp)
  have hslit : ∀ᶠ y in 𝓝 x, (g x)⁻¹ * g y ∈ Complex.slitPlane :=
    ((continuous_const.mul continuous_id).continuousAt.comp h.continuousAt).eventually_mem
      (Complex.isOpen_slitPlane.mem_nhds (by simp [inv_mul_cancel₀ hx]))
  refine sub_eq_zero.2 (second_derivative_symmetric_of_eventually
    (f := fun y => (Complex.log ((g x)⁻¹ * g y)).im) ?_
    (differentiableAt_argDeriv h hx).hasFDerivAt u u')
  filter_upwards [hev, hslit] with y hy hs
  have h1 : HasFDerivAt (fun z => (g x)⁻¹ * g z) ((g x)⁻¹ • fderiv ℝ g y) y :=
    (hy.differentiableAt two_ne_zero).hasFDerivAt.const_mul _
  have h2 := (Complex.hasStrictFDerivAt_log_real hs).hasFDerivAt.comp y h1
  refine (Complex.imCLM.hasFDerivAt.comp y h2).congr_fderiv ?_
  ext z
  simp only [ContinuousLinearMap.comp_apply, smul_apply, argDeriv,
    smul_eq_mul, one_apply_eq_self, mul_inv, inv_inv]
  congr 1
  field_simp

theorem fderiv_apply_I_smul {l : E → ℂ} {x : E} (hl : DifferentiableAt ℂ l x) (u : E) :
    fderiv ℝ l x (Complex.I • u) = Complex.I * fderiv ℝ l x u := by
  simp [hl.fderiv_restrictScalars ℝ]

theorem dc_log_norm_sq {l : E → ℂ} {x : E} (hl : DifferentiableAt ℂ l x) (hx : l x ≠ 0) :
    dc (fun y => Real.log (‖l y‖ ^ 2)) x = (2 : ℝ) • argDeriv l x := by
  have h := ((hl.restrictScalars ℝ).hasFDerivAt.norm_sq).log
    (pow_ne_zero 2 (norm_ne_zero_iff.2 hx))
  ext u
  rw [dc_apply, h.fderiv]
  simp only [smul_apply, ContinuousLinearMap.comp_apply, argDeriv_apply,
    fderiv_apply_I_smul hl, innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul]
  rw [Complex.inner, ← Complex.normSq_eq_norm_sq, Complex.inv_def]
  simp [Complex.mul_re, Complex.mul_im]
  ring

theorem argDeriv_mul {g g' : E → ℂ} {x : E} (h : DifferentiableAt ℝ g x)
    (h' : DifferentiableAt ℝ g' x) (hx : g x ≠ 0) (hx' : g' x ≠ 0) :
    argDeriv (fun y => g y * g' y) x = argDeriv g x + argDeriv g' x := by
  ext u
  simp only [argDeriv_apply, fderiv_fun_mul h h', add_apply,
    smul_apply, smul_eq_mul, ← Complex.add_im]
  congr 1
  field_simp
  ring

theorem argDeriv_conj {g : E → ℂ} {x : E} (h : DifferentiableAt ℝ g x) :
    argDeriv (fun y => conj (g y)) x = -argDeriv g x := by
  ext u
  have h1 : fderiv ℝ (fun y => conj (g y)) x u = conj (fderiv ℝ g x u) := by
    exact congrArg (fun T => T u) (Complex.conjCLE.hasFDerivAt.comp x h.hasFDerivAt).fderiv
  simp only [argDeriv_apply, h1, neg_apply, ← map_inv₀, ← map_mul,
    Complex.conj_im]

end HodgeRiemann
