/-
The Wirtinger derivatives of functions on the plane.
-/
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Conformal
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.RingTheory.Complex

/-!
# Wirtinger derivatives

For a function `f : ℂ → ℂ` with real derivative `L` at `z`, `∂f = (L 1 - i L i) / 2` and
`∂̄f = (L 1 + i L i) / 2`, so `L v = ∂f v + ∂̄f v̄`.

## Main definitions

* `StableMappingClass.Moduli.wirtinger`: the derivative `∂f`.
* `StableMappingClass.Moduli.wirtingerBar`: the derivative `∂̄f`.
-/

open Complex Set Topology
open scoped ComplexConjugate

noncomputable section

namespace StableMappingClass.Moduli

variable {f g : ℂ → ℂ} {z : ℂ} {U : Set ℂ}

/-- The Wirtinger derivative `∂f = (∂ₓf - i ∂ᵧf) / 2`. -/
def wirtinger (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  (fderiv ℝ f z 1 - I * fderiv ℝ f z I) / 2

/-- The Wirtinger derivative `∂̄f = (∂ₓf + i ∂ᵧf) / 2`. -/
def wirtingerBar (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  (fderiv ℝ f z 1 + I * fderiv ℝ f z I) / 2

/-- The partial derivative along the real axis from the Wirtinger derivatives. -/
theorem fderiv_apply_one_eq (f : ℂ → ℂ) (z : ℂ) :
    fderiv ℝ f z 1 = wirtinger f z + wirtingerBar f z := by
  rw [wirtinger, wirtingerBar]; ring

/-- The partial derivative along the imaginary axis from the Wirtinger derivatives. -/
theorem fderiv_apply_I_eq (f : ℂ → ℂ) (z : ℂ) :
    fderiv ℝ f z I = I * (wirtinger f z - wirtingerBar f z) := by
  rw [wirtinger, wirtingerBar]
  linear_combination (fderiv ℝ f z I) * I_mul_I

/-- The real derivative from the Wirtinger derivatives. -/
theorem fderiv_apply_eq (f : ℂ → ℂ) (z v : ℂ) :
    fderiv ℝ f z v = wirtinger f z * v + wirtingerBar f z * conj v := by
  have hv : v = v.re • (1 : ℂ) + v.im • I := by simp [Complex.real_smul]
  conv_lhs => rw [hv]
  rw [map_add, map_smul, map_smul, fderiv_apply_one_eq, fderiv_apply_I_eq]
  conv_rhs => rw [hv]
  simp only [map_add, Complex.real_smul, map_mul, conj_I, conj_ofReal, map_one]
  ring

/-- The Wirtinger derivatives are determined by the form of the real derivative. -/
theorem eq_wirtinger_of_fderiv_apply {a b : ℂ}
    (h : ∀ v, fderiv ℝ f z v = a * v + b * conj v) :
    wirtinger f z = a ∧ wirtingerBar f z = b := by
  constructor <;> simp only [wirtinger, wirtingerBar, h, conj_I, map_one]
  · linear_combination (-(a - b) / 2) * I_mul_I
  · linear_combination ((a - b) / 2) * I_mul_I

/-- The chain rule for the Wirtinger derivatives. -/
theorem wirtinger_comp (hf : DifferentiableAt ℝ f (g z)) (hg : DifferentiableAt ℝ g z) :
    wirtinger (f ∘ g) z =
        wirtinger f (g z) * wirtinger g z + wirtingerBar f (g z) * conj (wirtingerBar g z) ∧
      wirtingerBar (f ∘ g) z =
        wirtinger f (g z) * wirtingerBar g z + wirtingerBar f (g z) * conj (wirtinger g z) := by
  refine eq_wirtinger_of_fderiv_apply fun v => ?_
  rw [fderiv_comp z hf hg, ContinuousLinearMap.comp_apply, fderiv_apply_eq g z v,
    fderiv_apply_eq f (g z)]
  simp only [map_add, map_mul, conj_conj]
  ring

/-- A complex differentiable function has `∂ = deriv` and `∂̄ = 0`. -/
theorem wirtinger_of_differentiableAt (h : DifferentiableAt ℂ f z) :
    wirtinger f z = deriv f z ∧ wirtingerBar f z = 0 := by
  refine eq_wirtinger_of_fderiv_apply fun v => ?_
  rw [h.fderiv_restrictScalars ℝ, ContinuousLinearMap.coe_restrictScalars',
    fderiv_eq_smul_deriv, smul_eq_mul]
  ring

/-- A real differentiable function with `∂̄ = 0` is complex differentiable. -/
theorem differentiableAt_of_wirtingerBar_eq_zero (hf : DifferentiableAt ℝ f z)
    (h : wirtingerBar f z = 0) : DifferentiableAt ℂ f z := by
  rw [differentiableAt_complex_iff_differentiableAt_real]
  refine ⟨hf, ?_⟩
  rw [fderiv_apply_I_eq, fderiv_apply_one_eq, h, sub_zero, add_zero, smul_eq_mul]

/-- The product rule for the Wirtinger derivatives. -/
theorem wirtinger_mul (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    wirtinger (fun w => f w * g w) z = wirtinger f z * g z + f z * wirtinger g z ∧
      wirtingerBar (fun w => f w * g w) z =
        wirtingerBar f z * g z + f z * wirtingerBar g z := by
  refine eq_wirtinger_of_fderiv_apply fun v => ?_
  rw [fderiv_fun_mul hf hg, add_apply, smul_apply, smul_apply, fderiv_apply_eq f,
    fderiv_apply_eq g, smul_eq_mul, smul_eq_mul]
  ring

/-- The Wirtinger derivatives of a sum. -/
theorem wirtinger_add (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    wirtinger (fun w => f w + g w) z = wirtinger f z + wirtinger g z ∧
      wirtingerBar (fun w => f w + g w) z = wirtingerBar f z + wirtingerBar g z := by
  refine eq_wirtinger_of_fderiv_apply fun v => ?_
  rw [fderiv_fun_add hf hg, add_apply, fderiv_apply_eq f, fderiv_apply_eq g]
  ring

/-- The Wirtinger derivatives of a multiple. -/
theorem wirtinger_const_mul (c : ℂ) (hf : DifferentiableAt ℝ f z) :
    wirtinger (fun w => c * f w) z = c * wirtinger f z ∧
      wirtingerBar (fun w => c * f w) z = c * wirtingerBar f z := by
  refine eq_wirtinger_of_fderiv_apply fun v => ?_
  rw [fderiv_const_mul hf, smul_apply, fderiv_apply_eq f, smul_eq_mul]
  ring

/-- Conjugation exchanges the Wirtinger derivatives. -/
theorem wirtinger_conj (hf : DifferentiableAt ℝ f z) :
    wirtinger (fun w => conj (f w)) z = conj (wirtingerBar f z) ∧
      wirtingerBar (fun w => conj (f w)) z = conj (wirtinger f z) := by
  refine eq_wirtinger_of_fderiv_apply fun v => ?_
  have h : HasFDerivAt (fun w => conj (f w))
      ((conjCLE : ℂ →L[ℝ] ℂ).comp (fderiv ℝ f z)) z :=
    (conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp z hf.hasFDerivAt
  rw [h.fderiv, ContinuousLinearMap.comp_apply]
  simp only [ContinuousLinearEquiv.coe_coe, conjCLE_apply]
  rw [fderiv_apply_eq f, map_add, map_mul, map_mul, conj_conj]
  ring

/-- The determinant of the real derivative is `|∂f|² - |∂̄f|²`. -/
theorem det_fderiv (f : ℂ → ℂ) (z : ℂ) :
    (fderiv ℝ f z).det = normSq (wirtinger f z) - normSq (wirtingerBar f z) := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp only [LinearMap.toMatrix_apply, Complex.coe_basisOneI, Complex.coe_basisOneI_repr,
    Matrix.cons_val_zero, Matrix.cons_val_one, ContinuousLinearMap.coe_coe]
  rw [fderiv_apply_one_eq, fderiv_apply_I_eq]
  simp only [normSq_apply, add_re, add_im, sub_re, sub_im, mul_re, mul_im, I_re, I_im]
  ring

/-- The Wirtinger derivatives of a `C¹` function on an open set are continuous there. -/
theorem continuousOn_wirtinger (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U) :
    ContinuousOn (wirtinger f) U ∧ ContinuousOn (wirtingerBar f) U := by
  have h : ∀ v, ContinuousOn (fun w => fderiv ℝ f w v) U := fun v =>
    (hf.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply continuousOn_const
  exact ⟨((h 1).sub (continuousOn_const.mul (h I))).div_const 2,
    ((h 1).add (continuousOn_const.mul (h I))).div_const 2⟩

/-- Functions equal near a point have the same Wirtinger derivatives there. -/
theorem wirtinger_congr (h : f =ᶠ[𝓝 z] g) :
    wirtinger f z = wirtinger g z ∧ wirtingerBar f z = wirtingerBar g z := by
  rw [wirtinger, wirtingerBar, h.fderiv_eq]
  exact ⟨rfl, rfl⟩

/-- The Wirtinger derivatives vanish off the closed support. -/
theorem wirtinger_of_notMem_tsupport (h : z ∉ tsupport f) :
    wirtinger f z = 0 ∧ wirtingerBar f z = 0 := by
  rw [wirtinger, wirtingerBar, fderiv_of_notMem_tsupport ℝ h]
  simp

end StableMappingClass.Moduli
