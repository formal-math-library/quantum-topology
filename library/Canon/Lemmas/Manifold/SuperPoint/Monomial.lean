import Canon.Lemmas.Manifold.DifferentialForm.Leibniz
import Canon.Lemmas.Manifold.DifferentialForm.Constant
import Canon.Lemmas.Manifold.DifferentialForm.Pullback
import Mathlib.Geometry.Manifold.Algebra.SmoothFunctions
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# The forms `f dg₁ ∧ ⋯ ∧ dgₖ`

The form `dg₁ ∧ ⋯ ∧ dgₖ` of smooth functions is defined by recursion as the exterior derivative
of `g₁ dg₂ ∧ ⋯ ∧ dgₖ`; it is smooth and closed, and its value on tangent vectors is the
determinant of the derivatives of the functions along the vectors.

## Main results

* `Manifold.diffWedge_apply`: the value of `dg₁ ∧ ⋯ ∧ dgₖ` is a determinant.
* `Manifold.extDeriv_smul_diffWedge`: `d (f dg₁ ∧ ⋯ ∧ dgₖ) = df ∧ dg₁ ∧ ⋯ ∧ dgₖ`.
-/

open Set
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {k : ℕ}

variable (I) in
/-- The form `dg₁ ∧ ⋯ ∧ dgₖ`. -/
def diffWedge : {k : ℕ} → (Fin k → C^∞⟮I, M; ℝ⟯) → (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ
  | 0, _ => fun x => ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace I x) (Fin 0) 1
  | _ + 1, g => extDeriv I fun x => g 0 x • diffWedge (Fin.tail g) x

omit [IsManifold I ∞ M] in
/-- The product of a function and a real form, as the function composed with multiplication and
applied to the form. -/
theorem smul_form_eq_bilinear_comp (f : M → ℝ)
    (η : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ) :
    (fun x => f x • η x) =
      fun x => (ContinuousLinearMap.lsmul ℝ ℝ (f x)).compContinuousAlternatingMap (η x) := by
  funext x
  ext v
  rfl

/-- The product of a smooth function and a smooth real form is smooth. -/
theorem IsSmoothForm.real_fun_smul (f : C^∞⟮I, M; ℝ⟯)
    {η : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ} (hη : IsSmoothForm I η) :
    IsSmoothForm I fun x => f x • η x := by
  rw [smul_form_eq_bilinear_comp]
  exact IsSmoothForm.bilinear_comp (ContinuousLinearMap.lsmul ℝ ℝ) f.contMDiff hη

/-- The forms `dg₁ ∧ ⋯ ∧ dgₖ` are smooth. -/
theorem isSmoothForm_diffWedge :
    ∀ {k : ℕ} (g : Fin k → C^∞⟮I, M; ℝ⟯), IsSmoothForm I (diffWedge I g)
  | 0, _ => isSmoothForm_constOfIsEmpty_iff (fun _ : M => (1 : ℝ)) |>.2 contMDiff_const
  | _ + 1, g => ((isSmoothForm_diffWedge (Fin.tail g)).real_fun_smul (g 0)).extDeriv

/-- The forms `dg₁ ∧ ⋯ ∧ dgₖ` are closed. -/
theorem extDeriv_diffWedge : ∀ {k : ℕ} (g : Fin k → C^∞⟮I, M; ℝ⟯),
    extDeriv I (diffWedge I g) = 0
  | 0, _ => extDeriv_constOfIsEmpty_const (1 : ℝ)
  | _ + 1, g => extDeriv_extDeriv ((isSmoothForm_diffWedge (Fin.tail g)).real_fun_smul (g 0))

/-- The exterior derivative of a function times a closed form is the differential of the
function wedged with the form. -/
theorem extDeriv_fun_smul_of_closed (f : C^∞⟮I, M; ℝ⟯)
    {η : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ} (hη : IsSmoothForm I η)
    (hd : extDeriv I η = 0) (x : M) (v : Fin (k + 1) → TangentSpace I x) :
    extDeriv I (fun y => f y • η y) x v =
      ∑ i : Fin (k + 1), (-1) ^ (i : ℕ) * mvfderiv I f x (v i) * η x (i.removeNth v) := by
  rw [smul_form_eq_bilinear_comp, extDeriv_bilinear_comp_apply (ContinuousLinearMap.lsmul ℝ ℝ)
    (f.contMDiff.mdifferentiableAt (by simp)) (hη.differentiableWithinAt x) v, hd]
  refine (add_eq_left.2 ?_).trans (Finset.sum_congr rfl fun i _ => ?_)
  · exact smul_zero (f x)
  · rw [zsmul_eq_mul, mul_assoc]
    push_cast
    rfl

/-- The value of `dg₁ ∧ ⋯ ∧ dgₖ` on tangent vectors is the determinant of the derivatives of the
functions along the vectors. -/
theorem diffWedge_apply : ∀ {k : ℕ} (g : Fin k → C^∞⟮I, M; ℝ⟯) (x : M)
    (v : Fin k → TangentSpace I x),
    diffWedge I g x v = (Matrix.of fun a b => mvfderiv I (g a) x (v b)).det
  | 0, _, _, _ => (Matrix.det_fin_zero).symm
  | k + 1, g, x, v => by
    rw [diffWedge, extDeriv_fun_smul_of_closed (g 0) (isSmoothForm_diffWedge _)
      (extDeriv_diffWedge _), Matrix.det_succ_row_zero]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [diffWedge_apply (Fin.tail g)]
    rfl

/-- `d (f dg₁ ∧ ⋯ ∧ dgₖ) = df ∧ dg₁ ∧ ⋯ ∧ dgₖ`. -/
theorem extDeriv_smul_diffWedge (f : C^∞⟮I, M; ℝ⟯) (g : Fin k → C^∞⟮I, M; ℝ⟯) :
    extDeriv I (fun x => f x • diffWedge I g x) = diffWedge I (Fin.cons f g) := by
  rw [diffWedge, Fin.cons_zero, Fin.tail_cons]

end Manifold

end
