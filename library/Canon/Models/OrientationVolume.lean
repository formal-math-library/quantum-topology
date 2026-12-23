import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Ray

namespace Manifold.OrientationVolume

open scoped Manifold ContDiff

/-- The weight `1 + x₁² + ⋯ + x_d²`, a smooth positive function on `ℝ^d`. -/
def weight (d : ℕ) (x : Fin d → ℝ) : ℝ := 1 + ∑ i, x i * x i

/-- The weight `1 + x₁² + ⋯ + x_d²` is positive. -/
theorem weight_pos (d : ℕ) (x : Fin d → ℝ) : 0 < weight d x :=
  add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (x i))

/-- The weight `1 + x₁² + ⋯ + x_d²` is a smooth function of the point. -/
theorem contDiff_weight (d : ℕ) : ContDiff ℝ ∞ (weight d) :=
  contDiff_const.add (ContDiff.sum fun i _ ↦
    (contDiff_apply ℝ ℝ i).mul (contDiff_apply ℝ ℝ i))

/-- The top form `(1 + x₁² + ⋯ + x_d²) · det` on `ℝ^d` at the point `x`. -/
noncomputable def form (d : ℕ) (x : Fin d → ℝ) : (Fin d → ℝ) [⋀^Fin d]→ₗ[ℝ] ℝ :=
  weight d x • Matrix.detRowAlternating

/-- The form at `x` is the weight at `x` times the determinant of its arguments. -/
theorem form_apply (d : ℕ) (x : Fin d → ℝ) (v : Fin d → Fin d → ℝ) :
    form d x v = weight d x * Matrix.det (Matrix.of v) := rfl

/-- On the standard basis `e₁, …, e_d` the form at `x` takes the value `1 + x₁² + ⋯ + x_d²`. -/
theorem form_apply_basisFun (d : ℕ) (x : Fin d → ℝ) :
    form d x ⇑(Pi.basisFun ℝ (Fin d)) = weight d x := by
  rw [form, AlternatingMap.smul_apply, ← Pi.basisFun_det, (Pi.basisFun ℝ (Fin d)).det_self,
    smul_eq_mul, mul_one]

/-- The form vanishes at no point. -/
theorem form_ne_zero (d : ℕ) (x : Fin d → ℝ) : form d x ≠ 0 := fun h ↦ by
  have := form_apply_basisFun d x
  rw [h, AlternatingMap.zero_apply] at this
  exact (weight_pos d x).ne this

/-- At every point the form is a positive multiple of `det`. -/
theorem sameRay_form (d : ℕ) (x : Fin d → ℝ) :
    SameRay ℝ (form d x) Matrix.detRowAlternating :=
  SameRay.sameRay_pos_smul_left _ (weight_pos d x)

/-- On a model space every tangent coordinate change is the identity. -/
theorem tangentCoordChange_self {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (x y z v : V) : tangentCoordChange 𝓘(ℝ, V) x y z v = v := by
  rw [show tangentCoordChange 𝓘(ℝ, V) x y z = 1 from
    TangentBundle.coordChange_model_space x y z]
  rfl

/-- The components of the form on constant coordinate vectors are smooth on every chart. -/
theorem contMDiffOn_form (d : ℕ) (x₀ : Fin d → ℝ) (v : Fin d → Fin d → ℝ) :
    ContMDiffOn 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ) ∞
      (fun x ↦ form d x fun i ↦ tangentCoordChange 𝓘(ℝ, Fin d → ℝ) x₀ x x (v i))
      (chartAt (Fin d → ℝ) x₀).source := by
  have hs : ContMDiff 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ) ∞
      (fun x : Fin d → ℝ ↦ weight d x * Matrix.det (Matrix.of v)) :=
    contMDiff_iff_contDiff.mpr ((contDiff_weight d).mul contDiff_const)
  refine hs.contMDiffOn.congr fun x _ ↦ ?_
  simp only [tangentCoordChange_self]
  rfl

/-- The form on `ℝ³` takes different values at `0` and at `e₁`: it is not constant. -/
theorem form_three_ne :
    form 3 0 ≠ form 3 (Pi.single 0 1) := fun h ↦ by
  have := congrArg (fun a ↦ a ⇑(Pi.basisFun ℝ (Fin 3))) h
  have h0 : weight 3 0 = 1 := by simp [weight]
  have h1 : weight 3 (Pi.single 0 1) = 2 := by
    simp only [weight, Fin.sum_univ_three]
    rw [Pi.single_eq_same, Pi.single_eq_of_ne (by decide), Pi.single_eq_of_ne (by decide)]
    norm_num
  simp only [form_apply_basisFun, h0, h1] at this
  norm_num at this

end Manifold.OrientationVolume
