/-
Complex conjugation of the S-matrix.
-/
import Canon.Lemmas.ModularData.Unitary
import Canon.Lemmas.TensorCat.Premodular
import Canon.Lemmas.TensorCat.SMatrixSymmetry
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Complex conjugation of the S-matrix

The entries of the S-matrix of a pre-modular category over `ℂ` are conjugated by passing to dual
objects; the dimensions are real.

## Main results

* `TensorCat.IsPremodular.conj_sMatrix`: in a pre-modular category over `ℂ`,
  `conj s_{x,y} = s_{x,y*}`; `TensorCat.IsPremodular.conj_ribbonScalarDim`: the dimensions of
  the simple objects are real.
-/

open CategoryTheory.PivotalCategoryB (pivotalIso pivotalIso_naturality)

universe w v u

open CategoryTheory MonoidalCategory
open scoped ComplexConjugate

namespace TensorCat

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] [Fintype (SimpleClass C)]

/-- The dimensions of the simple objects of a pre-modular category over `ℂ` are real. -/
theorem IsPremodular.conj_ribbonScalarDim {θ : 𝟭 C ≅ 𝟭 C} (h : IsPremodular ℂ θ)
    (x : SimpleClass C) : conj (ribbonScalarDim ℂ θ x.out) = ribbonScalarDim ℂ θ x.out := by
  have := h.1
  have hr : IsRibbon θ := h.2
  exact ModularData.conj_dim
    (N := fun x y z : SimpleClass C => fusionCoeff ℂ x.out y.out z.out)
    (S := sMatrix ℂ θ) (dual := SimpleClass.dual ℂ) (one := SimpleClass.unit ℂ C)
    (d := fun x => ribbonScalarDim ℂ θ x.out)
    (SimpleClass.dual_involutive ℂ) (SimpleClass.fusionCoeff_dual_frobenius ℂ)
    (fun x y z => fusionCoeff_comm ℂ x.out y.out z.out)
    (sMatrix_mul_sMatrix ℂ θ hr.1) (sMatrix_symm ℂ θ) (sMatrix_unit_right ℂ θ)
    (hr.ribbonScalarDim_dual_out ℂ) (ribbonScalarDim_unit_out ℂ θ hr.1) x

/-- Complex conjugation of an entry of the S-matrix of a pre-modular category over `ℂ` amounts
to passing to the dual class in one index. -/
theorem IsPremodular.conj_sMatrix [IsFusion ℂ C] {θ : 𝟭 C ≅ 𝟭 C} (h : IsPremodular ℂ θ)
    (x y : SimpleClass C) : conj (sMatrix ℂ θ x y) = sMatrix ℂ θ x (SimpleClass.dual ℂ y) := by
  have hr : IsRibbon θ := h.2
  exact ModularData.conj_S_apply
    (N := fun x y z : SimpleClass C => fusionCoeff ℂ x.out y.out z.out)
    (S := sMatrix ℂ θ) (dual := SimpleClass.dual ℂ) (one := SimpleClass.unit ℂ C)
    (d := fun x => ribbonScalarDim ℂ θ x.out)
    (SimpleClass.dual_involutive ℂ) (SimpleClass.fusionCoeff_dual_frobenius ℂ)
    (fun x y z => fusionCoeff_comm ℂ x.out y.out z.out)
    (sMatrix_mul_sMatrix ℂ θ hr.1) (sMatrix_symm ℂ θ) (sMatrix_unit_right ℂ θ)
    (fun x => ribbonScalarDim_ne_zero ℂ θ x.out)
    (hr.ribbonScalarDim_dual_out ℂ) (ribbonScalarDim_unit_out ℂ θ hr.1) x y

end TensorCat
