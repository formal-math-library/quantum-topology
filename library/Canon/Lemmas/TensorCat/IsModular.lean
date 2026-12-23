import Canon.TensorCat.Modular
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Modularity as invertibility of the S-matrix

`TensorCat.IsModular k θ` asks for finitely many classes of simple objects and a non-degenerate
S-matrix.  When the classes carry a `Fintype` and a `DecidableEq` instance, so that the
S-matrix has a determinant and an inverse, this is the same as a non-zero determinant, or as
invertibility of the S-matrix.
-/

universe w v u

namespace TensorCat

open CategoryTheory MonoidalCategory

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
  [Fintype (SimpleClass C)] [DecidableEq (SimpleClass C)]

/-- A pre-modular category is modular exactly when the determinant of its S-matrix is not
zero. -/
theorem isModular_iff_det_ne_zero (θ : 𝟭 C ≅ 𝟭 C) :
    IsModular k θ ↔ IsPremodular k θ ∧ (sMatrix k θ).det ≠ 0 := by
  rw [← Matrix.nondegenerate_iff_det_ne_zero]
  exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, inferInstance, h.2⟩⟩

/-- A pre-modular category is modular exactly when its S-matrix is invertible. -/
theorem isModular_iff_isUnit (θ : 𝟭 C ≅ 𝟭 C) :
    IsModular k θ ↔ IsPremodular k θ ∧ IsUnit (sMatrix k θ) := by
  rw [isModular_iff_det_ne_zero, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]

/-- The S-matrix of a modular category is invertible. -/
theorem IsModular.isUnit_sMatrix {θ : 𝟭 C ≅ 𝟭 C} (h : IsModular k θ) : IsUnit (sMatrix k θ) :=
  ((isModular_iff_isUnit k θ).1 h).2

/-- The S-matrix of a modular category has a non-zero determinant. -/
theorem IsModular.det_sMatrix_ne_zero {θ : 𝟭 C ≅ 𝟭 C} (h : IsModular k θ) :
    (sMatrix k θ).det ≠ 0 :=
  ((isModular_iff_det_ne_zero k θ).1 h).2

end TensorCat
