/-
Tensor products with a zero object.
-/
import Mathlib.CategoryTheory.Monoidal.Preadditive

/-!
# Tensor products with a zero object

In a monoidal category with additive tensor product, the tensor product of a zero object with
any object, on either side, is a zero object.
-/

universe v u

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [MonoidalPreadditive C]

/-- The tensor product of a zero object with an object is a zero object. -/
theorem isZero_tensorObj_of_isZero_left {X : C} (h : IsZero X) (Y : C) : IsZero (X ⊗ Y) := by
  rw [IsZero.iff_id_eq_zero, ← id_whiskerRight, (IsZero.iff_id_eq_zero X).1 h,
    MonoidalPreadditive.zero_whiskerRight]

/-- The tensor product of an object with a zero object is a zero object. -/
theorem isZero_tensorObj_of_isZero_right (X : C) {Y : C} (h : IsZero Y) : IsZero (X ⊗ Y) := by
  rw [IsZero.iff_id_eq_zero, ← MonoidalCategory.whiskerLeft_id, (IsZero.iff_id_eq_zero Y).1 h,
    MonoidalPreadditive.whiskerLeft_zero]

end TensorCat
