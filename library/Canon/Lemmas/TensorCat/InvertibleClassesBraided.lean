/-
The group of invertible objects of a braided category.
-/
import Canon.TensorCat.InvertibleClasses
import Mathlib.CategoryTheory.Monoidal.Skeleton

/-!
# The invertible objects of a braided category

## Main results

* `TensorCat.invertibleClasses_of_braided`: in a braided category the group of invertible objects
  consists of the classes of the objects with an inverse on one side, and it is abelian.
-/

universe v u

open CategoryTheory MonoidalCategory

namespace TensorCat

/-- In a braided category the group of invertible objects consists of the classes of the objects `t`
with `t ⊗ l ≅ 𝟙` for some object `l`, and it is abelian. -/
theorem invertibleClasses_of_braided (C : Type u) [Category.{v} C] [MonoidalCategory C]
    [BraidedCategory C] :
    (∀ t : C, (∃ a : InvertibleClasses C, (a : Skeleton C) = toSkeleton t) ↔
      ∃ l : C, Nonempty (t ⊗ l ≅ 𝟙_ C)) ∧ ∀ a b : InvertibleClasses C, a * b = b * a := by
  refine ⟨fun t => ⟨fun ⟨a, ha⟩ => ?_, fun ⟨l, ⟨e⟩⟩ => ?_⟩, fun a b => Units.ext (mul_comm _ _)⟩
  · refine ⟨(fromSkeleton C).obj (a⁻¹ : InvertibleClasses C).1, toSkeleton_eq_toSkeleton_iff.1 ?_⟩
    rw [Skeleton.toSkeleton_tensorObj, ← ha, toSkeleton_fromSkeleton_obj]
    exact a.mul_inv
  · have h : toSkeleton t * toSkeleton l = 1 :=
      (Skeleton.toSkeleton_tensorObj t l).symm.trans (toSkeleton_eq_toSkeleton_iff.2 ⟨e⟩)
    exact ⟨⟨toSkeleton t, toSkeleton l, h, (mul_comm _ _).trans h⟩, rfl⟩

end TensorCat
