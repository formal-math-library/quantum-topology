/-
Tensor ideals and the mates of morphisms.
-/
import Canon.TensorCat.QuotientPivotal

/-!
# Mates in a tensor ideal

Morphisms of a rigid category that agree modulo a tensor ideal have mates that agree modulo it.

* `CategoryTheory.TensorIdeal.rightAdjointMate_sub_mem`: the statement.
-/

universe w v u

namespace CategoryTheory.TensorIdeal

open MonoidalCategory

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RightRigidCategory C] {I : TensorIdeal k C}

/-- If the difference of two morphisms is in a tensor ideal, so is that of their mates. -/
theorem rightAdjointMate_sub_mem {X Y : C} {f g : X ⟶ Y} (h : f - g ∈ I.hom X Y) :
    fᘁ - gᘁ ∈ I.hom (Yᘁ) (Xᘁ) := by
  rw [← I.quotientFunctor_map_eq_zero_iff, Functor.map_sub, sub_eq_zero] at h
  rw [← I.quotientFunctor_map_eq_zero_iff, Functor.map_sub, sub_eq_zero,
    quotientFunctor_map_rightAdjointMate, h, ← quotientFunctor_map_rightAdjointMate]

end CategoryTheory.TensorIdeal
