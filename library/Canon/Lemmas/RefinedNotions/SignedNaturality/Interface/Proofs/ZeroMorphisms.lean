/-
The morphism zero between groups with signs.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.Interface.SignedGroups
import Mathlib.CategoryTheory.Limits.Shapes.ZeroMorphisms

/-!
# Zero morphisms of groups with signs

The zero homomorphism of two groups with signs is a morphism, and its composites are zero.
-/

open CategoryTheory

universe u

namespace RefinedNotions.SignedNaturality.SignedGroup

variable {A B C : SignedGroup.{u}}

/-- The zero homomorphism carries signs to signs. -/
theorem isSigned_zero (A B : SignedGroup.{u}) : IsSigned A B 0 := fun δ _ =>
  ⟨1, Submonoid.one_mem _, fun _ => map_zero δ⟩

instance : Limits.HasZeroMorphisms SignedGroup.{u} where
  zero A B := ⟨homMk 0 (isSigned_zero A B)⟩
  comp_zero f C := by
    obtain ⟨f, hf, rfl⟩ := exists_homMk f
    exact homMk_comp _ _
  zero_comp A {B C} f := by
    obtain ⟨f, hf, rfl⟩ := exists_homMk f
    exact (homMk_comp _ _).trans (homMk_eq_iff.2
      ⟨1, Submonoid.one_mem _, fun _ => (map_zero f).symm⟩)

/-- Zero is given by the zero homomorphism. -/
theorem homMk_zero (h : IsSigned A B 0) : homMk 0 h = 0 := rfl

end RefinedNotions.SignedNaturality.SignedGroup
