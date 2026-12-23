/-
Braidings pass along full monoidal functors.
-/
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# Braidings and full monoidal functors

A family of isomorphisms `X ⊗ Y ≅ Y ⊗ X` that is the image of a braiding under a full monoidal
functor, surjective on objects, is a braiding.

## Main definitions

* `StatementNotions.braidedCategoryOfFull`: the braiding of the target.
-/

open CategoryTheory MonoidalCategory Functor LaxMonoidal

namespace StatementNotions

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
  [BraidedCategory C] (F : C ⥤ D) [F.Monoidal] [F.Full]

/-- The target of a full monoidal functor that is surjective on objects is braided by the images of
the braidings of the source. -/
abbrev braidedCategoryOfFull (hF : Function.Surjective F.obj) (β : ∀ X Y : D, X ⊗ Y ≅ Y ⊗ X)
    (w : ∀ X Y : C, μ F X Y ≫ F.map (β_ X Y).hom = (β _ _).hom ≫ μ F Y X) : BraidedCategory D :=
  have right : ∀ (X : D) {Y Z : D} (f : Y ⟶ Z), X ◁ f ≫ (β X Z).hom = (β X Y).hom ≫ f ▷ X := by
    intro X Y Z f
    obtain ⟨X, rfl⟩ := hF X
    obtain ⟨Y, rfl⟩ := hF Y
    obtain ⟨Z, rfl⟩ := hF Z
    obtain ⟨f, rfl⟩ := F.map_surjective f
    rw [← cancel_mono (μ F _ _), Category.assoc, ← w, μ_natural_right_assoc, ← F.map_comp,
      BraidedCategory.braiding_naturality_right, F.map_comp, ← Category.assoc, w, Category.assoc,
      Category.assoc, μ_natural_left]
  have left : ∀ {X Y : D} (f : X ⟶ Y) (Z : D), f ▷ Z ≫ (β Y Z).hom = (β X Z).hom ≫ Z ◁ f := by
    intro X Y f Z
    obtain ⟨X, rfl⟩ := hF X
    obtain ⟨Y, rfl⟩ := hF Y
    obtain ⟨Z, rfl⟩ := hF Z
    obtain ⟨f, rfl⟩ := F.map_surjective f
    rw [← cancel_mono (μ F _ _), Category.assoc, ← w, μ_natural_left_assoc, ← F.map_comp,
      BraidedCategory.braiding_naturality_left, F.map_comp, ← Category.assoc, w, Category.assoc,
      Category.assoc, μ_natural_right]
  { braiding := β
    braiding_naturality_right := right
    braiding_naturality_left := left
    hexagon_forward := by
      intro X Y Z
      obtain ⟨X, rfl⟩ := hF X
      obtain ⟨Y, rfl⟩ := hF Y
      obtain ⟨Z, rfl⟩ := hF Z
      rw [← cancel_mono (F.obj Y ◁ μ F Z X), ← cancel_mono (μ F Y (Z ⊗ X))]
      simp only [Category.assoc]
      rw [← LaxMonoidal.associativity, ← reassoc_of% (right (F.obj X) (μ F Y Z)), ← reassoc_of% w,
        ← LaxMonoidal.associativity_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, ← w,
        MonoidalCategory.whiskerLeft_comp_assoc, μ_natural_right,
        ← LaxMonoidal.associativity_assoc, ← comp_whiskerRight_assoc, ← w,
        comp_whiskerRight_assoc, μ_natural_left_assoc]
      simp only [← F.map_comp, BraidedCategory.hexagon_forward]
    hexagon_reverse := by
      intro X Y Z
      obtain ⟨X, rfl⟩ := hF X
      obtain ⟨Y, rfl⟩ := hF Y
      obtain ⟨Z, rfl⟩ := hF Z
      rw [← cancel_mono (μ F Z X ▷ F.obj Y), ← cancel_mono (μ F (Z ⊗ X) Y)]
      simp only [Category.assoc]
      rw [← LaxMonoidal.associativity_inv, ← reassoc_of% (left (μ F X Y) (F.obj Z)),
        ← reassoc_of% w, ← LaxMonoidal.associativity_inv_assoc, ← comp_whiskerRight_assoc, ← w,
        comp_whiskerRight_assoc, μ_natural_left, ← LaxMonoidal.associativity_inv_assoc,
        ← MonoidalCategory.whiskerLeft_comp_assoc, ← w,
        MonoidalCategory.whiskerLeft_comp_assoc, μ_natural_right_assoc]
      simp only [← F.map_comp, BraidedCategory.hexagon_reverse] }

end StatementNotions
