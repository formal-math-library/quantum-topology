import Canon.Lemmas.MainEquivalence.DirectImage.ImageMaps
import Mathlib.CategoryTheory.Endomorphism
import Mathlib.CategoryTheory.HomCongr

/-!
# Sections of the image of a unit object

Let `F ⊣ S` be an adjunction whose left adjoint `F` is monoidal. Maps from the unit object to the
image of the unit object under `S` are endomorphisms of the latter.

## Main definitions and results

* `CategoryTheory.Adjunction.unitSections`: the bijection.
* `CategoryTheory.Adjunction.unitSections_comp_unitImageMap`: composites with maps of images.
-/

universe v₁ v₂ v₃ u₁ u₂ u₃

open CategoryTheory MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal

namespace CategoryTheory.Adjunction

variable {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B] {B' : Type u₃}
  [Category.{v₃} B'] [MonoidalCategory A] [MonoidalCategory B] [MonoidalCategory B'] {F : A ⥤ B}
  [F.Monoidal] {F' : A ⥤ B'} [F'.Monoidal] {S : B ⥤ A} {S' : B' ⥤ A} (adj : F ⊣ S)
  (adj' : F' ⊣ S')

/-- **Sections of the image of the unit object** are endomorphisms of this object. -/
def unitSections : End (𝟙_ B) ≃ (𝟙_ A ⟶ S.obj (𝟙_ B)) :=
  ((Functor.Monoidal.εIso F).homCongr (Iso.refl _)).trans (adj.homEquiv _ _)

theorem unitSections_apply (c : End (𝟙_ B)) :
    adj.unitSections c = adj.homEquiv _ _ (η F ≫ c) :=
  congrArg (fun f ↦ adj.homEquiv _ _ (η F ≫ f)) (Category.comp_id c)

/-- Endomorphisms of the unit object act on sections. -/
theorem comp_unitSections (a : End (𝟙_ A)) (c : End (𝟙_ B)) :
    a ≫ adj.unitSections c = adj.unitSections ((ε F ≫ F.map a ≫ η F) ≫ c) := by
  simp [unitSections_apply, ← adj.homEquiv_naturality_left]

/-- **Maps of images on sections.** -/
theorem unitSections_comp_unitImageMap {H : B ⥤ B'} [H.Monoidal] (α : F' ⟶ F ⋙ H)
    [NatTrans.IsMonoidal α] (c : End (𝟙_ B)) :
    adj.unitSections c ≫ adj.unitImageMap adj' α =
      adj'.unitSections (ε H ≫ H.map c ≫ η H) := by
  refine (adj'.homEquiv _ _).symm.injective ?_
  rw [unitImageMap, homEquiv_symm_comp_imageMap]
  have h : ε F' ≫ α.app (𝟙_ A) = ε H ≫ H.map (ε F) := NatTrans.IsMonoidal.unit
  have h' : α.app (𝟙_ A) ≫ H.map (η F) = η F' ≫ ε H := by
    rw [← cancel_epi (ε F'), reassoc_of% h]
    simp [← Functor.map_comp]
  simp [unitSections_apply, reassoc_of% h']

end CategoryTheory.Adjunction
