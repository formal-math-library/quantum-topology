import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo

/-!
# Bicolimits in bicategories

A cocone on a pseudofunctor `F : J ⥤ᵖ B` with apex `D` is a strong transformation from `F` to the
pseudofunctor constant at `D`, and it is a bicolimit if composing it with 1-morphisms out of `D`
gives equivalences of categories from `D ⟶ E` to the categories of cocones with apex `E`.
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

namespace Canon

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans

variable (J : Type u₁) [Bicategory.{w₁, v₁} J] {B : Type u₂} [Bicategory.{w₂, v₂} B]

/-- The pseudofunctor constant at an object. -/
abbrev constPseudofunctor (X : B) : J ⥤ᵖ B where
  obj _ := X
  map _ := 𝟙 X
  map₂ _ := 𝟙 _
  mapId _ := Iso.refl _
  mapComp _ _ := (λ_ (𝟙 X)).symm

variable {J}

/-- A 1-morphism as a strong transformation of constant pseudofunctors. -/
@[simps app]
def constPseudofunctorMap {X Y : B} (f : X ⟶ Y) :
    constPseudofunctor J X ⟶ constPseudofunctor J Y where
  app _ := f
  naturality _ := λ_ f ≪≫ (ρ_ f).symm
  naturality_naturality _ := by simp
  naturality_id _ := by simp
  naturality_comp _ _ := by simp

/-- A 2-morphism as a modification between the strong transformations of constant
pseudofunctors that its source and target give. -/
def constPseudofunctorMap₂ {X Y : B} {f g : X ⟶ Y} (η : f ⟶ g) :
    constPseudofunctorMap (J := J) f ⟶ constPseudofunctorMap (J := J) g :=
  ⟨{ app := fun _ => η, naturality := fun _ => by simp [constPseudofunctorMap] }⟩

/-- Composition of a cocone with the 1-morphisms out of its apex, as a functor to cocones with a
new apex. -/
@[simps obj]
def coconePostcomp {F : J ⥤ᵖ B} {D : B} (σ : F ⟶ constPseudofunctor J D) (E : B) :
    (D ⟶ E) ⥤ (F ⟶ constPseudofunctor J E) where
  obj f := σ ≫ constPseudofunctorMap f
  map η := σ ◁ constPseudofunctorMap₂ η
  map_id _ := by ext; exact whiskerLeft_id _ _
  map_comp _ _ := by ext; exact whiskerLeft_comp _ _ _

/-- A cocone on a pseudofunctor, that is a strong transformation to a constant pseudofunctor, is a
bicolimit if composing with it gives, for every object `E`, an equivalence between the category
of 1-morphisms from the apex to `E` and the category of cocones with apex `E`, whose morphisms
are modifications.


-/
def IsBicolimit {F : J ⥤ᵖ B} {D : B} (σ : F ⟶ constPseudofunctor J D) : Prop :=
  ∀ E : B, (coconePostcomp σ E).IsEquivalence

end Canon
