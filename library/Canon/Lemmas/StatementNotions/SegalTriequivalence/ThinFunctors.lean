/-
Pseudofunctors to a bicategory without parallel cells.
-/
import Canon.CategoryTheory.Bicategory.Biequivalence

/-!
# Pseudofunctors to thin bicategories

In a thin bicategory two parallel 1-morphisms are equal and two parallel 2-morphisms too. All
coherence laws hold there, so pseudofunctors and pseudonatural transformations are given by their
values on objects.

## Main definitions

* `StatementNotions.IsThin`: thin bicategories.
* `StatementNotions.IsThin.pseudofunctor`: a map of objects and 1-morphisms as a pseudofunctor.
* `StatementNotions.IsThin.transformation`: a family of 1-morphisms as a transformation.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory

namespace StatementNotions

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {C : Type u₂} [Bicategory.{w₂, v₂} C]

variable (C) in
/-- A bicategory is thin when it has no two different parallel 1-morphisms or 2-morphisms. -/
class IsThin : Prop where
  hom_eq {a b : C} (f g : a ⟶ b) : f = g
  hom₂_eq {a b : C} {f g : a ⟶ b} (η θ : f ⟶ g) : η = θ

namespace IsThin

variable [IsThin C]

/-- Parallel 1-morphisms are isomorphic. -/
def iso {a b : C} (f g : a ⟶ b) : f ≅ g := eqToIso (hom_eq f g)

/-- A map of objects and 1-morphisms as a pseudofunctor. -/
def pseudofunctor (obj : B → C) (map : ∀ {a b : B}, (a ⟶ b) → (obj a ⟶ obj b)) : B ⥤ᵖ C where
  obj := obj
  map := map
  map₂ _ := (iso _ _).hom
  mapId _ := iso _ _
  mapComp _ _ := iso _ _
  map₂_id _ := hom₂_eq _ _
  map₂_comp _ _ := hom₂_eq _ _
  map₂_whisker_left _ _ _ _ := hom₂_eq _ _
  map₂_whisker_right _ _ := hom₂_eq _ _
  map₂_associator _ _ _ := hom₂_eq _ _
  map₂_left_unitor _ := hom₂_eq _ _
  map₂_right_unitor _ := hom₂_eq _ _

/-- A family of 1-morphisms as a pseudonatural transformation. -/
def transformation {F G : B ⥤ᵖ C} (app : ∀ a, F.obj a ⟶ G.obj a) : F.StrongTrans G where
  app := app
  naturality _ := iso _ _
  naturality_naturality _ := hom₂_eq _ _
  naturality_id _ := hom₂_eq _ _
  naturality_comp _ _ := hom₂_eq _ _

/-- Two 1-morphisms in opposite directions form an equivalence. -/
def equivalence {a b : C} (f : a ⟶ b) (g : b ⟶ a) : Bicategory.Equivalence a b where
  hom := f
  inv := g
  unit := iso _ _
  counit := iso _ _
  left_triangle := Iso.ext (hom₂_eq _ _)

end IsThin

end StatementNotions
