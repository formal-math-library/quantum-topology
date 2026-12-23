import Canon.Other.Proofs.Category.PartialTrace
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.CategoryTheory.Retract
import Mathlib.CategoryTheory.ObjectProperty.Basic

/-!
# Ideals of objects and modified traces

An ideal of a monoidal category is a class of objects closed under retracts and under tensoring
with arbitrary objects. A modified trace on an ideal is a family of linear forms on the
endomorphisms of its objects that is cyclic and compatible with the two partial traces.
-/

open CategoryTheory MonoidalCategory

namespace Canon

universe w v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- An ideal of objects of a monoidal category: a class of objects closed under retracts and
under tensoring with any object on either side.

-/
structure IsObjectIdeal (I : ObjectProperty C) : Prop where
  /-- A retract of an object of the ideal is in the ideal. -/
  of_retract : ∀ {U X : C}, Retract U X → I X → I U
  /-- The ideal absorbs tensoring on the left. -/
  tensor_left : ∀ (W : C) {X : C}, I X → I (W ⊗ X)
  /-- The ideal absorbs tensoring on the right. -/
  tensor_right : ∀ (W : C) {X : C}, I X → I (X ⊗ W)

/-- The class of retracts of the objects `J ⊗ X`, for `X` any object: the right ideal generated
by `J`, and its ideal when the category is braided.

-/
def rightIdealGeneratedBy (J : C) : ObjectProperty C :=
  fun P => ∃ X : C, Nonempty (Retract P (J ⊗ X))

variable (k : Type w) [CommRing k] [Preadditive C] [Linear k C]
variable [RightRigidCategory C] [PivotalCategory C]

/-- A modified trace on a class `I` of objects (in the source, an ideal): a family of linear
forms on endomorphisms of objects of `I` which is cyclic and takes the same value on an
endomorphism of a tensor product as on its partial trace, on either side, onto a factor in `I`.


-/
structure IsModifiedTrace (I : ObjectProperty C) (t : ∀ P : C, I P → ((P ⟶ P) →ₗ[k] k)) :
    Prop where
  /-- The forms are cyclic. -/
  cyclic : ∀ {U V : C} (hU : I U) (hV : I V) (g : U ⟶ V) (h : V ⟶ U),
    t U hU (g ≫ h) = t V hV (h ≫ g)
  /-- Closing up a factor on the right does not change the value. -/
  right_partial : ∀ {U W : C} (hU : I U) (hUW : I (U ⊗ W)) (f : U ⊗ W ⟶ U ⊗ W),
    t (U ⊗ W) hUW f = t U hU (rightPartialTrace W f)
  /-- Closing up a factor on the left does not change the value. -/
  left_partial : ∀ {U W : C} (hU : I U) (hWU : I (W ⊗ U)) (f : W ⊗ U ⟶ W ⊗ U),
    t (W ⊗ U) hWU f = t U hU (leftPartialTrace W f)

end Canon
