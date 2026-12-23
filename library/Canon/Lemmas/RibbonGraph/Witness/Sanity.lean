/-
Tests for the one-object category of colours.
-/
import Canon.Lemmas.RibbonGraph.Witness
import Mathlib.CategoryTheory.Discrete.Basic

/-!
# Tests for the one-object category of colours

`Dot` has one object and one morphism, so all colourings by it of one ribbon graph agree.
-/

namespace RibbonGraphB.DotSanity

open CategoryTheory MonoidalCategory

universe u v

/-- There is one object. -/
theorem existsUnique_dot : ∃! _X : Dot.{u}, True :=
  ⟨Dot.pt, trivial, fun X _ => by cases X; rfl⟩

/-- There is one morphism between any two objects. -/
theorem subsingleton_hom (X Y : Dot.{u}) :
    Nonempty (@Quiver.Hom Dot.{u} (Dot.category.{v}).toQuiver X Y) ∧
      Subsingleton (@Quiver.Hom Dot.{u} (Dot.category.{v}).toQuiver X Y) :=
  ⟨⟨PUnit.unit⟩, ⟨fun _ _ => rfl⟩⟩

/-- The tensor product of two objects is the object, which is the unit and its own dual. -/
theorem tensor_eq (X Y : Dot.{u}) :
    (Dot.monoidalCategory.{v}).tensorObj X Y = Dot.pt ∧
      (Dot.monoidalCategory.{v}).tensorUnit = (Dot.pt : Dot.{u}) :=
  ⟨rfl, rfl⟩

/-- The object is its own right dual: there are an evaluation and a coevaluation, and they satisfy
the two triangle identities. -/
theorem rightDual_eq (X : Dot.{u}) :
    ((Dot.rightRigidCategory.{v}).rightDual X).rightDual = Dot.pt ∧
      Nonempty (@ExactPairing Dot.{u} Dot.category.{v} Dot.monoidalCategory.{v} X Dot.pt) :=
  ⟨rfl, ⟨by cases X; exact ((Dot.rightRigidCategory.{v}).rightDual Dot.pt).exact⟩⟩

/-- It is the terminal category: it is equivalent to the discrete category on one object. -/
theorem nonempty_equivalence_discretePUnit :
    Nonempty (@CategoryTheory.Equivalence Dot.{u} (Discrete PUnit.{1}) Dot.category.{v} _) :=
  ⟨{ functor := (Functor.const _).obj ⟨PUnit.unit⟩
     inverse := (Functor.const _).obj Dot.pt
     unitIso := NatIso.ofComponents fun X => by cases X; exact Iso.refl _
     counitIso := NatIso.ofComponents fun X => eqToIso (by cases X; rfl) }⟩

/-- Any bands and annuli have exactly one colouring by its object. -/
theorem existsUnique_colouring (ι : Type) : ∃! _c : ι → Dot.{u}, True :=
  ⟨fun _ => Dot.pt, trivial, fun c _ => funext fun i => by cases c i; rfl⟩

end RibbonGraphB.DotSanity
