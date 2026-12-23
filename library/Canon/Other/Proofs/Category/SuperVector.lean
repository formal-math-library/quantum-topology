import Canon.Other.Proofs.Lemmas.Category.MuegerCentre.Basic
import Canon.Other.Proofs.Category.MuegerCentre
import Mathlib.CategoryTheory.Monoidal.Preadditive
import Mathlib.CategoryTheory.Simple

/-!
# Fermions and super vector spaces

A fermion is an invertible simple object with self-braiding `-1`. A braided category has the
category of super vector spaces as its Müger centre when its transparent simple objects are the
unit and one fermion; it is itself of that type when, in addition, everything is transparent.
-/

open CategoryTheory MonoidalCategory Limits

namespace Canon

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [BraidedCategory C]

/-- A fermion: a self-dual invertible simple object `f`, so `f ⊗ f ≅ 𝟙`, whose braiding with
itself is minus the identity, as that of the odd line of super vector spaces.


-/
structure IsFermion (f : C) : Prop where
  /-- A fermion is simple. -/
  simple : Simple f
  /-- A fermion is its own inverse. -/
  tensor_self : Nonempty (f ⊗ f ≅ 𝟙_ C)
  /-- A fermion braids with itself by a sign. -/
  braiding_self : (β_ f f).hom = -𝟙 (f ⊗ f)

variable (C)

/-- The Müger centre is the category of super vector spaces: it contains a fermion `f`, and every
transparent simple object is isomorphic to the unit or to `f`. It is the form taken here of
*slightly degenerate*; a braided equivalence with super vector spaces is not part of it.


-/
def HasSuperVectorMuegerCentre : Prop :=
  ∃ f : C, IsFermion f ∧ muegerCentre C f ∧
    ∀ X : C, Simple X → muegerCentre C X → Nonempty (X ≅ 𝟙_ C) ∨ Nonempty (X ≅ f)

/-- A category of super vector spaces: the double braiding is trivial throughout, and the simple
objects are the unit and one fermion. This is the form taken here of being super vector spaces
with the sign-twisted braiding, among braided fusion categories.


-/
structure IsSuperVectorCategory : Prop where
  /-- The braiding is symmetric. -/
  symmetric : ∀ X Y : C, Centralizes X Y
  /-- The simple objects are the unit and a fermion. -/
  exists_fermion : ∃ f : C, IsFermion f ∧
    ∀ X : C, Simple X → Nonempty (X ≅ 𝟙_ C) ∨ Nonempty (X ≅ f)

end Canon
