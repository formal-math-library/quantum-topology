import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.ObjectProperty.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Biproducts

/-!
# Centralizers and the Müger centre of a braided category

Two objects centralize each other when their double braiding is trivial. The centralizer of a
class of objects is the full subcategory of objects centralizing all of them, and the Müger centre
is the centralizer of all objects, the class of transparent objects.
-/

open CategoryTheory MonoidalCategory Limits

namespace Canon

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- Two objects of a braided category centralize each other when their double braiding, the
braiding of `X` past `Y` followed by the braiding of `Y` past `X`, is the identity of `X ⊗ Y`.

-/
def Centralizes (X Y : C) : Prop :=
  (β_ X Y).hom ≫ (β_ Y X).hom = 𝟙 (X ⊗ Y)

/-- The centralizer of a class `K` of objects of a braided category: the objects that centralize
every object of `K`, taken as a full subcategory.

-/
def centralizer (K : ObjectProperty C) : ObjectProperty C :=
  fun X => ∀ Y, K Y → Centralizes X Y

variable (C) in
/-- The Müger centre of a braided category: the full subcategory of transparent objects, that is,
of the objects that centralize every object.

-/
def muegerCentre : ObjectProperty C :=
  centralizer ⊤

variable (C) in
/-- The Müger centre is trivial when every transparent object is a finite direct sum (possibly
empty) of copies of the tensor unit. For a pre-modular category of non-zero dimension whose simple
objects have only scalar endomorphisms this is the same as being modular.


-/
def HasTrivialMuegerCentre [HasZeroMorphisms C] : Prop :=
  ∀ X, muegerCentre C X → ∃ (n : ℕ) (b : Bicone fun _ : Fin n => 𝟙_ C),
    Nonempty b.IsBilimit ∧ Nonempty (X ≅ b.pt)

end Canon
