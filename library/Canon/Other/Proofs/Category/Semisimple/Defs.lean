import Mathlib.CategoryTheory.Abelian.Basic
import Mathlib.CategoryTheory.Preadditive.Schur
import Mathlib.CategoryTheory.Simple

/-!
# Semisimple categories and isomorphism classes of simple objects: definitions

An object is semisimple if it is a finite direct sum of simple objects. We also define the type
of isomorphism classes of simple objects of a category, and the rank of a category.
-/

universe v u

namespace Canon

open CategoryTheory Limits

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]

/-- An object is semisimple if it is isomorphic to a direct sum of finitely many simple objects.
The empty sum is allowed, so zero objects are semisimple.


-/
def IsSemisimpleObject (X : C) : Prop :=
  ∃ (n : ℕ) (f : Fin n → C), (∀ i, Simple (f i)) ∧
    ∃ b : Bicone f, Nonempty b.IsBilimit ∧ Nonempty (X ≅ b.pt)

/-- A category is semisimple if each of its objects is a finite direct sum of simple objects and
Schur's lemma holds: a nonzero morphism between simple objects is an isomorphism. The second
condition is automatic in an abelian category; without it the free modules of finite rank over the
dual numbers would be semisimple.


-/
class IsSemisimpleCategory (C : Type u) [Category.{v} C] [HasZeroMorphisms C] : Prop where
  isSemisimpleObject : ∀ X : C, IsSemisimpleObject X
  /-- Schur's lemma, which a category with kernels satisfies automatically. -/
  isIso_of_ne_zero : ∀ {X Y : C}, Simple X → Simple Y → ∀ {f : X ⟶ Y}, f ≠ 0 → IsIso f := by
    intros; exact CategoryTheory.isIso_of_hom_simple (by assumption)

variable (C)

/-- Isomorphism, as an equivalence relation on the simple objects of a category. -/
def simpleObjectSetoid : Setoid {X : C // Simple X} where
  r X Y := Nonempty (X.1 ≅ Y.1)
  iseqv := ⟨fun X => ⟨Iso.refl _⟩, fun h => h.map Iso.symm,
    fun h h' => ⟨h.some ≪≫ h'.some⟩⟩

/-- The set `O(C)` of isomorphism classes of simple objects of a category `C`.

-/
def SimpleClass : Type u :=
  Quotient (simpleObjectSetoid C)

variable {C}

namespace SimpleClass

/-- The isomorphism class of a simple object.

-/
def mk (X : C) [hX : Simple X] : SimpleClass C :=
  Quotient.mk (simpleObjectSetoid C) ⟨X, hX⟩

/-- A representative of an isomorphism class of simple objects.


-/
noncomputable def rep (s : SimpleClass C) : C :=
  (Quotient.out s).1

instance simple_rep (s : SimpleClass C) : Simple s.rep :=
  (Quotient.out s).2

end SimpleClass

variable (C)

/-- The rank of a category: the number of isomorphism classes of its simple objects.


-/
noncomputable def simpleRank : ℕ :=
  Nat.card (SimpleClass C)

end Canon
