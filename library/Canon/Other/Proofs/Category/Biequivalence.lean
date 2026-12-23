import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
import Mathlib.CategoryTheory.Bicategory.Functor.Pseudofunctor
import Mathlib.CategoryTheory.Equivalence

/-!
# Equivalences in and of bicategories

A 1-morphism of a bicategory is an internal equivalence when it is invertible up to invertible
2-morphisms. A homomorphism of bicategories, that is a pseudofunctor, is an equivalence of
bicategories when it reaches every object up to internal equivalence and is an equivalence on each
category of 1-morphisms.
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

namespace Canon

open CategoryTheory Bicategory

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {C : Type u₂} [Bicategory.{w₂, v₂} C]

/-- A 1-morphism `f : a ⟶ b` of a bicategory is an internal equivalence if some `g : b ⟶ a` is
inverse to it up to invertible 2-morphisms on both sides; no compatibility between the two
2-morphisms is asked for.

-/
def IsInternalEquivalence {a b : B} (f : a ⟶ b) : Prop :=
  ∃ g : b ⟶ a, Nonempty (𝟙 a ≅ f ≫ g) ∧ Nonempty (g ≫ f ≅ 𝟙 b)

/-- Two objects of a bicategory are equivalent if some 1-morphism between them is an internal
equivalence.

-/
def AreEquivalentObjects (a b : B) : Prop :=
  ∃ f : a ⟶ b, IsInternalEquivalence f

/-- A pseudofunctor is an equivalence of bicategories if every object of the target is equivalent
to the image of an object and each functor between categories of 1-morphisms is an equivalence of
categories, that is essentially full on 1-morphisms and fully faithful on 2-morphisms.

-/
structure IsBiequivalence (F : B ⥤ᵖ C) : Prop where
  /-- every object of the target is equivalent to one in the image -/
  essSurj : ∀ c : C, ∃ b : B, AreEquivalentObjects (F.obj b) c
  /-- on each category of 1-morphisms the pseudofunctor is an equivalence of categories -/
  isEquivalence_mapFunctor : ∀ a b : B, (F.mapFunctor a b).IsEquivalence

variable (B C) in
/-- Two bicategories are equivalent if there is a pseudofunctor from the first to the second that
is an equivalence of bicategories.

-/
def Biequivalent : Prop :=
  ∃ F : B ⥤ᵖ C, IsBiequivalence F

end Canon
