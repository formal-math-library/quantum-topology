import Canon.Other.Proofs.Category.Biequivalence
import Canon.Other.Proofs.Category.SymmetricMonoidalBicategory.Homomorphism

/-!
# Equivalences of symmetric monoidal bicategories

A symmetric monoidal homomorphism is an equivalence of symmetric monoidal bicategories when its
underlying pseudofunctor is an equivalence of bicategories. Schommer-Pries's Whitehead theorem
(Theorem 2.25 of his thesis) is the reason for this choice: it shows that exactly these
homomorphisms have an inverse homomorphism up to equivalence.
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

namespace Canon

open CategoryTheory

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] [SymmetricMonoidalBicategoryData B]
  {C : Type u₂} [Bicategory.{w₂, v₂} C] [SymmetricMonoidalBicategoryData C]

/-- A symmetric monoidal homomorphism is a symmetric monoidal equivalence if, forgetting the
monoidal structure, it is an equivalence of bicategories: it reaches every object up to
equivalence and induces an equivalence on each category of 1-morphisms.


-/
def SymmetricMonoidalHomomorphism.IsEquivalence (H : SymmetricMonoidalHomomorphism B C) : Prop :=
  IsBiequivalence H.toPseudofunctor

variable (B C) in
/-- Two symmetric monoidal bicategories are equivalent if a symmetric monoidal homomorphism from
the first to the second is a symmetric monoidal equivalence.

-/
def SymmetricMonoidalBiequivalent : Prop :=
  ∃ H : SymmetricMonoidalHomomorphism B C, H.IsEquivalence

end Canon
