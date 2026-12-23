import Mathlib.CategoryTheory.PathCategory.Basic
import Mathlib.CategoryTheory.Quotient

/-!
# The relations of a category presented by diagrams, isomorphisms and stacks

Let the arrows of a quiver be diagrams, with a relation of being isomorphic between two
diagrams, a relation of being a stack between three, and a property of being a unit. The
category that they present has the composable sequences of diagrams as morphisms, modulo the
relations of this file: isomorphic diagrams are equal, a diagram followed by another is each of
their stacks, and a unit is an identity.

## Main definitions

* `RibbonGraphB.stackRelators`: the pairs of sequences that the three relations identify.
* `RibbonGraphB.stackRel`: the relation between sequences with the same source and target that
  these pairs give.
-/

open CategoryTheory

universe v u

namespace RibbonGraphB

variable {V : Type u} [Quiver.{v} V]

/-- The pairs of composable sequences of arrows of the quiver `V` that three relations on its
arrows identify, each pair with its source and its target:

* two arrows `D` and `D'` with `iso D D'`, each as a sequence of length one;
* an arrow `D₁` followed by an arrow `D₂`, and an arrow `D` with `isStack D₁ D₂ D`;
* an arrow `E` with `isUnit E`, and the empty sequence at its source. -/
def stackRelators (iso : ∀ {A B : V}, (A ⟶ B) → (A ⟶ B) → Prop)
    (isStack : ∀ {A B E : V}, (A ⟶ B) → (B ⟶ E) → (A ⟶ E) → Prop)
    (isUnit : ∀ {A : V}, (A ⟶ A) → Prop) :
    Set (Σ P Q : Paths V, (P ⟶ Q) × (P ⟶ Q)) :=
  {x | (∃ (A B : V) (D D' : A ⟶ B), iso D D' ∧
        x = ⟨(Paths.of V).obj A, (Paths.of V).obj B, (Paths.of V).map D, (Paths.of V).map D'⟩) ∨
      (∃ (A B E : V) (D₁ : A ⟶ B) (D₂ : B ⟶ E) (D : A ⟶ E), isStack D₁ D₂ D ∧
        x = ⟨(Paths.of V).obj A, (Paths.of V).obj E,
          (Paths.of V).map D₁ ≫ (Paths.of V).map D₂, (Paths.of V).map D⟩) ∨
      ∃ (A : V) (E : A ⟶ A), isUnit E ∧
        x = ⟨(Paths.of V).obj A, (Paths.of V).obj A, (Paths.of V).map E,
          𝟙 ((Paths.of V).obj A)⟩}

/-- The relation between two composable sequences of arrows of the quiver `V`, with the same
source and the same target, of forming one of the pairs `RibbonGraphB.stackRelators`. The
category presented by the arrows and the three relations is the quotient of the category of
sequences by the smallest congruence containing this relation. -/
def stackRel (iso : ∀ {A B : V}, (A ⟶ B) → (A ⟶ B) → Prop)
    (isStack : ∀ {A B E : V}, (A ⟶ B) → (B ⟶ E) → (A ⟶ E) → Prop)
    (isUnit : ∀ {A : V}, (A ⟶ A) → Prop) : HomRel (Paths V) :=
  fun P Q p q => (⟨P, Q, p, q⟩ : Σ P Q : Paths V, (P ⟶ Q) × (P ⟶ Q)) ∈
    stackRelators iso isStack isUnit

variable {iso : ∀ {A B : V}, (A ⟶ B) → (A ⟶ B) → Prop}
  {isStack : ∀ {A B E : V}, (A ⟶ B) → (B ⟶ E) → (A ⟶ E) → Prop}
  {isUnit : ∀ {A : V}, (A ⟶ A) → Prop}

/-- Isomorphic arrows are related. -/
theorem stackRel_iso {A B : V} {D D' : A ⟶ B} (h : iso D D') :
    stackRel iso isStack isUnit ((Paths.of V).map D) ((Paths.of V).map D') :=
  Or.inl ⟨A, B, D, D', h, rfl⟩

/-- An arrow followed by another is related to each of their stacks. -/
theorem stackRel_stack {A B E : V} {D₁ : A ⟶ B} {D₂ : B ⟶ E} {D : A ⟶ E}
    (h : isStack D₁ D₂ D) :
    stackRel iso isStack isUnit ((Paths.of V).map D₁ ≫ (Paths.of V).map D₂)
      ((Paths.of V).map D) :=
  Or.inr (Or.inl ⟨A, B, E, D₁, D₂, D, h, rfl⟩)

/-- A unit is related to the empty sequence. -/
theorem stackRel_unit {A : V} {E : A ⟶ A} (h : isUnit E) :
    stackRel iso isStack isUnit ((Paths.of V).map E) (𝟙 ((Paths.of V).obj A)) :=
  Or.inr (Or.inr ⟨A, E, h, rfl⟩)

/-- A functor on the category of sequences sends related sequences to the same morphism as soon
as it does so for the three kinds of pairs. -/
theorem map_eq_of_stackRel {𝒟 : Type*} [Category 𝒟] (F : Paths V ⥤ 𝒟)
    (h_iso : ∀ {A B : V} {D D' : A ⟶ B}, iso D D' →
      F.map ((Paths.of V).map D) = F.map ((Paths.of V).map D'))
    (h_stack : ∀ {A B E : V} {D₁ : A ⟶ B} {D₂ : B ⟶ E} {D : A ⟶ E}, isStack D₁ D₂ D →
      F.map ((Paths.of V).map D₁) ≫ F.map ((Paths.of V).map D₂) = F.map ((Paths.of V).map D))
    (h_unit : ∀ {A : V} {E : A ⟶ A}, isUnit E →
      F.map ((Paths.of V).map E) = 𝟙 (F.obj ((Paths.of V).obj A)))
    {P Q : Paths V} {p q : P ⟶ Q} (h : stackRel iso isStack isUnit p q) : F.map p = F.map q := by
  rcases h with ⟨A, B, D, D', h, e⟩ | ⟨A, B, E, D₁, D₂, D, h, e⟩ | ⟨A, E, h, e⟩
  · cases e
    exact h_iso h
  · cases e
    exact (F.map_comp _ _).trans (h_stack h)
  · cases e
    exact (h_unit h).trans (F.map_id _).symm

end RibbonGraphB
