/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.StateSum.Functional

/-!
# Duality data compatible with a trace, and bending of morphisms

For the independence of the state sum of the order of the vertices, the only facts about duals
that are used are collected in `StateSum.TraceDual tr A A'`: two exact pairings, of `A` with `A'`
and of `A'` with `A` (in a pivotal category: the one of an object with its dual, and the one
given by the pivotal structure), such that the trace of a partial trace over `A` or `A'`, on
either side, is the trace (in a spherical category: the left trace is compatible with left
partial traces, the right trace with right ones, and the two agree).

With such data a morphism with a tensor factor `A'` in its target (or source) is bent into one
with a tensor factor `A` in its source (or target): `bendR`, `unbendR` for the last factor and
`bendL`, `unbendL` for the first.  These are the maps `Φ₁, Ψ₁, Φ₂, Ψ₂` of
`StateSum.LabelModel.SwapData` for the label model of a category.
-/

open CategoryTheory MonoidalCategory

universe u u₁ v₁

namespace StateSum

variable {k : Type u} [Field k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  [Preadditive C] [Linear k C]

/-- Duality data for the objects `A`, `A'` compatible with the family `tr` of linear forms on
endomorphisms: an exact pairing `(η, ε)` of `A` with `A'`, an exact pairing `(η', ε')` of `A'`
with `A`, and the four identities saying that the form of a partial trace is the form: over
`A` on the right (closed with `η`, `ε'`), over `A'` on the right (`η'`, `ε`), over `A` on the
left (`η'`, `ε`) and over `A'` on the left (`η`, `ε'`). -/
structure TraceDual (tr : ∀ X : C, (X ⟶ X) →ₗ[k] k) (A A' : C) where
  /-- The coevaluation of `A` with `A'`. -/
  η : 𝟙_ C ⟶ A ⊗ A'
  /-- The evaluation of `A` with `A'`. -/
  ε : A' ⊗ A ⟶ 𝟙_ C
  /-- The coevaluation of `A'` with `A`. -/
  η' : 𝟙_ C ⟶ A' ⊗ A
  /-- The evaluation of `A'` with `A`. -/
  ε' : A ⊗ A' ⟶ 𝟙_ C
  /-- First zigzag identity of `(η, ε)`. -/
  zig : A' ◁ η ≫ (α_ A' A A').inv ≫ ε ▷ A' = (ρ_ A').hom ≫ (λ_ A').inv
  /-- Second zigzag identity of `(η, ε)`. -/
  zag : η ▷ A ≫ (α_ A A' A).hom ≫ A ◁ ε = (λ_ A).hom ≫ (ρ_ A).inv
  /-- First zigzag identity of `(η', ε')`. -/
  zig' : A ◁ η' ≫ (α_ A A' A).inv ≫ ε' ▷ A = (ρ_ A).hom ≫ (λ_ A).inv
  /-- Second zigzag identity of `(η', ε')`. -/
  zag' : η' ▷ A' ≫ (α_ A' A A').hom ≫ A' ◁ ε' = (λ_ A').hom ≫ (ρ_ A').inv
  /-- The form of the right partial trace over `A`. -/
  trace_right : ∀ (X : C) (g : X ⊗ A ⟶ X ⊗ A),
    tr X ((ρ_ X).inv ≫ X ◁ η ≫ (α_ X A A').inv ≫ g ▷ A' ≫ (α_ X A A').hom ≫ X ◁ ε' ≫
      (ρ_ X).hom) = tr (X ⊗ A) g
  /-- The form of the right partial trace over `A'`. -/
  trace_right' : ∀ (X : C) (g : X ⊗ A' ⟶ X ⊗ A'),
    tr X ((ρ_ X).inv ≫ X ◁ η' ≫ (α_ X A' A).inv ≫ g ▷ A ≫ (α_ X A' A).hom ≫ X ◁ ε ≫
      (ρ_ X).hom) = tr (X ⊗ A') g
  /-- The form of the left partial trace over `A`. -/
  trace_left : ∀ (X : C) (g : A ⊗ X ⟶ A ⊗ X),
    tr X ((λ_ X).inv ≫ η' ▷ X ≫ (α_ A' A X).hom ≫ A' ◁ g ≫ (α_ A' A X).inv ≫ ε ▷ X ≫
      (λ_ X).hom) = tr (A ⊗ X) g
  /-- The form of the left partial trace over `A'`. -/
  trace_left' : ∀ (X : C) (g : A' ⊗ X ⟶ A' ⊗ X),
    tr X ((λ_ X).inv ≫ η ▷ X ≫ (α_ A A' X).hom ≫ A ◁ g ≫ (α_ A A' X).inv ≫ ε' ▷ X ≫
      (λ_ X).hom) = tr (A' ⊗ X) g

namespace TraceDual

variable {tr : ∀ X : C, (X ⟶ X) →ₗ[k] k} {A A' : C} (D : TraceDual tr A A')

/-- The duality data with the roles of the two objects exchanged. -/
def symm : TraceDual tr A' A where
  η := D.η'
  ε := D.ε'
  η' := D.η
  ε' := D.ε
  zig := D.zig'
  zag := D.zag'
  zig' := D.zig
  zag' := D.zag
  trace_right := D.trace_right'
  trace_right' := D.trace_right
  trace_left := D.trace_left'
  trace_left' := D.trace_left

/-- Bend the last tensor factor `A'` of the target into a last tensor factor `A` of the source,
with the evaluation `ε : A' ⊗ A ⟶ 𝟙`. -/
def bendR {P Q : C} (x : P ⟶ Q ⊗ A') : P ⊗ A ⟶ Q :=
  x ▷ A ≫ (α_ Q A' A).hom ≫ Q ◁ D.ε ≫ (ρ_ Q).hom

/-- Bend the last tensor factor `A'` of the source into a last tensor factor `A` of the target,
with the coevaluation `η' : 𝟙 ⟶ A' ⊗ A`. -/
def unbendR {P Q : C} (y : Q ⊗ A' ⟶ P) : Q ⟶ P ⊗ A :=
  (ρ_ Q).inv ≫ Q ◁ D.η' ≫ (α_ Q A' A).inv ≫ y ▷ A

/-- Bend the first tensor factor `A'` of the target into a first tensor factor `A` of the source,
with the evaluation `ε' : A ⊗ A' ⟶ 𝟙`. -/
def bendL {R Q : C} (x : R ⟶ A' ⊗ Q) : A ⊗ R ⟶ Q :=
  A ◁ x ≫ (α_ A A' Q).inv ≫ D.ε' ▷ Q ≫ (λ_ Q).hom

/-- Bend the first tensor factor `A'` of the source into a first tensor factor `A` of the target,
with the coevaluation `η : 𝟙 ⟶ A ⊗ A'`. -/
def unbendL {R Q : C} (y : A' ⊗ Q ⟶ R) : Q ⟶ A ⊗ R :=
  (λ_ Q).inv ≫ D.η ▷ Q ≫ (α_ A A' Q).hom ≫ A ◁ y

end TraceDual

end StateSum
