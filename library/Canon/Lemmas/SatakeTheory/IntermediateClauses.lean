/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.ClassicalLanglands.DModule.IntermediateExtension

/-!
# The clauses of holonomic modules and of intermediate extensions

The clauses of the two definitions as single properties, so that one clause can be used without
the others: a holonomic module is quasi-coherent, and near each point of `Y` an intermediate
extension of the structure sheaf of `Y` has a chart on which it is the delta module.

## Main definitions

* `SatakeTheory.IsDeltaOn`: the module is the delta module of a coordinate subspace.
* `SatakeTheory.HasDeltaChart`: there is such a chart around a point.

## Main results

* `SatakeTheory.isQuasicoherent_of_isHolonomic`
* `SatakeTheory.isIntermediateExtensionOfStructure_iff`
-/

universe u

open AlgebraicGeometry CategoryTheory ClassicalLanglands DerivedGeometry TopologicalSpace

namespace SatakeTheory

attribute [local instance] sectionsAlgebra operatorsRing

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
  {M : SheafOfModules.{u} (differentialOperatorSheaf X)}

theorem isQuasicoherent_of_isCoherent (h : IsCoherentDModule M) :
    isQuasicoherentDModule X M :=
  h.1

theorem isQuasicoherent_of_isHolonomic (h : IsHolonomicDModule M) :
    isQuasicoherentDModule X M :=
  isQuasicoherent_of_isCoherent h.1

variable [CharZero k]

variable (M) in
/-- On an affine open with coordinates the sections of `M` are the delta module of the common
zeros of the coordinates in `S`. -/
def IsDeltaOn {V : X.left.Opens} (hV : IsAffineOpen V) {n : ℕ}
    (c : CoordinateSystem k Γ(X.left, V) (Fin n)) (S : Set (Fin n)) : Prop :=
  Nonempty ((differentialOperatorsOn X V ⧸ deltaRelations hV c S)
    ≃ₗ[differentialOperatorsOn X V] dSections M V)

variable (M) in
/-- Near `x` the set `Y` is the common zero set of some coordinates and `M` its delta module. -/
def HasDeltaChart (Y : Set X.left) (x : X.left) : Prop :=
  ∃ (V : X.left.Opens) (hV : IsAffineOpen V) (n : ℕ)
    (c : CoordinateSystem k Γ(X.left, V) (Fin n)) (S : Set (Fin n)),
    x ∈ V ∧ (∀ y ∈ V, y ∈ Y ↔ ∀ i ∈ S, y ∉ X.left.basicOpen (c.coord i)) ∧ IsDeltaOn M hV c S

/-- The definition of an intermediate extension with the clause about charts as one property. -/
theorem isIntermediateExtensionOfStructure_iff {Y : Set X.left} :
    IsIntermediateExtensionOfStructure X Y M ↔
      IsHolonomicDModule M ∧ IsZeroOn M ⟨(closure Y)ᶜ, isClosed_closure.isOpen_compl⟩ ∧
      (∀ N : SheafOfModules.{u} (differentialOperatorSheaf X), isQuasicoherentDModule X N →
        IsZeroOn N ⟨(closure (closure Y \ Y))ᶜ, isClosed_closure.isOpen_compl⟩ →
        (∀ f : N ⟶ M, f = 0) ∧ ∀ g : M ⟶ N, g = 0) ∧ ∀ x ∈ Y, HasDeltaChart M Y x :=
  Iff.rfl

theorem isHolonomic_of_isIntermediateExtension {Y : Set X.left}
    (h : IsIntermediateExtensionOfStructure X Y M) : IsHolonomicDModule M :=
  (isIntermediateExtensionOfStructure_iff.1 h).1

theorem isZeroOn_of_isIntermediateExtension {Y : Set X.left}
    (h : IsIntermediateExtensionOfStructure X Y M) :
    IsZeroOn M ⟨(closure Y)ᶜ, isClosed_closure.isOpen_compl⟩ :=
  (isIntermediateExtensionOfStructure_iff.1 h).2.1

end SatakeTheory
