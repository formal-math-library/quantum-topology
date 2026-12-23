import Canon.ClassicalLanglands.Pinning

/-!
# Simple, simply connected pinned groups

The simple roots of a simple group do not fall into two orthogonal parts, and the coroots of a
simply connected group span the cocharacters of its torus.

## Main definitions

* `MainEquivalence.IsSimplyConnectedSimple`: simple, simply connected pinned groups.
-/

noncomputable section

open HopfAlgebra

universe u

namespace MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]

/-- The pinned group is simple and simply connected: it has simple roots, no proper part of them is
orthogonal to the rest, and the coroots span the cocharacters of the torus. -/
structure IsSimplyConnectedSimple (P : Pinning k H X) : Prop where
  nonempty_simpleRoots : P.simpleRoots.Nonempty
  eq_simpleRoots : ∀ S ⊆ P.simpleRoots, S.Nonempty →
    (∀ α ∈ S, ∀ β ∈ P.simpleRoots \ S, ∀ c, P.IsCoroot α c → c β = 0) → S = P.simpleRoots
  closure_positiveCoroots : AddSubgroup.closure P.positiveCoroots = ⊤

end MainEquivalence

end
