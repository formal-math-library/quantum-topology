/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.QuantumTrace.Components.Unique
import Canon.Lemmas.QuantumTrace.FareyHiatt.Uniqueness

/-!
# Hiatt's coordinate changes are unique

Between two ideal triangulations of a surface, connected or not, there is at most one coordinate
change of Hiatt: the composition along a sequence of diagonal exchanges and re-indexings does not
depend on the sequence.

## Main results

* `Skein.IsHiattChange.unique`
-/

namespace Skein

/-- **Hiatt's coordinate change between two ideal triangulations is unique.** -/
theorem IsHiattChange.unique {S : Type*} [TopologicalSpace S] {F E : Type*} [Fintype F]
    [DecidableEq F] [DecidableEq E] {R : Type*} [CommRing R] [IsDomain R] {ω : Rˣ}
    {T T' : Surface.IdealTriangulation S F E}
    {θ θ' : ChekhovFock.balancedFraction ω T'.side ≃ₐ[R] ChekhovFock.balancedFraction ω T.side}
    (h : IsHiattChange ω T T' θ) (h' : IsHiattChange ω T T' θ') : θ = θ' :=
  have := T.finite_edges
  eq_of_forall_isConnected (fun _ _ hC _ _ _ _ _ _ _ _ _ h h' =>
    have := Subtype.connectedSpace hC
    h.eq_of_connectedSpace h') h h'

end Skein
