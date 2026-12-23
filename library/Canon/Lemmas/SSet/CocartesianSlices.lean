import Canon.Lemmas.ComplementaryLemmas.PairDiagrams.Point
import Canon.Lemmas.FoundationalLemmas.CoCartesianSlice.Lifting

/-!
# CoCartesian fibrations of simplicial sets through slices

An edge `e : x ⟶ y` of `X` is coCartesian for a map `p : X ⟶ S` if the map of slices
`X_{e/} ⟶ X_{x/} ×_{S_{p x/}} S_{p e/}` is a trivial Kan fibration (Lurie, *Higher topos theory*,
Definition 2.4.1.1, dualised), and `p` is a coCartesian fibration if it is an inner fibration with
enough such edges (Definition 2.4.2.1).  We show that the notions of this library, which are stated
with fillers of horns, are these.

## Main results

* `SSet.isCocartesianEdge_iff_trivialFibrations_sliceMap`
* `SSet.isCocartesianFibration_iff_trivialFibrations_sliceMap`
-/

universe u

open CategoryTheory Simplicial FoundationalLemmas.CoCartesianSlice

namespace SSet

variable {X S : SSet.{u}} (p : X ⟶ S)

/-- An edge `e : x ⟶ y` is coCartesian exactly when the map of slices
`X_{e/} ⟶ X_{x/} ×_{S_{p x/}} S_{p e/}` is a trivial Kan fibration. -/
theorem isCocartesianEdge_iff_trivialFibrations_sliceMap (e : X _⦋1⦌) :
    IsCocartesianEdge p e ↔ trivialFibrations (sliceMap p e) :=
  (ComplementaryLemmas.isCocartesianEdge_iff p e).trans (trivialFibrations_sliceMap_iff p e).symm

/-- A map `p` is a coCartesian fibration exactly when it is an inner fibration and every edge of the
base that starts at `p x` lifts to an edge `e` that starts at `x` and for which the map of slices
`X_{e/} ⟶ X_{x/} ×_{S_{p x/}} S_{p e/}` is a trivial Kan fibration. -/
theorem isCocartesianFibration_iff_trivialFibrations_sliceMap :
    IsCocartesianFibration p ↔ innerFibrations p ∧
      ∀ (x : X _⦋0⦌) (g : S _⦋1⦌), S.δ 1 g = p.app _ x →
        ∃ e : X _⦋1⦌, X.δ 1 e = x ∧ p.app _ e = g ∧ trivialFibrations (sliceMap p e) := by
  simp only [IsCocartesianFibration, isCocartesianEdge_iff_trivialFibrations_sliceMap]

end SSet
