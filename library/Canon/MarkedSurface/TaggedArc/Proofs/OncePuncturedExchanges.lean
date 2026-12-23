/-
Arcs of a closed surface with one marked point as a system of exchanges.
-/
import Canon.Lemmas.Cluster.SemifieldSeed.FlipSystemTransfer
import Canon.Lemmas.FareySet.OncePunctured
import Canon.Lemmas.FareySet.OncePuncturedArcs
import Canon.MarkedSurface.TaggedArc.Arc

/-!
# Arcs of a closed surface with one marked point

On a closed surface of genus `g` with one marked point every triangulation of the universal cover
has `6 g - 3` edges, all inner, and all cusps lie over one point. Through a bijection of the arcs
with the orbits of simple inner pairs of cusps that respects compatibility, the arcs form a
system of exchanges on `6 g - 3` indices and the ideal triangulations have `6 g - 3` arcs.

## Main results

* `MarkedSurface.card_innerEdge_of_oncePunctured`: there are `6 g - 3` inner edges.
* `MarkedSurface.hasExchanges_arc_of_oncePunctured`: the arcs form a system of exchanges.
* `MarkedSurface.ncard_isIdealTriangulation_of_oncePunctured`: `6 g - 3` arcs.
-/

open scoped Manifold
open Cluster.FlipSystem

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) 1 S] [T2Space S] [CompactSpace S] {g : ℕ} {x₀ : S}
  {G C E ι : Type*} [Group G] [CircularOrder C] [MulAction G C] [TopologicalSpace E]
  [MulAction G E] [SimplyConnectedSpace E]
  {p : E → {x : S // x ∉ (↑({x₀} : Finset S) : Set S)}} {cusp : C → Filter E}
  (T : FareySet.IdealTriangulation G p cusp ι)

omit [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) 1 S] [T2Space S]
  [CompactSpace S] in
/-- On a closed surface of genus `g` with one marked point there are `6 g - 3` inner edges. -/
theorem card_innerEdge_of_oncePunctured (hS : Surface.IsOfType S g 0 0) :
    Nat.card {j // T.IsInnerEdge j} = 6 * g - 3 := by
  have hU : Surface.IsOfType {x : S // x ∉ (↑({x₀} : Finset S) : Set S)} g 0 1 :=
    Surface.IdealTriangulation.isOfType_notMem_singleton hS
  rw [Nat.card_congr (Equiv.subtypeUnivEquiv (T.isInnerEdge_of_isOfType hU))]
  obtain ⟨n, T₀, -⟩ := T.exists_liesOver
  have := T₀.card_edges_add_six_of_isOfType hU
  omega

variable (e : Arc (𝓡∂ 2) ({x₀} : Finset S) ≃ FareySet.ArcOrbit C G)

omit [IsManifold (𝓡∂ 2) 1 S] in
include T in
/-- **The arcs of a closed surface with one marked point form a system of exchanges.** -/
theorem hasExchanges_arc_of_oncePunctured (hS : Surface.IsOfType S g 0 0)
    (he : ∀ a b, a.Compatible b ↔ FareySet.ArcOrbit.Compatible (e a) (e b))
    (hfin : Finite ι) :
    HasExchanges (Arc.Compatible (I := 𝓡∂ 2) (M := ({x₀} : Finset S))) (Fin (6 * g - 3)) := by
  classical
  have := T.isFareyAction
  have := T.subsingleton_cuspOrbit (by simp)
  exact (T.hasExchanges_arcs.comap e he).congr
    (Finite.equivFinOfCardEq (card_innerEdge_of_oncePunctured T hS))

omit [IsManifold (𝓡∂ 2) 1 S] in
include T in
/-- Ideal triangulations of a closed surface of genus `g` with one marked point have `6 g - 3`
arcs. -/
theorem ncard_isIdealTriangulation_of_oncePunctured (hS : Surface.IsOfType S g 0 0)
    (he : ∀ a b, a.Compatible b ↔ FareySet.ArcOrbit.Compatible (e a) (e b)) (hfin : Finite ι)
    {X : Set (Arc (𝓡∂ 2) ({x₀} : Finset S))} (hX : IsIdealTriangulation X) :
    X.ncard = 6 * g - 3 := by
  obtain ⟨lab, hlab, rfl⟩ :=
    (hasExchanges_arc_of_oncePunctured T e hS he hfin).exists_labelling hX
  rw [Set.ncard_range_of_injective hlab, Nat.card_fin]

end MarkedSurface
