/-
Components of a clasper for a link of a link pattern whose surface is connected.
-/
import Canon.Topology.Knot.Clasper.Tree

/-!
# Components of a clasper with a connected surface

For a clasper for a link of a link pattern whose surface is connected: there is a component,
each component is the whole surface, every constituent lies in each component, and the part of
a component in the nodes and the edges is the union of the nodes and the edges.
-/

open Set
open scoped Manifold ContDiff

namespace Clasper.Component

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {P : LinkPattern I M} {γ : P.Link} {G : Clasper γ}

/-- When the surface of a clasper is connected, each of its components is the whole surface. -/
theorem carrier_eq_surface (hG : IsConnected G.surface) (K : G.Component) :
    K.carrier = G.surface := by
  obtain ⟨x, hx, hK⟩ := K.exists_eq
  rw [hK]
  exact hG.isPreconnected.connectedComponentIn hx

/-- A clasper whose surface is connected has a component. -/
theorem nonempty_of_isConnected (hG : IsConnected G.surface) : Nonempty G.Component := by
  obtain ⟨x, hx⟩ := hG.nonempty
  exact ⟨⟨G.surface, x, hx, (hG.isPreconnected.connectedComponentIn hx).symm⟩⟩

/-- When the surface of a clasper is connected, every constituent lies in each component. -/
theorem mem_constituents (hG : IsConnected G.surface) (K : G.Component) (c : G.Constituent) :
    c ∈ K.constituents := by
  show range (G.piece c) ⊆ K.carrier
  rw [carrier_eq_surface hG K]
  exact fun x hx => Or.inl (mem_iUnion.2 ⟨c, hx⟩)

/-- When the surface of a clasper is connected, the part of a component that lies in the nodes
and the edges is the union of the nodes and the edges. -/
theorem carrier_inter_kindSet_node_union_edgeSet (hG : IsConnected G.surface)
    (K : G.Component) :
    K.carrier ∩ (G.kindSet .node ∪ G.edgeSet) = G.kindSet .node ∪ G.edgeSet := by
  rw [carrier_eq_surface hG K]
  refine inter_eq_right.2 ?_
  rintro x (hx | hx)
  · simp only [Clasper.kindSet, mem_iUnion] at hx
    obtain ⟨c, -, hx⟩ := hx
    exact Or.inl (mem_iUnion.2 ⟨c, hx⟩)
  · exact Or.inr hx

end Clasper.Component
