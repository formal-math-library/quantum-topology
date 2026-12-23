/-
The edges of a ribbon graph in a manifold.
-/
import Canon.RibbonGraph.Meridian
import Canon.Lemmas.RibbonGraph.InManifold
import Canon.Lemmas.RibbonGraph.InManifoldMap

/-!
# The edges of a ribbon graph

An edge of a ribbon graph in a manifold is the image of the core of one ribbon in a drawing of
the graph, with the colour of that ribbon.

* `RibbonGraphB.InManifold.Drawing.isEdge`: the ribbons of a drawing give edges of its graph.
* `RibbonGraphB.InManifold.IsEdge.exists_mem_strands`: every point of an edge is a coloured point
  of the graph, of the colour of the edge.
* `RibbonGraphB.InManifold.colour_eq_of_mem_strands`, `RibbonGraphB.InManifold.IsEdge.colour_eq`:
  a point of the ribbons has one colour, so an edge has one colour.
* `RibbonGraphB.InManifold.Drawing.eq_of_mem_edge`: two ribbons of a drawing give edges without a
  common point.
* `RibbonGraphB.InManifold.Drawing.isEdge_iff`: in a Hausdorff manifold the edges of the graph of
  a drawing are exactly those given by its ribbons, so they do not depend on the drawing.
* `RibbonGraphB.InManifold.IsEdge.image`: an orientation-preserving diffeomorphism that carries a
  graph onto another one carries edges to edges.
-/

open CategoryTheory MonoidalCategory Set
open scoped ContDiff Manifold Topology

universe v u

noncomputable section

namespace RibbonGraphB.InManifold

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M}

/-- A ribbon of a drawing gives an edge of the graph that it draws, of the colour of the
ribbon. -/
theorem Drawing.isEdge (P : Drawing C o) (ρ : Fin P.diagram.graph.ribbons) :
    P.graph.IsEdge (P.edge ρ) (P.diagram.colouring.ribbon ρ) :=
  ⟨P, ρ, rfl, rfl, rfl⟩

/-- A point of the core of a ribbon lies in the domain of a drawing. -/
theorem Drawing.strand_mem_nhd (P : Drawing C o) (ρ : Fin P.diagram.graph.ribbons) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : P.diagram.strand ρ s ∈ P.nhd :=
  P.support_subset_nhd (Or.inl (mem_iUnion.2 ⟨ρ, s, hs, rfl⟩))

/-- The core of a ribbon lies in the domain of a drawing. -/
theorem Drawing.image_strand_subset_nhd (P : Drawing C o) (ρ : Fin P.diagram.graph.ribbons) :
    P.diagram.strand ρ '' Icc 0 1 ⊆ P.nhd :=
  image_subset_iff.2 fun _ => P.strand_mem_nhd ρ

/-- Two ribbons of a drawing give edges without a common point. -/
theorem Drawing.eq_of_mem_edge (P : Drawing C o) {ρ ρ' : Fin P.diagram.graph.ribbons} {x : M}
    (h : x ∈ P.edge ρ) (h' : x ∈ P.edge ρ') : ρ = ρ' := by
  obtain ⟨_, ⟨s, hs, rfl⟩, rfl⟩ := h
  obtain ⟨_, ⟨s', hs', rfl⟩, he⟩ := h'
  exact ((P.diagram.strand_injective ρ' ρ s' s hs' hs
    (P.injOn_chart (P.strand_mem_nhd ρ' hs') (P.strand_mem_nhd ρ hs) he)).1).symm

/-- A coloured point of the graph of a drawing lies on the edge of a ribbon of the same
colour. -/
theorem Drawing.exists_mem_edge_of_mem_strands (P : Drawing C o)
    {z : Σ x : M, TangentSpace I x × TangentSpace I x × C} (hz : z ∈ P.graph.strands) :
    ∃ ρ, z.1 ∈ P.edge ρ ∧ z.2.2.2 = P.diagram.colouring.ribbon ρ := by
  obtain ⟨_, ⟨ρ, s, hs, a, -, b, -, c, rfl⟩, rfl⟩ := hz
  exact ⟨ρ, ⟨_, ⟨s, hs, rfl⟩, rfl⟩, rfl⟩

/-- A point of the ribbons of a ribbon graph has one colour. -/
theorem colour_eq_of_mem_strands (T : InManifold C o)
    {z z' : Σ x : M, TangentSpace I x × TangentSpace I x × C} (hz : z ∈ T.strands)
    (hz' : z' ∈ T.strands) (h : z.1 = z'.1) : z.2.2.2 = z'.2.2.2 := by
  obtain rfl | ⟨P, rfl⟩ := T.eq_void_or_exists_graph_eq
  · exact absurd hz (notMem_empty _)
  obtain ⟨ρ, hρ, hc⟩ := P.exists_mem_edge_of_mem_strands hz
  obtain ⟨ρ', hρ', hc'⟩ := P.exists_mem_edge_of_mem_strands hz'
  obtain rfl := P.eq_of_mem_edge hρ (h ▸ hρ')
  exact hc.trans hc'.symm

/-- Every point of an edge is a coloured point of the graph, of the colour of the edge. -/
theorem IsEdge.exists_mem_strands {T : InManifold C o} {e : Set M} {X : C} (h : T.IsEdge e X)
    {x : M} (hx : x ∈ e) : ∃ z ∈ T.strands, z.1 = x ∧ z.2.2.2 = X := by
  obtain ⟨P, ρ, rfl, rfl, rfl⟩ := h
  obtain ⟨_, ⟨s, hs, rfl⟩, rfl⟩ := hx
  exact ⟨_, ⟨_, ⟨ρ, s, hs, 1, one_pos, 1, one_pos, 0, rfl⟩, rfl⟩, rfl, rfl⟩

/-- An edge has a point. -/
theorem IsEdge.nonempty {T : InManifold C o} {e : Set M} {X : C} (h : T.IsEdge e X) :
    e.Nonempty := by
  obtain ⟨P, ρ, -, rfl, -⟩ := h
  exact ⟨_, _, ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩, rfl⟩

/-- An edge has one colour. -/
theorem IsEdge.colour_eq {T : InManifold C o} {e : Set M} {X X' : C} (h : T.IsEdge e X)
    (h' : T.IsEdge e X') : X = X' := by
  obtain ⟨x, hx⟩ := h.nonempty
  obtain ⟨z, hz, hzx, rfl⟩ := h.exists_mem_strands hx
  obtain ⟨z', hz', hzx', rfl⟩ := h'.exists_mem_strands hx
  exact T.colour_eq_of_mem_strands hz hz' (hzx.trans hzx'.symm)

/-- The colour of an edge of the graph of a drawing is the colour of a ribbon of the
diagram. -/
theorem IsEdge.exists_ribbon {P : Drawing C o} {e : Set M} {X : C} (h : P.graph.IsEdge e X) :
    ∃ ρ, P.diagram.colouring.ribbon ρ = X := by
  obtain ⟨x, hx⟩ := h.nonempty
  obtain ⟨z, hz, -, rfl⟩ := h.exists_mem_strands hx
  obtain ⟨ρ, -, hc⟩ := P.exists_mem_edge_of_mem_strands hz
  exact ⟨ρ, hc.symm⟩

/-- A ribbon graph without ribbons has no edge. -/
theorem not_isEdge_of_strands_eq_empty {T : InManifold C o} (h : T.strands = ∅) (e : Set M)
    (X : C) : ¬ T.IsEdge e X := by
  intro he
  obtain ⟨z, hz, -⟩ := he.exists_mem_strands he.nonempty.some_mem
  rw [h] at hz
  exact hz

/-- Every coloured point of a ribbon graph lies on an edge of its colour. -/
theorem exists_isEdge_of_mem_strands (T : InManifold C o)
    {z : Σ x : M, TangentSpace I x × TangentSpace I x × C} (hz : z ∈ T.strands) :
    ∃ e, z.1 ∈ e ∧ T.IsEdge e z.2.2.2 := by
  obtain rfl | ⟨P, rfl⟩ := T.eq_void_or_exists_graph_eq
  · exact absurd hz (notMem_empty _)
  obtain ⟨ρ, hρ, hc⟩ := P.exists_mem_edge_of_mem_strands hz
  exact ⟨_, hρ, hc ▸ P.isEdge ρ⟩

/-- An edge lies in the set of points of the graph. -/
theorem IsEdge.subset_support {T : InManifold C o} {e : Set M} {X : C} (h : T.IsEdge e X) :
    e ⊆ T.support := by
  intro x hx
  obtain ⟨z, hz, rfl, -⟩ := h.exists_mem_strands hx
  rw [T.support_eq_figure]
  exact Or.inl (mem_image_of_mem _ hz)

/-- An edge is connected. -/
theorem IsEdge.isPreconnected {T : InManifold C o} {e : Set M} {X : C} (h : T.IsEdge e X) :
    IsPreconnected e := by
  obtain ⟨P, ρ, -, rfl, -⟩ := h
  exact (isPreconnected_Icc.image _
      (P.diagram.strand_contDiff ρ).continuous.continuousOn).image _
    (P.continuousOn_chart.mono (P.image_strand_subset_nhd ρ))

/-- **The edges do not depend on the drawing.**  In a Hausdorff manifold the edges of the graph
of a drawing are the images of the cores of the ribbons of that drawing, with their colours:
an edge of another drawing of the graph is connected and covered by these finitely many closed
sets without common points, so it lies in one of them, and conversely. -/
theorem Drawing.isEdge_iff [T2Space M] (P : Drawing C o) {e : Set M} {X : C} :
    P.graph.IsEdge e X ↔ ∃ ρ, P.edge ρ = e ∧ P.diagram.colouring.ribbon ρ = X := by
  refine ⟨fun h => ?_, fun ⟨ρ, he, hc⟩ => he ▸ hc ▸ P.isEdge ρ⟩
  have key : ∀ (Q : Drawing C o) {e : Set M} {X : C}, Q.graph.IsEdge e X →
      ∃ ρ, e ⊆ Q.edge ρ := by
    intro Q e X he
    have hclosed : ∀ ρ, IsClosed (Q.edge ρ) := fun ρ =>
      (((isCompact_Icc.image (Q.diagram.strand_contDiff ρ).continuous).image_of_continuousOn
        (Q.continuousOn_chart.mono (Q.image_strand_subset_nhd ρ)))).isClosed
    have hcover : ∀ x ∈ e, ∃ ρ, x ∈ Q.edge ρ := by
      intro x hx
      obtain ⟨z, hz, rfl, -⟩ := he.exists_mem_strands hx
      obtain ⟨ρ, hρ, -⟩ := Q.exists_mem_edge_of_mem_strands hz
      exact ⟨ρ, hρ⟩
    obtain ⟨x, hx⟩ := he.nonempty
    obtain ⟨ρ, hρ⟩ := hcover x hx
    refine ⟨ρ, ?_⟩
    have hrest : IsClosed (⋃ σ ∈ {σ | σ ≠ ρ}, Q.edge σ) :=
      (Set.toFinite _).isClosed_biUnion fun σ _ => hclosed σ
    refine (isPreconnected_iff_subset_of_disjoint_closed.1 he.isPreconnected _ _ (hclosed ρ)
      hrest ?_ ?_).resolve_right fun h' => ?_
    · intro y hy
      obtain ⟨σ, hσ⟩ := hcover y hy
      by_cases hσρ : σ = ρ
      · exact Or.inl (hσρ ▸ hσ)
      · exact Or.inr (mem_biUnion hσρ hσ)
    · rw [eq_empty_iff_forall_notMem]
      rintro y ⟨-, hy, hy'⟩
      obtain ⟨σ, hσ, hyσ⟩ := mem_iUnion₂.1 hy'
      exact hσ (Q.eq_of_mem_edge hyσ hy)
    · obtain ⟨σ, hσ, hxσ⟩ := mem_iUnion₂.1 (h' hx)
      exact hσ (Q.eq_of_mem_edge hxσ hρ)
  obtain ⟨ρ, hρ⟩ := key P h
  obtain ⟨x, hx⟩ := h.nonempty
  obtain ⟨Q, σ, hQ, rfl, -⟩ := id h
  obtain ⟨σ', hσ'⟩ := key Q (hQ ▸ P.isEdge ρ)
  obtain rfl := Q.eq_of_mem_edge (hσ' (hρ hx)) hx
  exact ⟨ρ, Subset.antisymm hσ' hρ,
    (P.isEdge ρ).colour_eq (Subset.antisymm hσ' hρ ▸ h)⟩

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M']
  [ChartedSpace H' M'] [IsManifold I' ∞ M'] {o' : Manifold.Orientation I' M'}

/-- An orientation-preserving diffeomorphism that carries a ribbon graph onto another one
carries every edge to an edge of the same colour. -/
theorem IsEdge.image {T : InManifold C o} {T' : InManifold C o'} {ψ : M ≃ₘ^∞⟮I, I'⟯ M'}
    (hψ : o.Preserves o' ψ) (hC : T.Carries ψ T') {e : Set M} {X : C} (h : T.IsEdge e X) :
    T'.IsEdge (ψ '' e) X := by
  obtain ⟨P, ρ, rfl, rfl, rfl⟩ := h
  refine ⟨P.mapDiffeomorph ψ hψ, ρ, ?_, (image_image ψ P.chart _).symm, rfl⟩
  rw [P.mapDiffeomorph_graph]
  exact ext_figure (Prod.ext (carries_iff.1 hC).1.symm (carries_iff.1 hC).2.symm)

end RibbonGraphB.InManifold
