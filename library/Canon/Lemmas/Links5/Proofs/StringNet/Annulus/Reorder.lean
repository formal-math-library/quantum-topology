/-
Topological string nets whose boundary points are listed in another order.
-/
import Canon.Lemmas.Links5.Proofs.StringNet.NullWithLegs

/-!
# Boundary points in another order

The boundary points of topological string nets are listed. Nothing depends on their order.

## Main results

* `Links5.StringNet.exists_reorder`: the graphs are the same.
* `Links5.StringNet.exists_reorderEquiv`: the string-net spaces are isomorphic.
-/

open CategoryTheory MonoidalCategory Set

noncomputable section

namespace Links5.StringNet

open BordismPresentation.StringNets (occursOutside_of_reparam AgreeOutside.trans)
open Canon.StringNet (BoundaryValue GraphData ColouredGraph Space toSpace relationSubspace)

universe w s v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {S : Type s}
  {B B' : BoundaryValue S C}

/-- The data of a graph with its boundary points numbered anew. -/
@[reducible]
def reorderData (e : Fin B.size ≃ Fin B'.size) (G : GraphData B) : GraphData B' where
  numVertices := G.numVertices
  numEdges := G.numEdges
  vertex := G.vertex
  edge := G.edge
  source := G.source
  target j := (G.target j).map id e
  colour := G.colour
  halfEdges := G.halfEdges
  vertexColour := G.vertexColour

variable [TopologicalSpace S] {o : Canon.SurfaceOrientation S} {R : Set S}

/-- A graph with its boundary points numbered anew. -/
def reorder (e : Fin B.size ≃ Fin B'.size) (hp : ∀ i, B'.point (e i) = B.point i)
    (hc : ∀ i, B'.colour (e i) = B.colour i) (G : ColouredGraph o R B) : ColouredGraph o R B' :=
  have hr : range B'.point = range B.point := by
    rw [← e.surjective.range_comp]
    exact congrArg range (funext hp)
  have ht : ∀ j b, (G.target j).map id e = .inr (e b) ↔ G.target j = .inr b := fun j b => by
    cases G.target j <;> simp
  { reorderData e G.toGraphData with
    vertex_injective := G.vertex_injective
    continuousOn_edge := G.continuousOn_edge
    edge_zero := G.edge_zero
    edge_one := fun j => by
      refine (G.edge_one j).trans ?_
      change _ = Sum.elim G.vertex B'.point ((G.target j).map id e)
      cases G.target j <;> simp [hp]
    edge_injOn := G.edge_injOn
    edge_mem := hr ▸ G.edge_mem
    edge_disjoint := G.edge_disjoint
    existsUnique_leg := fun b => by
      obtain ⟨b, rfl⟩ := e.surjective b
      simpa only [ht] using G.existsUnique_leg b
    leg_colour := fun j b h => by
      obtain ⟨b, rfl⟩ := e.surjective b
      exact (G.leg_colour j b ((ht j b).1 h)).trans (hc b).symm
    nodup_halfEdges := G.nodup_halfEdges
    mem_halfEdges := fun v a => by
      refine (G.mem_halfEdges v a).trans ?_
      change _ ↔ cond a.2 (G.source a.1 = v) ((G.target a.1).map id e = .inl v)
      cases G.target a.1 <;> simp
    star := fun v => by
      obtain ⟨h, hh, hv, hN⟩ := G.star v
      exact ⟨h, hr ▸ hh, hv, hN.segment, hN.edge_mem, hN.vertex, hN.vertex_mem⟩ }

variable [Preadditive C]

omit [TopologicalSpace S] in
/-- With vertices at the boundary points it is the same graph. -/
theorem occursOutside_reorder (e : Fin B.size ≃ Fin B'.size) (hp : ∀ i, B'.point (e i) = B.point i)
    (G : GraphData B) : (closeData G).OccursOutside (closeData (reorderData e G)) ∅ := by
  refine occursOutside_of_reparam _ _ _
    (Fin.addCases (Fin.castAdd _) fun b => Fin.natAdd _ (e b)) id (fun _ => id) (fun _ => rfl)
    (fun j => ⟨strictMonoOn_id, continuousOn_id, rfl, rfl, fun _ _ => rfl⟩) fun v => ?_
  induction v using Fin.addCases with
  | left v =>
    have hv := (closeData_halfEdges_left G v).trans
      (closeData_halfEdges_left (reorderData e G) v).symm
    rw [Fin.addCases_left]
    refine ⟨(Fin.append_left _ _ v).trans (Fin.append_left _ _ v).symm,
      hv.symm.trans (List.map_id _).symm,
      congrArg (List.map fun a : Fin G.numEdges × Bool => (G.colour a.1, a.2)) hv, ?_⟩
    simp only [closeData, Fin.addCases_left, Category.assoc, eqToHom_trans]
  | right b =>
    have hb := (closeData_halfEdges_right G b).trans ((congrArg (List.map fun j => (j, false))
      (List.filter_congr fun j _ => decide_eq_decide.2 (by
        change _ ↔ (G.target j).map id e = .inr (e b)
        cases G.target j <;> simp))).trans (closeData_halfEdges_right (reorderData e G) (e b)).symm)
    rw [Fin.addCases_right]
    refine ⟨(Fin.append_right _ _ _).trans ((hp b).trans (Fin.append_right _ _ b).symm),
      hb.symm.trans (List.map_id _).symm,
      congrArg (List.map fun a : Fin G.numEdges × Bool => (G.colour a.1, a.2)) hb, ?_⟩
    simp only [closeData, Fin.addCases_right, Limits.zero_comp]

/-- With vertices at the boundary points it is the same graph. -/
theorem agreeOutside_reorder (e : Fin B.size ≃ Fin B'.size) (hp : ∀ i, B'.point (e i) = B.point i)
    (hc : ∀ i, B'.colour (e i) = B.colour i) (G : ColouredGraph o R B) :
    (closeData G.toGraphData).AgreeOutside (closeData (reorder e hp hc G).toGraphData) ∅ := by
  refine ⟨occursOutside_reorder e hp G.toGraphData, ?_⟩
  have := occursOutside_reorder e.symm (fun j => by rw [← hp, e.apply_symm_apply])
    (reorderData e G.toGraphData)
  have ht : ∀ x : Fin G.numVertices ⊕ Fin B.size, (x.map id e).map id e.symm = x := fun x => by
    cases x <;> simp
  have he : reorderData e.symm (reorderData e G.toGraphData) = G.toGraphData :=
    congrArg (fun t => { G.toGraphData with target := t }) (funext fun j => ht (G.target j))
  exact he ▸ this

section Space

variable [PivotalCategoryB C] (k : Type w) [Field k] [Linear k C]

attribute [local instance] PivotalCategoryB.toOther

/-- The classes of the graphs with their boundary points numbered anew. -/
theorem exists_reorderMap (e : Fin B.size ≃ Fin B'.size) (hp : ∀ i, B'.point (e i) = B.point i)
    (hc : ∀ i, B'.colour (e i) = B.colour i) :
    ∃ f : Space k o R B →ₗ[k] Space k o R B', ∀ G G',
      (closeData G.toGraphData).AgreeOutside (closeData G'.toGraphData) ∅ →
        f (toSpace k o R B G) = toSpace k o R B' G' := by
  have hr : range B'.point = range B.point := by
    rw [← e.surjective.range_comp]
    exact congrArg range (funext hp)
  refine ⟨Submodule.mapQ _ _ (Finsupp.lmapDomain k k (reorder e hp hc))
    (Submodule.span_le.2 fun c hcc => ?_), fun G G' h => ?_⟩
  · rcases hcc with ⟨n, x, G, L, h, N, hd, ha, hv, rfl⟩ | ⟨G, G', ⟨p, γ, hp', hγ, h0, ht, h1⟩, rfl⟩
    · refine Submodule.subset_span (.inl ⟨n, x, fun i => reorder e hp hc (G i), L, h, N,
        fun i => ⟨hr ▸ (hd i).1, (hd i).2.segment, (hd i).2.edge_mem, (hd i).2.vertex,
          (hd i).2.vertex_mem⟩, ha, hv, ?_⟩)
      simp [map_sum, Finsupp.lmapDomain_apply]
    · exact Submodule.subset_span (.inr ⟨reorder e hp hc G, reorder e hp hc G',
        ⟨p, γ, hp', hγ, h0, fun t ht' => let ⟨H, hH⟩ := ht t ht'
          ⟨reorder e hp hc H, congrArg (reorderData e) hH⟩, congrArg (reorderData e) h1⟩,
        by simp [map_sub, Finsupp.lmapDomain_apply]⟩)
  · refine (congrArg (Submodule.Quotient.mk (p := relationSubspace k o R B'))
      Finsupp.mapDomain_single).trans (toSpace_eq_of_close (AgreeOutside.trans ?_ h))
    exact ⟨(agreeOutside_reorder e hp hc G).2, (agreeOutside_reorder e hp hc G).1⟩

end Space

variable (h : ∀ i, ∃ j, B'.point j = B.point i ∧ B'.colour j = B.colour i)
  (h' : ∀ j, ∃ i, B'.point j = B.point i ∧ B'.colour j = B.colour i)

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] [TopologicalSpace S]
  [Preadditive C] in
include h h' in
/-- Boundary values with the same coloured points are equal up to the order of the points. -/
theorem exists_equiv_size : ∃ e : Fin B.size ≃ Fin B'.size,
    (∀ i, B'.point (e i) = B.point i) ∧ ∀ i, B'.colour (e i) = B.colour i := by
  choose f hf using h
  choose g hg using h'
  exact ⟨⟨f, g, fun i => B.point_injective ((hg _).1.symm.trans (hf i).1), fun j =>
    B'.point_injective ((hf _).1.trans (hg j).1.symm)⟩, fun i => (hf i).1, fun i => (hf i).2⟩

include h h' in
/-- **Boundary values with the same coloured points** have the same graphs. -/
theorem exists_reorder (G : ColouredGraph o R B) : ∃ G' : ColouredGraph o R B',
    (closeData G.toGraphData).AgreeOutside (closeData G'.toGraphData) ∅ :=
  let ⟨e, hp, hc⟩ := exists_equiv_size h h'
  ⟨reorder e hp hc G, agreeOutside_reorder e hp hc G⟩

variable [PivotalCategoryB C] (k : Type w) [Field k] [Linear k C]

attribute [local instance] PivotalCategoryB.toOther

include h h' in
/-- **Boundary values with the same coloured points** have the same string nets. -/
theorem exists_reorderEquiv : ∃ e : Space k o R B ≃ₗ[k] Space k o R B', ∀ G G',
    (closeData G.toGraphData).AgreeOutside (closeData G'.toGraphData) ∅ →
      e (toSpace k o R B G) = toSpace k o R B' G' := by
  obtain ⟨e, hp, hc⟩ := exists_equiv_size h h'
  have hp' : ∀ j, B.point (e.symm j) = B'.point j := fun j => by rw [← hp, e.apply_symm_apply]
  have hc' : ∀ j, B.colour (e.symm j) = B'.colour j := fun j => by rw [← hc, e.apply_symm_apply]
  obtain ⟨f, hf⟩ := exists_reorderMap k (o := o) (R := R) e hp hc
  obtain ⟨g, hg⟩ := exists_reorderMap k (o := o) (R := R) e.symm hp' hc'
  refine ⟨.ofLinearMap f g ?_ ?_, hf⟩ <;>
    refine Submodule.linearMap_qext _ (Finsupp.lhom_ext' fun G => LinearMap.ext_ring ?_)
  · have ha := agreeOutside_reorder e.symm hp' hc' G
    exact (congrArg f (hg G _ ha)).trans (hf _ G ⟨ha.2, ha.1⟩)
  · have ha := agreeOutside_reorder e hp hc G
    exact (congrArg g (hf G _ ha)).trans (hg _ G ⟨ha.2, ha.1⟩)

end Links5.StringNet

end
