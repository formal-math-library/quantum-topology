/-
The pieces of a framed state in the cells of a banded graph.
-/
import Canon.Lemmas.Skein.StripGraph.StateClass

/-!
# The pieces of a state in a cell

In a strip a framed state is a family of disjoint arcs, one between each pair of points that the
diagram of the edge pairs; in a disc a family of disjoint arcs between points of different half
edges, paired by an involution.

## Main results

* `Skein.StripGraph.isArc_strip_piece`, `Skein.StripGraph.exists_disc_pieces`: the arcs.
* `Skein.StripGraph.exists_mem_strip_piece`: they fill the state in the strip.
-/

open scoped Manifold ContDiff
open Set Metric

noncomputable section

namespace Skein.StripGraph

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  {nV nE : ℕ} {G : StripGraph F nV nE} {colour : Fin nE → ℕ}
  {D : ∀ e, TemperleyLiebB.Diagram (colour e) (colour e)} {C : Set F}

/-- A piece of a framed state in a cell is an arc between its two marked points. -/
theorem isArc_piece [IsManifold (𝓡 2) ∞ F] [T2Space F] (hC : G.IsState colour D C)
    {L : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (F × ℝ)} (hL : (L : Set (F × ℝ)) = C ×ˢ Icc (-1 : ℝ) 1)
    (c : Fin nV ⊕ Fin nE) {x a b : F} (hne : a ≠ b)
    (hcomp : connectedComponentIn
        (C ∩ c.elim G.disc fun e => G.strip e '' (Icc 0 1 ×ˢ Icc (-1) 1)) x ∩
          c.elim (G.vertexPoints colour) (fun e => range (G.diagramPoint colour e)) = {a, b}) :
    Jordan.IsArc (connectedComponentIn
      (C ∩ c.elim G.disc fun e => G.strip e '' (Icc 0 1 ×ˢ Icc (-1) 1)) x) a b := by
  obtain ⟨n, γ, hγ, hγp, hγi, hγC⟩ := exists_loops_of_framedLink hL
  have hclosed : ∀ k : Fin nV ⊕ Fin nE,
      IsClosed (k.elim G.disc fun e => G.strip e '' (Icc 0 1 ×ˢ Icc (-1) 1)) := by
    rintro (w | e)
    · obtain ⟨h⟩ := G.disc_homeomorph w
      have : CompactSpace (G.disc w) := h.symm.compactSpace
      exact (isCompact_iff_compactSpace.2 this).isClosed
    · exact ((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn
        (G.contMDiffOn_strip e).continuousOn).isClosed
  exact isArc_component_of_cells (k := c) hγ hγp hγi hγC hclosed finite_marked
    (subset_iUnion_cells_of_isState hC) (marked_subset_of_isState hC)
    (inter_cells_subset_of_isState hC) (fun k p hp => exists_other_cell k hp)
    (exists_pair_of_isState hC) hne hcomp

/-- In a strip the piece at a marked point is an arc to the point that the diagram pairs with
it. -/
theorem isArc_strip_piece [IsManifold (𝓡 2) ∞ F] [T2Space F] (hC : G.IsState colour D C)
    {L : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (F × ℝ)} (hL : (L : Set (F × ℝ)) = C ×ˢ Icc (-1 : ℝ) 1)
    (e : Fin nE) (z : Fin (colour e) ⊕ Fin (colour e)) :
    connectedComponentIn (C ∩ G.strip e '' (Icc 0 1 ×ˢ Icc (-1) 1)) (G.diagramPoint colour e z) ∩
        range (G.diagramPoint colour e) =
      {G.diagramPoint colour e z, G.diagramPoint colour e ((D e).1 z)} ∧
    Jordan.IsArc
      (connectedComponentIn (C ∩ G.strip e '' (Icc 0 1 ×ˢ Icc (-1) 1))
        (G.diagramPoint colour e z))
      (G.diagramPoint colour e z) (G.diagramPoint colour e ((D e).1 z)) :=
  ⟨component_inter_eq_pair hC e z, isArc_piece hC hL (Sum.inr e)
    (fun h => (D e).2.2.1 z (G.diagramPoint_injective colour e h).symm)
    (component_inter_eq_pair hC e z)⟩

/-- Every point of a state in a strip is on the piece of a marked point. -/
theorem exists_mem_strip_piece (hC : G.IsState colour D C) (e : Fin nE) {x : F}
    (hx : x ∈ C ∩ G.strip e '' (Icc 0 1 ×ˢ Icc (-1) 1)) :
    ∃ z, x ∈ connectedComponentIn (C ∩ G.strip e '' (Icc 0 1 ×ˢ Icc (-1) 1))
      (G.diagramPoint colour e z) := by
  obtain ⟨z, hz⟩ := hC.2.2.1 e x hx
  have h : G.diagramPoint colour e z ∈
      connectedComponentIn (C ∩ G.strip e '' (Icc 0 1 ×ˢ Icc (-1) 1)) x ∩
        range (G.diagramPoint colour e) := hz.symm ▸ mem_insert _ _
  refine ⟨z, ?_⟩
  rw [← connectedComponentIn_eq h.1]
  exact mem_connectedComponentIn hx

/-- In a disc the pieces are arcs that pair the points of different half edges. -/
theorem exists_disc_pieces [IsManifold (𝓡 2) ∞ F] [T2Space F] (hC : G.IsState colour D C)
    {L : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (F × ℝ)} (hL : (L : Set (F × ℝ)) = C ×ˢ Icc (-1 : ℝ) 1)
    (v : Fin nV) :
    ∃ f : (Σ h : G.halfEdges v, Fin (colour h.1.1)) → Σ h : G.halfEdges v, Fin (colour h.1.1),
      (∀ i, f (f i) = i) ∧ (∀ i, (f i).1 ≠ i.1) ∧
      (∀ i, connectedComponentIn (C ∩ G.disc v) (G.endPoint colour i.1.1.1 i.1.1.2 i.2) ∩
          G.vertexPoints colour v =
        {G.endPoint colour i.1.1.1 i.1.1.2 i.2,
          G.endPoint colour (f i).1.1.1 (f i).1.1.2 (f i).2} ∧
        Jordan.IsArc
          (connectedComponentIn (C ∩ G.disc v) (G.endPoint colour i.1.1.1 i.1.1.2 i.2))
          (G.endPoint colour i.1.1.1 i.1.1.2 i.2)
          (G.endPoint colour (f i).1.1.1 (f i).1.1.2 (f i).2)) ∧
      ∀ x ∈ C ∩ G.disc v, ∃ i : Σ h : G.halfEdges v, Fin (colour h.1.1),
        x ∈ connectedComponentIn (C ∩ G.disc v) (G.endPoint colour i.1.1.1 i.1.1.2 i.2) := by
  obtain ⟨φ, hφ, hinj, him, hd⟩ := G.exists_disc_param v
  obtain ⟨u, hu, hkinj, -⟩ := G.exists_vertex_key colour hφ hinj him hd
  obtain ⟨f, hff, hf1, hf2, -⟩ := exists_partner hC hL hφ hinj him.superset
    (G.norm_endPoint_eq_one colour him hd) hu (fun _ => rfl) hkinj
  refine ⟨f, hff, hf1, fun i => ⟨hf2 i, isArc_piece hC hL (Sum.inl v) (fun he => ?_) (hf2 i)⟩,
    fun x hx => ?_⟩
  · exact hf1 i (Subtype.ext ((G.endPoint_eq_iff colour).1 he).1).symm
  · obtain ⟨h, hh, h', -, -, k, k', hk⟩ := hC.2.2.2 v x hx
    have hm : G.endPoint colour h.1 h.2 k ∈
        connectedComponentIn (C ∩ G.disc v) x ∩ G.vertexPoints colour v :=
      hk.symm ▸ mem_insert _ _
    refine ⟨⟨⟨h, hh⟩, k⟩, ?_⟩
    rw [← connectedComponentIn_eq hm.1]
    exact mem_connectedComponentIn hx

end Skein.StripGraph
