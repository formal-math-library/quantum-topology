import Canon.Lemmas.Published5.StringNet.Near
import Canon.Lemmas.Published5.StringNet.StrandPieces

/-!
# A graph near an inner point of an edge

## Main result

* `RefinedNotions.StringNet.agreeNear_strand`: near an inner point of an edge a graph is this edge.
-/

namespace RefinedNotions.StringNet

open CategoryTheory MonoidalCategory Set
open BordismPresentation.StringNet BordismPresentation.StringNets Published5.StringNet
open scoped Manifold

universe s v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [RightRigidCategory C]
  {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))]
  {σ : SurfaceOrientation S} {U : Set S}

/-- **Near an inner point of an edge a graph is this edge.** -/
theorem agreeNear_strand (G : ColouredGraph C σ U) (e : Fin G.numEdges) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) :
    AgreeNear (G.edge e t) G.toGraphData (strands [(G.edge e, G.colour e)]) := by
  have := σ.t2Space
  set K : Set S := range G.vertex ∪ ⋃ e' ∈ {e' | e' ≠ e}, G.edge e' '' Icc 0 1 with hK
  have hcl : IsClosed K := (finite_range _).isClosed.union <|
    (toFinite _).isClosed_biUnion fun e' _ =>
      (isCompact_Icc.image_of_continuousOn (continuousOn_graph_edge G e')).isClosed
  refine .of_agreeOutside hcl ⟨⟨fun e' a ha b hb hab hn => ?_, fun v hv => ?_⟩,
    fun i a ha b hb hab _ => ?_, fun v hv => ?_⟩ ?_
  · obtain rfl : e' = e := by
      by_contra hne
      exact hn a ⟨le_rfl, hab.le⟩ (.inr (mem_biUnion (show e' ∈ {e' | e' ≠ e} from hne)
        (mem_image_of_mem _ ha)))
    exact ⟨⟨0, one_pos⟩, id, rfl, strictMonoOn_id, continuousOn_id,
      fun t ht => ⟨ha.1.trans ht.1, ht.2.trans hb.2⟩, fun t _ => rfl⟩
  · exact (hv (.inl ⟨v, rfl⟩)).elim
  · obtain rfl : i = ⟨0, one_pos⟩ := Subsingleton.elim (α := Fin 1) _ _
    exact ⟨e, id, rfl, strictMonoOn_id, continuousOn_id,
      fun t ht => ⟨ha.1.trans ht.1, ht.2.trans hb.2⟩, fun t _ => rfl⟩
  · obtain ⟨i, b, rfl⟩ := exists_strandEnd _ v
    obtain rfl : i = ⟨0, one_pos⟩ := Subsingleton.elim (α := Fin 1) _ _
    refine (hv (.inl ?_)).elim
    rw [vertex_strandEnd]
    cases b
    · exact ⟨_, (G.edge_one e).symm⟩
    · exact ⟨_, (G.edge_zero e).symm⟩
  · rintro (hx | hx)
    · exact (G.edge_mem e t ht).2 hx
    · obtain ⟨e', he', s, hs, h⟩ := mem_iUnion₂.1 hx
      exact he' (eq_of_edge_eq G ht hs h.symm).1

end RefinedNotions.StringNet
