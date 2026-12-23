import Canon.Lemmas.WFoam.RelSpan.UnzipEdgeArrow
import Canon.Lemmas.WFoam.RelSpan.UnzipEdgeCap
import Canon.Lemmas.WFoam.RelSpan.UnzipEdgeSame
import Canon.Lemmas.WFoam.RelSpan.UnzipEdgeVertex
import Canon.Lemmas.WFoam.RelSpan.UnzipEdgeWen
import Canon.Lemmas.WFoam.RelSpan.UnzipEdgeWord
import Canon.Lemmas.WFoam.RelSpan.UnzipCapWen

/-!
# The unzip of an edge between two vertices and the relations of arrow diagrams

The unzip of the edge from the stem of a vertex to the stem of another vertex
(`WFoamB.ArrowOp.edgeTerms`), on formal combinations of arrow diagrams, sends every relation of
arrow diagrams on foam skeleta into the linear span of the relations
(`WFoamB.ArrowSpace.opLin_edgeTerms_mem_span_arrowRel`): each form of relation is treated in its
own file, and a relation on a diagram in which the edge cannot be unzipped is returned unchanged.
-/

namespace WFoamB

open Diagram

namespace ArrowSpace

variable (K : Type*) [Field K] (o : Bool)

/-- The unzip of an edge between two vertices sends the relations of arrow diagrams into their
linear span. -/
theorem opLin_edgeTerms_mem_span_arrowRel (v v' : ℕ) {r : Diagram Unit →₀ K}
    (hr : r ∈ ArrowRel K o) :
    opLin K (ArrowOp.edgeTerms v v') r ∈ Submodule.span K (ArrowRel K o) := by
  refine opLin_mem_span_arrowRel_of K o (T := ArrowOp.edgeTerms v v')
    (U := EdgeUnzippable v v')
    (fun a b ha hb h hu => (h.edgeUnzippable_iff ha.1 hb.1 v v').1 hu)
    (fun d h => ArrowOp.edgeTerms_of_not_unzippable h)
    (fun d d' hd hd' h hu => opLin_edgeTerms_same K o v v' hd hd' h hu)
    (fun d σ hd hd' hu => opLin_edgeTerms_rename_mem_span K o σ hd hd' hu)
    (fun d a b hd ha hb hab hu => opLin_edgeTerms_tcTerms_mem_span K o hd ha hb hab hu)
    (fun d a b hd ha hb hab hu => opLin_edgeTerms_fourTTerms_mem_span K o hd ha hb hab hu)
    (fun d a hd ha hu => opLin_edgeTerms_riTerms_mem_span K o hd ha hu)
    (fun d u m hd hu hm hw hU => opLin_edgeTerms_vi K o v v' hd hu hm hw hU)
    (fun d k a hd hk ha hU => opLin_edgeTerms_cp K o v v' hd hk ha hU)
    (fun ho d c hd hc hd' hU => ?frHead)
    (fun ho d hd hd' hU => ?w2)
    (fun ho d k hd hk h hd' _ => ?cw)
    (fun ho d u hd hu h0 h1 h2 hd' hU => ?tv)
    (fun ho d c hd hc hb hU => ?frTail) hr
  case frHead =>
    subst ho
    exact opLin_edgeTerms_swapAdj_under_mem_span K v v' hd hc
  case w2 =>
    subst ho
    exact opLin_edgeTerms_dropWens_mem_span K v v' hd hd'
  case cw =>
    subst ho
    exact opLin_edgeTerms_dropAt_cap_mem_span K v v' hd hk h hd'
  case tv =>
    subst ho
    exact opLin_edgeTerms_dropAt_legs_mem_span K v v' hd hu h0 h1 h2 hd'
  case frTail =>
    subst ho
    exact opLin_edgeTerms_swapAdj_over_mem_span K v v' hd hc hb

end ArrowSpace

end WFoamB
