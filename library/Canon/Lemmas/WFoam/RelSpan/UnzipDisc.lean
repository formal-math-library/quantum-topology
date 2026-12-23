import Canon.Lemmas.WFoam.RelSpan.UnzipDiscVertex
import Canon.Lemmas.WFoam.RelSpan.UnzipDiscArrow
import Canon.Lemmas.WFoam.RelSpan.UnzipDiscCap
import Canon.Lemmas.WFoam.RelSpan.UnzipDiscWen
import Canon.Lemmas.WFoam.RelSpan.UnzipDiscDrop
import Canon.Lemmas.WFoam.RelSpan.UnzipCapWen

/-!
# The unzip of a capped edge and the relations of arrow diagrams

The unzip of the capped edge that starts at the stem of a vertex
(`WFoamB.ArrowOp.discTerms`), on formal combinations of arrow diagrams, sends every relation
of arrow diagrams on foam skeleta into the linear span of the relations
(`WFoamB.ArrowSpace.opLin_discTerms_mem_span_arrowRel`): each form of relation is treated in
its own file, and a relation on a diagram in which the edge cannot be unzipped is returned
unchanged.
-/

namespace WFoamB

open Diagram

namespace ArrowSpace

variable (K : Type*) [Field K] (o : Bool)

/-- The unzip of a capped edge sends every relation of arrow diagrams into the span of the
relations. -/
theorem opLin_discTerms_mem_span_arrowRel (v c : ℕ) {r : Diagram Unit →₀ K}
    (hr : r ∈ ArrowRel K o) :
    opLin K (ArrowOp.discTerms v c) r ∈ Submodule.span K (ArrowRel K o) := by
  refine opLin_mem_span_arrowRel_of K o (U := DiscUnzippable v c)
    (fun a b ha hb h => (h.discUnzippable_iff ha.1 hb.1 v c).1)
    (fun d h => ArrowOp.discTerms_of_not_unzippable h)
    (fun d d' hd hd' h _ => opLin_discTerms_same_mem_span K o v c hd hd' h)
    (fun d f hd hd' _ => opLin_discTerms_rename_mem_span K o v c f hd hd')
    (fun d a b hd ha hb hab _ => opLin_discTerms_tcTerms_mem_span K o v c hd ha hb hab)
    (fun d a b hd ha hb hab _ => opLin_discTerms_fourTTerms_mem_span K o v c hd ha hb hab)
    (fun d a hd ha _ => opLin_discTerms_riTerms_mem_span K o v c hd ha)
    (fun d u m hd hu hm hw hD => opLin_discTerms_viTerms_mem_span K o v c hd hu hm hw hD)
    (fun d k a hd hk ha hD => opLin_discTerms_cp K o v c hd hk ha hD)
    ?_ ?_ ?_ ?_ ?_ hr
  · rintro rfl d a hd ha _ _
    exact opLin_discTerms_swapAdj_under_mem_span K v c hd ha
  · rintro rfl d hd hd' _
    exact opLin_discTerms_dropWens_mem_span K v c hd hd'
  · rintro rfl d k hd hk h hd' _
    exact opLin_discTerms_dropAt_cap_mem_span K v c hd hk h hd'
  · rintro rfl d u hd hu h0 h1 h2 hd' _
    exact opLin_discTerms_dropAt_legs_mem_span K v c hd hu h0 h1 h2 hd'
  · rintro rfl d a hd ha hb _
    exact opLin_discTerms_swapAdj_over_mem_span K v c hd ha hb

end ArrowSpace

end WFoamB
