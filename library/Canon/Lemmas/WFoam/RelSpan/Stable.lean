import Canon.Lemmas.WFoam.RelSpan.Juxt
import Canon.Lemmas.WFoam.RelSpan.Rewire
import Canon.Lemmas.WFoam.RelSpan.SwitchDeleteWen
import Canon.Lemmas.WFoam.RelSpan.UnzipDiscRev
import Canon.Lemmas.WFoam.RelSpan.UnzipEdge
import Canon.Lemmas.WFoam.RelSpan.UnzipDisc

/-!
# The span of the relations of arrow diagrams is stable

The subspace by which the formal combinations of arrow diagrams on foam skeleta are divided
(`WFoamB.ArrowSpace.ideal`) is the smallest subspace that contains the relations and is stable
under the operations: the disjoint union with a valid diagram, the action of a wiring diagram
and the auxiliary operations. This file shows that the linear span of the relations is already
stable (`WFoamB.ArrowSpace.stable_span_arrowRel`), so that the subspace is the span of the
relations (`WFoamB.ArrowSpace.ideal_eq_span`).

Each operation sends every relation to a combination of relations: the disjoint unions
(`Canon/Lemmas/WFoam/RelSpan/Juxt.lean`), the wiring diagrams (`Rewire.lean`), the switch of an
edge, the deletion of a long strand and the wenjugation (`SwitchDeleteWen.lean`), and the
unzip, which is an unzip of an edge between two vertices (`UnzipEdge.lean`), of a capped edge
that starts at the vertex (`UnzipDisc.lean`) or of a capped edge that stops at the vertex
(`UnzipDiscRev.lean`).
-/

namespace WFoamB

open Diagram

namespace ArrowSpace

variable (K : Type*) [Field K] (o : Bool)

/-- The unzip at an end sends every relation of arrow diagrams into the span of the
relations. -/
theorem auxLin_unzip_mem_span_arrowRel (ε : End) {r : Diagram Unit →₀ K}
    (hr : r ∈ ArrowRel K o) :
    auxLin K (Sum.inl (Sum.inr (Sum.inl ε))) r ∈ Submodule.span K (ArrowRel K o) :=
  auxLin_unzip_mem_span_arrowRel_of K o
    (fun v v' _ h => opLin_edgeTerms_mem_span_arrowRel K o v v' h)
    (fun v c _ h => opLin_discTerms_mem_span_arrowRel K o v c h)
    (fun v c _ h => opLin_revDiscTerms_mem_span_arrowRel_of K o v c
      (fun ε _ h' => auxLin_switch_mem_span_arrowRel K o ε h')
      (fun _ h' => opLin_discTerms_mem_span_arrowRel K o v c h') h) ε hr

/-- Every auxiliary operation sends every relation of arrow diagrams into the span of the
relations. -/
theorem auxLin_mem_span_arrowRel (i : (End ⊕ End ⊕ End) ⊕ Unit) {r : Diagram Unit →₀ K}
    (hr : r ∈ ArrowRel K o) : auxLin K i r ∈ Submodule.span K (ArrowRel K o) := by
  rcases i with (ε | ε | ε) | ⟨⟩
  · exact auxLin_switch_mem_span_arrowRel K o ε hr
  · exact auxLin_unzip_mem_span_arrowRel K o ε hr
  · exact auxLin_delete_mem_span_arrowRel K o ε hr
  · exact auxLin_wenjugate_mem_span_arrowRel K o hr

/-- The span of the relations of arrow diagrams is stable: the disjoint union with a valid
diagram on either side, the action of a wiring diagram and every auxiliary operation send
every relation to a combination of relations. -/
theorem stable_span_arrowRel : Stable K (Submodule.span K (ArrowRel K o)) :=
  ⟨fun a _ hx => juxtLin_single_mem_span_arrowRel K o a hx,
    fun a _ hx => juxtLin_mem_span_arrowRel_single K o a hx,
    fun _ _ W _ hx =>
      map_mem_span_arrowRel K o (fun _ h => rewireLin_mem_span_arrowRel K o W h) hx,
    fun i _ hx => map_mem_span_arrowRel K o (fun _ h => auxLin_mem_span_arrowRel K o i h) hx⟩

/-- The subspace of the relations of arrow diagrams is the span of the relations: closing the
relations under the operations adds nothing. -/
theorem ideal_eq_span : ideal K o = Submodule.span K (ArrowRel K o) :=
  le_antisymm (sInf_le ⟨Submodule.subset_span, stable_span_arrowRel K o⟩)
    (Submodule.span_le.2 (subset_ideal K o))

end ArrowSpace

end WFoamB
