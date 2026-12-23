import Canon.Lemmas.WFoam.RelSpan.EdgeGlue

/-!
# The unzip of an edge between two vertices and equal diagrams on a skeleton

Two valid arrow diagrams that are equal as diagrams on a skeleton differ by a relation of arrow
diagrams. When the edge between the stems of two vertices can be unzipped in the first, it can
be unzipped in the second, the two edges carry the same word, and the unzip sends both diagrams
to the sums, over the distributions of this word, of the gluings of the two copies into the
rests of the diagrams. The rests are equal as diagrams on a skeleton, hence so are the gluings,
term by term: the unzip sends the difference of the two diagrams into the span of the relations
(`WFoamB.ArrowSpace.opLin_edgeTerms_same`).
-/

namespace WFoamB

open Diagram

namespace ArrowSpace

variable (K : Type*) [Field K]

/-- The unzip of an edge between two vertices sends the difference of two valid diagrams that
are equal as diagrams on a skeleton, in the first of which the edge can be unzipped, into the
span of the relations of arrow diagrams. -/
theorem opLin_edgeTerms_same (o : Bool) (v v' : ℕ) {d d' : Diagram Unit} (hd : d.Valid)
    (hd' : d'.Valid) (h : Same d d') (hU : EdgeUnzippable v v' d) :
    opLin K (ArrowOp.edgeTerms v v') (Finsupp.single d 1 - Finsupp.single d' 1) ∈
      Submodule.span K (ArrowRel K o) := by
  have hU' : EdgeUnzippable v v' d' := (h.parityEq.edgeUnzippable_iff hd.1 hd'.1 v v').1 hU
  obtain ⟨hR, hW⟩ := h.edgeRest hd.1 v
  rw [map_sub, opLin_edgeTerms_single K hd hU, opLin_edgeTerms_single K hd' hU', hW,
    ← ArrowOp.splitSum_sub]
  refine ArrowOp.splitSum_mem fun p hp => ?_
  have hperm := ArrowOp.splitWord_filter_perm hp
  exact single_sub_single_mem_span_of_same K o (valid_edgeGlue hd hU hperm)
    (valid_edgeGlue hd' hU' (by rw [hW]; exact hperm))
    (hR.edgeGlue (EdgeCut.of_edgeUnzippable hd.1 hU) p.1 p.2)

end ArrowSpace

end WFoamB
