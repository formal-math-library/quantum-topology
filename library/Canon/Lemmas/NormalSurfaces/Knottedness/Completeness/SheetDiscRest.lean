/-
No sheet disc in the plated cut of a purge along a double.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.Plated.Shape
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.PurgedRest
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.SheetDiscBand

/-!
# Sheets of a purge along a double

When no group of a purge along a double is collapsed into the bundle, band discs run parallel and
the classes left are coherent, the plated cut has no sheet disc in the sheets at the ends of the
bundle.

## Main results

* `PatternedComplex.Pattern.IsDouble.not_isSheetDisc_of_outside`.

This file contains auxiliary lemmas only.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Pattern.IsDouble

open Equiv Finset StateCircles

variable {C : PatternedComplex} {P Q : C.Pattern}

open scoped Classical in
/-- **The plated cut of a purge along a double has no sheet disc**, when no group is collapsed into
the bundle, band discs run parallel and the classes left are coherent. -/
theorem not_isSheetDisc_of_outside (h : Q.IsDouble P)
    (hedge : ∀ d, ∀ i j : Fin (Q.count d), Q.SameCurve ⟨d, i⟩ ⟨d, j⟩ → i = j)
    (hG : C.IsGoodStage) (hQ : Q.IsNormal) {es rs : List (C.cut Q).CapRecord}
    (hl : IsLeafList (isBundleClosed_parallelGaps.isProductSet hedge) es rs)
    (hinner : h.innerDarts ⊆ (C.cut Q).keptDarts rs)
    (hout : ∀ r ∈ es, ∀ o ∈ r.out,
      (C.cut Q).glue o ∉ (C.cut Q).productDarts (Q.bundleVerticals Q.parallelGaps))
    (hdisc : ∀ u, Q.IsCoorientation u → ∀ A, Q.IsBandDisc u A →
      ∀ q, A q → Q.HasParallelAbove u q)
    (harc : ∀ r ∈ es, ∀ o ∈ r.out,
      (C.cut Q).glue o ∉ (C.cut Q).productDarts (Q.bundleVerticals Q.parallelGaps) →
      ∃ q, cutEquiv Q (.along q) = o ∨
        cutEquiv Q (.along q) = (C.cut Q).next ((C.cut Q).next o))
    {t : Point Q.count → Bool} (ht : Q.IsCoorientation t)
    (hcoh : ∀ y, Q.IsParallelGap y → cutEquiv Q (.seg y) ∈ (C.cut Q).keptDarts rs →
      ¬ Q.IsInwardGap t y ∧ ¬ Q.IsInwardGap (fun p => !t p) y)
    {D : (C.cut Q).PlateData}
    (hD : D.IsPlateOf ((C.cut Q).keptDarts rs) ((C.cut Q).receivedPlates rs))
    {V : Finset (Fin ((C.cut Q).plated D).size)}
    (hV : V = (D.verticals (Q.bundleVerticals Q.parallelGaps)
      ((C.cut Q).productDarts (Q.bundleVerticals Q.parallelGaps))).map D.dartNumber.toEmbedding)
    {W : Finset (Fin ((C.cut Q).plated D).size)}
    (hW : ∀ d, d ∈ W ↔ ((C.cut Q).plated D).kind d = .glued ∧
      ¬ (d ∈ ((C.cut Q).plated D).productDarts V ↔
        ((C.cut Q).plated D).glue d ∈ ((C.cut Q).plated D).productDarts V))
    {σ : Bool → Finset (Fin ((C.cut Q).plated D).size)}
    (hσ : ((C.cut Q).plated D).IsSheetedEnds V σ)
    (hσt : ∀ b u, D.dartNumber u ∈ σ b → InSheet t D u b)
    (b : Bool) (A : Finset (Fin ((C.cut Q).plated D).size)) :
    ¬ ((C.cut Q).plated D).IsSheetDisc V W (σ b) A := by
  obtain ⟨S, hS, -⟩ := h.exists_innerSetting hedge hG hl hinner hD
  obtain ⟨R, -⟩ := S.exists_refinements hS
  have hst := hG.steady.cut Q
  have hcap := hG.capped.cut Q
  have hsep := hG.separateCaps.cut hG.steady Q
  have hV' := (isBundleClosed_parallelGaps (P := Q)).isProductSet hedge
  have hf := hl.collapse.isFitting hst hsep (marksOnSeams_cut hG.marksOnSeams Q)
    (hG.closedMarks.cut hG.separateCaps hG.steady Q) hV' hD
  subst hV
  exact not_isSheetDisc_plated hD
    (fun r hr => (hl.receivers r hr).elim id fun hr' => hout r hr'.1) hV' hQ ht hG.steady hsep
    (hst.hasRegularVertices hcap)
    ((hf.hasSteadyBridges_plated hst).hasRegularVertices (PlateData.isVertexCapped_plated hcap))
    hdisc hcoh (fun _ _ he => hl.exists_along_of_side hD harc he) R hσ hσt hW b A

end NormalSurfaces.Knottedness.PatternedComplex.Pattern.IsDouble
