/-
What is left before the truncation of a step is useful.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.DoubleBandDisc
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.DoubleLeaf
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.KeptCoherent
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.Plated.UsefulOff
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.PurgedRest
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.RecordCases
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.SheetDiscRest

/-!
# The rest of a step is useful

The double of a best surface has a coorientation by which the copies face alike.  In a list over
the groups of a step without a group into the bundle the classes left are coherent for it, as
incoherent classes are leaves, so the sheets at the ends of the bundle have no sheet disc.  So in
both cases of a step what is left before the truncation is useful.

## Main results

* `Pattern.IsDouble.isCoorientation_below`: the coorientation of the double.
* `Pattern.IsDouble.IsStepGroups.isUseful_restrict`: the rest of a step is useful.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Pattern.IsDouble

open Equiv Finset StateCircles

variable {C : PatternedComplex} {P Q : C.Pattern} {s : Point P.count → Bool}
  {h : Q.IsDouble P}

/-- Both copies take the coorientation of the surface. -/
theorem isCoorientation_below (hs : P.IsCoorientation s) :
    Q.IsCoorientation fun q => s (h.below q) where
  flip q := by simp only [h.below_flipPoint, hs.flip]
  arc q := by simp only [h.below_arc, hs.arc]
  glue q hq := by simp only [h.below_gluePoint, hs.glue (h.below q) hq]

open scoped Classical in
/-- **What is left before the truncation of a step is useful.** -/
theorem IsStepGroups.isUseful_restrict (hG : C.IsGoodStage) (hbest : P.IsBestSurface s)
    (hQ : Q.IsNormal) {hV : (C.cut Q).IsProductSet (Q.bundleVerticals Q.parallelGaps)}
    {es rs : List (C.cut Q).CapRecord} (hes : h.IsStepGroups hV es) (hl : IsLeafList hV es rs)
    {D : (C.cut Q).PlateData}
    (hD : D.IsPlateOf ((C.cut Q).keptDarts rs) ((C.cut Q).receivedPlates rs))
    {V : Finset (Fin ((C.cut Q).plated D).size)}
    (hVD : V = (D.verticals (Q.bundleVerticals Q.parallelGaps)
      ((C.cut Q).productDarts (Q.bundleVerticals Q.parallelGaps))).map D.dartNumber.toEmbedding)
    {W : Finset (Fin ((C.cut Q).plated D).size)} (hW : ((C.cut Q).plated D).IsUngluable W)
    (hWspec : ∀ d, d ∈ W ↔ ((C.cut Q).plated D).kind d = .glued ∧
      ¬ (d ∈ ((C.cut Q).plated D).productDarts V ↔
        ((C.cut Q).plated D).glue d ∈ ((C.cut Q).plated D).productDarts V))
    {L : List (Fin (((C.cut Q).plated D).unglue hW).size)}
    (hL : (((C.cut Q).plated D).unglue hW).IsClosedList L)
    (hLspec : ∀ d, d ∈ L ↔ d ∉ ((C.cut Q).plated D).productDarts V) :
    ((((C.cut Q).plated D).unglue hW).restrict L hL).IsUseful := by
  have hinner :=
    h.innerDarts_subset_keptDarts hbest.isLeast.isConnected hl hes.disjoint_innerDarts
  have hsep := hG.separateCaps.cut hG.steady Q
  have hf := hl.collapse.isFitting (hG.steady.cut Q) hsep (marksOnSeams_cut hG.marksOnSeams Q)
    (hG.closedMarks.cut hG.separateCaps hG.steady Q) hV hD
  have hlift := fun (S : (C.cut Q).CollapseSetting D)
      (hS : ∀ k, (S.part k).IsCap (S.out k) (S.lakes k)) (R : ((C.cut Q).plated D).Pattern) =>
    S.exists_lift hS (hG.spherical.cut (P := Q)) (hG.capped.cut Q) (hG.steady.cut Q) hsep hf
      (N := h.innerDarts) (fun d hd => hD.kept_eq ▸ hinner hd) (P := R)
  rcases hes.cases with ⟨hout, hdisc⟩ | ⟨hfront, -⟩
  · have hs := isCoorientation_below (h := h) hbest.coorientation
    suffices hcoh : ∀ y, Q.IsParallelGap y → cutEquiv Q (.seg y) ∈ (C.cut Q).keptDarts rs →
        ¬ Q.IsInwardGap (fun q => s (h.below q)) y ∧
          ¬ Q.IsInwardGap (fun q => !s (h.below q)) y from
      h.isUseful_restrict_of_outside hQ.edge_once hG hbest.isLeast hQ hl hinner hout hdisc
        hes.along hs hcoh hD hVD hW hWspec hlift
        (fun σ hσ _ hσi => h.not_isSheetDisc_of_outside hQ.edge_once hG hQ hl hinner hout hdisc
          hes.along hs hcoh hD hVD hWspec hσ hσi) hL hLspec
    intro y hy hk
    refine hl.not_isInwardGap_of_isDouble h hs
      (fun p => by simp only [h.below_upper, h.below_lower])
      (fun u hu halike x hx hin => h.leafTest_of_isInwardGap hbest hG hV hu halike hx hin)
      hy hk fun r hr o ho hm => ?_
    have hsub := productDarts_bundleVerticals_subset (P := Q)
      (fun z hz => (isParallelGap_of_bundleSetoid hy (mem_filter.1 hz).2)) hm
    exact (hl.receivers r hr).elim (fun hr' => hr' o ho hsub)
      fun hr' => hout r hr'.1 o ho hsub
  · exact h.isUseful_restrict_of_no_frontier hQ.edge_once hG hbest.isLeast hl hinner hfront hD hVD
      hW hWspec hlift hL hLspec

end NormalSurfaces.Knottedness.PatternedComplex.Pattern.IsDouble
