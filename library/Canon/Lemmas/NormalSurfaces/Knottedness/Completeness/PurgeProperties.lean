/-
What a purge along a leaf list keeps, lowers and adds.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.PieceGrowth.LeafList
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.PurgedStage
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.RecordCases
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.SizeBound
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.Strict.RankBound
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.Strict.StepFall

/-!
# A purge along a leaf list

The purge of the cut along the double of a least surface by given groups and the leaves of the
bundle gives a good stage when usefulness passes through plating and ungluing, and it
adds no more pieces than one step allows when the given groups are those of a step, which hold the
end lakes and are received along arcs.  Its measure in units of the bound on the gain by the
pieces falls, as the surface has non-zero class.  So a bounded stage goes to a bounded one of
smaller measure.

## Main definitions

* `PatternedComplex.hierarchyMeasure`: the measure of the steps.

## Main results

* `PatternedComplex.IsBoundedStage.of_isLeafList`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Pattern

variable {C C' : PatternedComplex} {m : Polynomial ℕ} {b : ℕ}

/-- The measure of the steps along a hierarchy whose start has potential at most `b`. -/
noncomputable def hierarchyMeasure (b : ℕ) (C : PatternedComplex) : ℕ :=
  C.stepMeasure (rankUnit.eval b)

open scoped Classical in
/-- **A purge along a leaf list keeps bounded stages bounded and lowers the measure**, for the
groups of a step, given the usefulness of what is left. -/
theorem IsBoundedStage.of_isLeafList (h : C.IsBoundedStage (hierarchyMeasure b) m b)
    {P Q : C.Pattern} (hd : Q.IsDouble P) {s : Point P.count → Bool} (hP : P.IsBestSurface s)
    (hQ : Q.IsNormal)
    {hV : (C.cut Q).IsProductSet (Q.bundleVerticals Q.parallelGaps)}
    {es rs : List (C.cut Q).CapRecord} (hl : IsLeafList (P := Q) hV es rs)
    (hpurge : (C.cut Q).IsPurgedBy (Q.bundleVerticals Q.parallelGaps) rs C')
    (hes : hd.IsStepGroups hV es)
    (hrest : ∀ (D : (C.cut Q).PlateData) (W : Finset (Fin ((C.cut Q).plated D).size))
        (hW : ((C.cut Q).plated D).IsUngluable W)
        (L : List (Fin (((C.cut Q).plated D).unglue hW).size))
        (hL : (((C.cut Q).plated D).unglue hW).IsClosedList L),
      let P' := (C.cut Q).productDarts (Q.bundleVerticals Q.parallelGaps)
      let V' := (D.verticals (Q.bundleVerticals Q.parallelGaps) P').map D.dartNumber.toEmbedding
      D.IsPlateOf ((C.cut Q).keptDarts rs) ((C.cut Q).receivedPlates rs) →
      (∀ d, d ∈ W ↔ ((C.cut Q).plated D).kind d = .glued ∧
        ¬ (d ∈ ((C.cut Q).plated D).productDarts V' ↔
            ((C.cut Q).plated D).glue d ∈ ((C.cut Q).plated D).productDarts V')) →
      (∀ d, d ∈ L ↔ d ∉ ((C.cut Q).plated D).productDarts V') →
      (C.cut Q).IsUsefulOff hd.innerDarts →
        ((((C.cut Q).plated D).unglue hW).restrict L hL).IsUseful) :
    C'.IsBoundedStage (hierarchyMeasure b) m b ∧
      hierarchyMeasure b C' < hierarchyMeasure b C :=
  have hgood := hd.isGoodStage_of_isPurgedBy h.good hP.isLeast hpurge hrest
  have hlt : hierarchyMeasure b C' < hierarchyMeasure b C :=
    hl.stepMeasure_lt hd hP.coorientation hP.not_isNull h.good hQ h.weight_le hpurge hes.endLake
      hes.along hgood.steady h.potential_le
  ⟨h.of_isPurgedBy hQ hpurge hgood hlt fun _ hb =>
    hl.hasBoundedPieces_succ h.good hQ h.weight_le hb h.potential_le hpurge hes.endLake hes.along,
    hlt⟩

end NormalSurfaces.Knottedness.PatternedComplex
