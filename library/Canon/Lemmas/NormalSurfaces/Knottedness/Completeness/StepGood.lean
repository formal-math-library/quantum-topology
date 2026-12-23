/-
A short step that keeps stages bounded and lowers their measure.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.PurgeProperties
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.StepExists

/-!
# A bounded step

A bounded stage that fails the final test has a step by a short vector to a bounded stage of
smaller measure, when the groups of a step and purge data for them exist and what such a purge
leaves is useful.

## Main results

* `PatternedComplex.IsBoundedStage.exists_short_step`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Pattern
open Polynomial (eval)

variable {C : PatternedComplex} {m : Polynomial ℕ} {b : ℕ}

open scoped Classical in
/-- **A bounded step**: given the groups of a step, purge data for them and the usefulness of what
is left, a bounded stage that fails the test has a short step to a bounded one of smaller
measure. -/
theorem IsBoundedStage.exists_short_step (h : C.IsBoundedStage (hierarchyMeasure b) m b)
    (hgroups : ∀ (P Q : C.Pattern) s, P.IsBestSurface s → ∀ hd : Q.IsDouble P, ∀ hQ : Q.IsNormal,
      ∃ es, hd.IsStepGroups (isBundleClosed_parallelGaps.isProductSet hQ.edge_once) es)
    (htable : ∀ (P Q : C.Pattern) s, P.IsBestSurface s → ∀ hd : Q.IsDouble P, ∀ hQ : Q.IsNormal,
      ∀ es, hd.IsStepGroups (isBundleClosed_parallelGaps.isProductSet hQ.edge_once) es →
      ∃ rs, IsLeafList (isBundleClosed_parallelGaps.isProductSet hQ.edge_once) es rs ∧
        hd.innerDarts ⊆ (C.cut Q).keptDarts rs ∧
        ∀ cm, Q.IsCompressedBy cm → ∃ p C',
          (C.cut Q).IsPurgedBy (Q.bundleVerticals Q.parallelGaps) rs C' ∧
          cm.purgeTable p = some C'.table ∧
          (∀ a, (∃ r ∈ p, a ∈ r.node ∨ a ∈ r.out) → ∃ e, Q.cutCode e = a) ∧
          (writePurgeData p).length ≤ 12 * cm.coreCodes.length)
    (hrest : ∀ (P Q : C.Pattern) s, P.IsBestSurface s → ∀ hd : Q.IsDouble P, ∀ hQ : Q.IsNormal,
      ∀ es rs, hd.IsStepGroups (isBundleClosed_parallelGaps.isProductSet hQ.edge_once) es →
      IsLeafList (isBundleClosed_parallelGaps.isProductSet hQ.edge_once) es rs →
      hd.innerDarts ⊆ (C.cut Q).keptDarts rs →
      ∀ (D : (C.cut Q).PlateData) (W : Finset (Fin ((C.cut Q).plated D).size))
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
        ((((C.cut Q).plated D).unglue hW).restrict L hL).IsUseful)
    (hfail : ¬ C.PassesEndTest) :
    ∃ v C', v.length ≤ stepBound.eval C.size ∧ (∀ x ∈ v, x < 2 ^ stepBound.eval C.size) ∧
      stepTable C.table v = some C'.table ∧ C'.IsBoundedStage (hierarchyMeasure b) m b ∧
      hierarchyMeasure b C' < hierarchyMeasure b C :=
  h.good.exists_short_step
    (Good := fun C' => C'.IsBoundedStage (hierarchyMeasure b) m b ∧
      hierarchyMeasure b C' < hierarchyMeasure b C) (fun P Q s hP hd hQ cm hcm => by
      obtain ⟨es, hes⟩ := hgroups P Q s hP hd hQ
      obtain ⟨rs, hl, hi, hdata⟩ := htable P Q s hP hd hQ es hes
      obtain ⟨p, C', hp, htab, hcode, hlen⟩ := hdata cm hcm
      exact ⟨p, C', htab, hcode, hlen,
        h.of_isLeafList hd hP hQ hl hp hes (hrest P Q s hP hd hQ es rs hes hl hi)⟩) hfail

end NormalSurfaces.Knottedness.PatternedComplex
