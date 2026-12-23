/-
The layer record of a best surface.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.ConnectedStep
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.GroupTest
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.LayerChoice
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.LayerExclusive
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.LayerTest
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.RimCap.Cap
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.RimCap.Record
import Canon.Lemmas.NormalSurfaces.Knottedness.CutUseful.Main

/-!
# The layer record of a best surface

When a band disc of a best surface has a point not parallel above, there is a layer: a band disc
outside which the surface runs parallel above with one sign and which has no parallel gap above
its frontier.  The cells over this disc are the group of a layer record, whose chain is the rim of
the disc.

## Main results

* `Pattern.IsBestSurface.exists_layerRecord`: the layer and its record.
* `Pattern.IsBestSurface.exists_layerRecord_hasUsefulReceivers`: with the test of its receivers.

This file contains auxiliary lemmas only.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Pattern

open Equiv StateCircles

variable {C : PatternedComplex} {P : C.Pattern} {s t : Point P.count → Bool}
  {A : Point P.count → Prop}

/-- **A band disc of a best surface with a point not parallel above gives a layer record.** -/
theorem IsBestSurface.exists_layerRecord (hbest : P.IsBestSurface s) (hG : C.IsGoodStage)
    (ht : P.IsCoorientation t) (hA : P.IsBandDisc t A)
    (hp : ∃ p, A p ∧ ¬ P.HasParallelAbove t p) :
    ∃ B, ∃ h : P.IsBallRim t B,
      (∀ p, ¬ B p → P.HasParallelAbove t p ∧ t (P.upperMate t p) = t p) ∧
      ∃ r, P.IsLayerRecord r ∧ P.IsRimRecord t B r ∧
        h.opened.IsOuterChain r.out (decide ((r.lakes : ℕ) = 0)) ∧
        P.innerMarks B ≤ (r.lakes : ℕ) - 1 := by
  have hconn := hbest.isLeast.isConnected
  have hbt : P.IsBestSurface t := by
    rcases hbest.coorientation.eq_or_eq_not ht hconn with e | e <;> subst e
    exacts [hbest, hbest.not]
  obtain ⟨B, hB, hball, -, hout, hlayer, hrim⟩ := hbest.exists_layer hG ht hA hp
  have hu := hbest.isLeast.isUseful_cut hG
  have hlake := hbest.isLeast.exists_lake_eqvGen hG
  obtain ⟨r, hr, hchain, hmarks⟩ :=
    hball.exists_rimRecord hG hu hlake (hball.exists_isCap hG hu hlake)
  exact ⟨B, hball, hout, r, hr.isLayerRecord hlayer hrim hG hbest.isNormal hconn hbt.not_isNull
    (fun hV _ hy hins => hB.leafTest_of_upperGap_mem hbt hG hrim hy hins hV), hr, hchain, hmarks⟩

open scoped Classical in
/-- **The classes that receive the ball over a layer pass the test in the double**, and the ball is
the group of a layer record. -/
theorem IsBestSurface.exists_layerRecord_hasUsefulReceivers {Q : C.Pattern}
    (hbest : P.IsBestSurface s) (hG : C.IsGoodStage) (hd : Q.IsDouble P) (hQ : Q.IsNormal)
    (t : Point P.count → Bool) (ht : P.IsCoorientation t) (A : Point P.count → Prop)
    (hA : P.IsBandDisc t A) (hp : ∃ p, A p ∧ ¬ P.HasParallelAbove t p) :
    ∃ r, P.IsLayerRecord r ∧ ∀ rs,
      IsLeafList (isBundleClosed_parallelGaps.isProductSet hQ.edge_once)
        [r.mapDarts hd.dartMap] rs → Q.HasUsefulReceivers [r.mapDarts hd.dartMap] rs := by
  obtain ⟨B, h, hout, r, hrec, hr, hchain, hmarks⟩ := hbest.exists_layerRecord hG ht hA hp
  refine ⟨r, hrec, fun rs hl => hl.hasUsefulReceivers
    fun D e hnum hR honly W hW hWspec x hx hxk hx' => ?_⟩
  refine hd.isUsefulBase_restComponent hG hbest.isLeast h hout hr hchain hmarks hQ.edge_once hR
    hnum (fun i a ha hm => ?_) hW hWspec hx hxk ?_
  · obtain ⟨o', ho', hoa⟩ := honly i a ha hm
    obtain ⟨o, ho, rfl⟩ := List.mem_map.1 ho'
    exact ⟨o, ho, hoa⟩
  · obtain ⟨o', ho', hm⟩ := hx'
    obtain ⟨o, ho, rfl⟩ := List.mem_map.1 ho'
    exact ⟨o, ho, hm⟩

end NormalSurfaces.Knottedness.PatternedComplex.Pattern
