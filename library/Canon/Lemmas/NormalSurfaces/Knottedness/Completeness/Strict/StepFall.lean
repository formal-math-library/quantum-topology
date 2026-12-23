/-
The measure falls in each step.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.PieceGrowth.Receivers
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.SizeBound
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.Strict.KeptPieces
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.Strict.PurgePairs
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.Strict.RankBound

/-!
# The fall of the measure in a step

The purge of the cut along the double of a surface of non-zero class lowers the potential, or the
pairs of bridges, or the ranks of the pieces.  The unit exceeds what the ranks gain in a step, so it
lowers the measure.

## Main results

* `Pattern.IsLeafList.stepMeasure_lt`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Pattern

open Equiv

variable {C C' : PatternedComplex}

open scoped Classical in
/-- **The measure falls in a step**: along the double of a surface of non-zero class, for groups
holding the end lakes and received along arcs. -/
theorem IsLeafList.stepMeasure_lt {S P : C.Pattern} (hd : P.IsDouble S)
    {s : Point S.count → Bool} (hs : S.IsCoorientation s) (hnull : ¬ C.IsNull (S.signedCount s))
    {hV : (C.cut P).IsProductSet (P.bundleVerticals P.parallelGaps)}
    {es rs : List (C.cut P).CapRecord} (hl : IsLeafList hV es rs) (hG : C.IsGoodStage)
    (hP : P.IsNormal) (hw : ∀ d, C.IsCore d → weight (cellDarts d) ≤ 120)
    (hpurge : (C.cut P).IsPurgedBy (P.bundleVerticals P.parallelGaps) rs C')
    (hend : ∀ e, P.IsEndLake e → cutEquiv P (.seg ⟨e, 0⟩) ∉ (C.cut P).keptDarts es)
    (harc : ∀ r ∈ es, ∀ o ∈ r.out,
      (C.cut P).glue o ∉ (C.cut P).productDarts (P.bundleVerticals P.parallelGaps) →
      ∃ q, cutEquiv P (.along q) = o ∨
        cutEquiv P (.along q) = (C.cut P).next ((C.cut P).next o))
    (hsteady' : C'.HasSteadyBridges) {b : ℕ} (hμ : C.stagePotential ≤ b) :
    C'.stepMeasure (rankUnit.eval b) < C.stepMeasure (rankUnit.eval b) := by
  have hbound := hl.pieceRanks_lt hG hP hw hμ hpurge hend harc
  have hend' : ∀ e, P.IsEndLake e → cutEquiv P (.seg ⟨e, 0⟩) ∉ (C.cut P).keptDarts rs := by
    intro e he hk
    refine hend e he ?_
    simp only [keptDarts, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    exact fun r hr => hk r (hl.subset hr)
  have hX : ∀ d, (C.cut P).IsCore d → weight (cellDarts d) ≤ 120 := fun d hd => by
    obtain ⟨u, rfl⟩ := (cutEquiv P).surjective d
    have hu := hw _ (hP.isCore_origin hG.spherical hG.capped hG.bridgeless hd)
    exact (hP.weight_cut_le hG.spherical hG.capped hG.bridgeless hu).trans hu
  have hsph := hG.spherical.cut (P := P)
  obtain ⟨hw', hpurged, -⟩ := hpurge.stagePotential_le_and hsph hX
  have hcut := (hP.isDescent_origin hG.spherical hG.capped hG.bridgeless hw).stagePotential_le_and.1
  rcases (hpurged.trans hcut).lt_or_eq with hlt | heq
  · exact stepMeasure_lt_of_stagePotential_lt hw' hlt hbound
  have heqX : C'.stagePotential = (C.cut P).stagePotential := by omega
  have hK : P.KeepsPotential :=
    ⟨hP, hG.spherical, hG.capped, hG.bridgeless, hw, heqX.symm.trans heq⟩
  have hpairs := hpurge.bridgePairs_le hsph
  rcases (hpairs.trans hK.bridgePairs_cut_le).lt_or_eq with hlt | hp
  · exact stepMeasure_lt_of_bridgePairs_lt heq hlt hbound
  obtain ⟨φ, hφ⟩ := hpurge.exists_rankedOrigins hsph (hG.steady.cut P)
    (hG.separateCaps.cut hG.steady P) (marksOnSeams_cut hG.marksOnSeams P)
    (hG.closedMarks.cut hG.separateCaps hG.steady P)
  have hrecv := hP.receivers_of_isLeafList hG.spherical hG.capped hG.bridgeless hG.steady hl hend'
    harc
  have hfall := hφ.pieceRanks_lt hd hs hnull hrecv hK hG.steady hsteady' hG.separateCaps
    hl.collapse hend' heqX (le_antisymm hK.bridgePairs_cut_le (hp ▸ hpairs))
  simp only [stepMeasure, heq, hp]
  omega

end NormalSurfaces.Knottedness.PatternedComplex.Pattern
