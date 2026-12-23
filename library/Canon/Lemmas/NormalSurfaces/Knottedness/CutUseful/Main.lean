/-
Cutting along a least surface keeps a stage useful.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.CutUseful.CaseCrossing
import Canon.Lemmas.NormalSurfaces.Knottedness.CutUseful.CaseInside
import Canon.Lemmas.NormalSurfaces.Knottedness.CutUseful.HalfBound
import Canon.Lemmas.NormalSurfaces.Knottedness.CutUseful.HalfLakes
import Canon.Lemmas.NormalSurfaces.Knottedness.CutUseful.SideChoice
import Canon.Lemmas.NormalSurfaces.Knottedness.Invariance.Cut

/-!
# The cut along a least surface is useful

A disc of the cut that avoids the new lakes has a trivial side by usefulness. Otherwise it meets
the new lakes of one side only, with no or two crossings there. The compression of that side
along it has a light half, which is a trivial side of the disc itself or, beside the old lakes,
one with a trivial side of a lighter disc.

## Main results

* `PatternedComplex.Pattern.IsLeastSurface.isUseful_cut`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Pattern.IsLeastSurface

variable {C : PatternedComplex} {P : C.Pattern}

/-- **The complex cut along a least surface is useful.** -/
theorem isUseful_cut (h : P.IsLeastSurface) (hG : C.IsGoodStage) : (C.cut P).IsUseful := by
  classical
  intro D hD hcr
  obtain ⟨s, hs, hn⟩ := h.1
  have hconn := h.isConnected
  rcases hD.isOnSegments_or_exists_sheetSide hs hG.steady hcr with hseg | ⟨b, hoff, hcase⟩
  · obtain ⟨col, hcol, -⟩ := hG.exists_trivialSide_cut hs hconn hn hseg hD hcr
    exact ⟨col, hcol⟩
  have hb := hG.steady.cut P
  have hsep := hG.separateCaps.cut hG.steady P
  have hS := hs.isLakeSheet_sheetLakes (b := b)
  have hv := hs.hasSheetVertices_sheetLakes (b := b)
  have hmeet : ∃ d ∈ P.sheetLakes s b, D.count d ≠ 0 := by
    rcases hcase with ⟨hin, -⟩ | ⟨-, hsum⟩
    · obtain ⟨-, -, q, hq⟩ := id hD
      exact ⟨q.1, hin q hq, fun e => (Fin.cast e q.2).elim0⟩
    · obtain ⟨d, hd, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hsum.trans_ne two_ne_zero)
      exact ⟨d, (Finset.mem_filter.1 hd).1, hne⟩
  obtain ⟨M, hM, hkey, -⟩ := h.exists_lightHalf hG hs hn hD hcr hoff hmeet
  rcases hcase with ⟨hin, hzero⟩ | ⟨-, hsum⟩
  · refine hM.hasTrivialBoundary_of_forall_mem hS hb hsep hD hin hv ?_
    rw [hzero] at hkey
    simpa using hkey
  · exact hM.hasTrivialBoundary_of_meets hS hb hsep
      (hG.closedMarks.cut hG.separateCaps hG.steady P) hv hD hcr hsum hkey
      fun Q hQd hQc hQ => hM.exists_trivialSide_of_count_le hS.pushable hoff hG hs hconn hn hQd
        hQc hQ

end NormalSurfaces.Knottedness.PatternedComplex.Pattern.IsLeastSurface
