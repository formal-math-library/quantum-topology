/-
The surgery at a component of inward gaps of a best surface costs more.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Bound.GapDiscs
import Canon.Lemmas.NormalSurfaces.Knottedness.Bound.Surgery.Face
import Canon.Lemmas.NormalSurfaces.Knottedness.Bound.BandDisc.InwardLemma

/-!
# Components of inward gaps of a best surface

A best surface is best for the opposite coorientation too.  If the surgery at one of its components
of inward gaps saved nothing, a negative component of the folded surface would have a band disc
with inward frontier whose curves do not all have a parallel above, against the band disc lemma.
So the surgery costs more.

## Main results

* `PatternedComplex.Pattern.IsBestSurface.not`.
* `PatternedComplex.Pattern.IsBestSurface.lt_gapEuler`: the surgery costs more.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Pattern

variable {C : PatternedComplex} {P : C.Pattern} {s : Point P.count → Bool}

/-- A best surface is best for the opposite coorientation. -/
theorem IsBestSurface.not (h : P.IsBestSurface s) : P.IsBestSurface fun p => !s p where
  isLeast := h.isLeast
  coorientation := h.coorientation.not
  not_isNull e := h.not_isNull (by
    rw [signedCount_not] at e
    simpa using e.neg)
  isNormal := h.isNormal
  pairSquares_le := h.pairSquares_le

/-- **The surgery at a component of inward gaps of a best surface costs more.** -/
theorem IsBestSurface.lt_gapEuler (h : P.IsBestSurface s) (hG : C.IsGoodStage)
    {x₀ : Place P.count} (hs : P.IsCoorientation s) (hx₀ : P.IsInwardGap s x₀) :
    2 * ((lakeSegmentCount hs hx₀ : ℤ) - lakeStripCount hs hx₀) + markedSegmentCount hs hx₀ <
      4 * gapEuler hs hx₀ := by
  by_contra hle
  obtain ⟨A, I, hA, hin, hnot⟩ :=
    IsBestSurface.exists_isCutBandDisc hs hx₀ h hG (not_lt.1 hle)
  exact hnot fun p hp => h.hasParallelAbove_of_inward hG hA hin hp

end NormalSurfaces.Knottedness.PatternedComplex.Pattern
