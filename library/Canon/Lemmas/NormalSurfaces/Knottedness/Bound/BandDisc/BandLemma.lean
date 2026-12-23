/-
The band disc lemma for best surfaces.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Bound.BandDisc.FrontierGaps
import Canon.Lemmas.NormalSurfaces.Knottedness.Bound.BandDisc.Plain
import Canon.Lemmas.NormalSurfaces.Knottedness.Bound.BandDisc.InwardLemma
import Canon.Lemmas.NormalSurfaces.Knottedness.Bound.BandDisc.CoherentAbove

/-!
# The band disc lemma

In a best surface of a good stage a band disc has a parallel above all its curves, or every point
outside it has one of its own sign.

## Main results

* `PatternedComplex.Pattern.IsBestSurface.hasParallelAbove_or_of_isBandDisc`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Pattern

variable {C : PatternedComplex} {P : C.Pattern} {s : Point P.count → Bool}
  {A : Point P.count → Prop}

/-- **The band disc lemma.** -/
theorem IsBestSurface.hasParallelAbove_or_of_isBandDisc (hP : P.IsBestSurface s)
    (hG : C.IsGoodStage) (h : P.IsBandDisc s A) :
    (∀ p, A p → P.HasParallelAbove s p) ∨
      ∀ p, ¬ A p → P.HasParallelAbove s p ∧ s (P.upperMate s p) = s p :=
  (h.isCutBandDisc.inward_or_coherent hP.coorientation).elim
    (fun hin => Or.inl fun _ hp => hP.hasParallelAbove_of_inward hG h.isCutBandDisc hin hp)
    (hP.hasParallelAbove_or_of_coherent hG h.isCutBandDisc)

end NormalSurfaces.Knottedness.PatternedComplex.Pattern
