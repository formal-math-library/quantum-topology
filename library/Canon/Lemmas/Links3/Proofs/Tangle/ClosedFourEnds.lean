import Canon.Lemmas.Links2.Proofs.Montesinos.TangleWord
import Canon.Lemmas.Links3.Proofs.Tangle.FourEndClosure
import Canon.Lemmas.Links3.Proofs.Tangle.SlicedCode
import Canon.Lemmas.Links3.Proofs.TwoBridge.Closure

/-!
# The closures of a tangle in its pictures

A picture of a tangle with two pairs of ends is a word of slices that reaches these four ends, in
the order NW, NE, SE, SW. Its numerator is drawn by two maxima on top of the picture, and its
denominator is the numerator of the tangle turned by 90 degrees.

## Main results

* `isIso_numerator_toPD`: two maxima on top of a picture draw the numerator.
* `isIso_denominator_numerator_quarterTurn`: the denominator is the numerator of the quarter turn.
-/

namespace Published3.Links.ClosedFourEnds

open Canon Canon.UnorientedWord UnorientedVirtualTangleDiagram Diagram Diagram.Sliced

/-- **Two maxima on top of a picture draw the numerator**: when slices `A` draw a tangle, one
maximum from the end NW to the end NE and one from SE to SW, without further crossings, close them
up to slices whose code is that of the numerator. -/
theorem isIso_numerator_toPD {T : TangleB.PD 2 2} {A : List UnorientedSlice}
    (hA : DrawsTangle T.toUnoriented A) : (numerator T).toUnoriented.IsIso
      (toPD (UnorientedRows.rows (A ++ [⟨0, .cap, 2⟩, ⟨0, .cap, 0⟩]))).toUnoriented := by
  obtain ⟨d, hd⟩ := exists_lift (isPath_closeWord hA.1)
  have h := SlicedCode.isIso_linkDiagram_rows d
  rw [hd] at h
  exact (isIso_numeratorClosure_toUnoriented (isIso_refl _)).symm.trans
    ((hA.isIso_linkDiagram d hd).trans h)

/-- **The denominator of a tangle is the numerator of its quarter turn.** -/
theorem isIso_denominator_numerator_quarterTurn (T : TangleB.PD 2 2) :
    (denominator T).toUnoriented.IsIso
      (numerator (Published2.ConwayTangle.quarterTurn T)).toUnoriented := by
  have h := isIso_numeratorClosure_toUnoriented (isIso_refl
    (Published2.ConwayTangle.quarterTurn T).toUnoriented)
  rw [Published2.Links.TangleWord.toUnoriented_quarterTurn] at h
  exact (isIso_denominatorClosure_toUnoriented (isIso_refl _)).symm.trans
    ((TwoBridge.isIso_denominatorClosure _).trans h)

end Published3.Links.ClosedFourEnds
