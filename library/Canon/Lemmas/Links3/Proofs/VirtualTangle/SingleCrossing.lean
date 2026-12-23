import Canon.Lemmas.Links3.Proofs.VirtualTangle.Oriented
import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.FilledHole
import Canon.Published3.VirtualTangle.Crossing

/-!
# The code of a single crossing

The code `Canon.crossingTangle` of a positive or negative crossing in a disc, with its four ends
numbered as the slots of the crossing, is the official diagram
`Published3.OrientedVirtualTangleDiagram.crossing` whose numbering begins where the lower strand
comes in.
-/

namespace Published3.Links.VirtualTangleCode

open BarNatan

/-- Two records with the same number of crossings are equal if their arcs, closed curves, upper
strands and directions are equal. -/
theorem orientedRecord_ext {k n : ℕ} {A A' : ArcDiagram (Fin n) (fun _ => 4) k}
    {o o' : Fin n → Bool} {s s' : ArcEnd (Fin n) (fun _ => 4) k → Bool} {h₁ h₂ h₃ h₄}
    (hp : A.pair = A'.pair) (hl : A.loops = A'.loops) (ho : o = o') (hs : s = s') :
    (⟨⟨n, A, o⟩, s, h₁, h₂⟩ : OrientedVirtualTangleDiagram k) = ⟨⟨n, A', o'⟩, s', h₃, h₄⟩ := by
  obtain ⟨p, _, _, l⟩ := A
  obtain ⟨p', _, _, l'⟩ := A'
  obtain rfl : p = p' := hp
  obtain rfl : l = l' := hl
  subst ho hs
  rfl

/-- **The single crossing.** The record of the code of one crossing is the official tangle diagram
with a single crossing of the same sign, the lower strand coming in at the first end. -/
theorem ofOrientedCode_crossingTangle (positive : Bool) :
    ofOrientedCode (Canon.crossingTangle positive) =
      OrientedVirtualTangleDiagram.crossing positive 0 := by
  refine orientedRecord_ext (n := 1) ?_ rfl rfl ?_
  · funext x
    rcases x with i | ⟨c, i⟩
    · fin_cases i <;> rfl
    · fin_cases c
      fin_cases i <;> rfl
  · funext x
    rcases x with i | ⟨c, i⟩
    · cases positive <;> fin_cases i <;> rfl
    · fin_cases c
      cases positive <;> fin_cases i <;> rfl

end Published3.Links.VirtualTangleCode
