import Canon.Lemmas.Links3.Proofs.VirtualTangle.SingleCrossing
import Canon.Other.Proofs.Lemmas.Knot.Tangle.KinkCodes
import Canon.Published3.VirtualTangle.Strand

/-!
# The codes of a strand and of a kink

The code `Canon.VirtualTangleDiagram.oneStrand` of a strand without crossings and the codes
`Canon.VirtualTangleDiagram.kink` of an upward strand that crosses itself once are codes of the
official diagrams `Published3.OrientedVirtualTangleDiagram.strand` and
`Published3.OrientedVirtualTangleDiagram.kink`.
-/

namespace Published3.Links.VirtualTangleCode

/-- **The strand.** The record of the code of one strand is the official strand without crossings,
in the same direction. -/
theorem ofOrientedCode_oneStrand (up : Bool) :
    ofOrientedCode (Canon.VirtualTangleDiagram.oneStrand up) =
      OrientedVirtualTangleDiagram.strand up := by
  refine orientedRecord_ext (n := 0) ?_ rfl (funext fun c => c.elim0) ?_
  · funext x
    rcases x with i | ⟨c, -⟩
    · fin_cases i <;> rfl
    · exact c.elim0
  · funext x
    rcases x with i | ⟨c, -⟩
    · fin_cases i <;> rfl
    · exact c.elim0

/-- **The kinks.** The code of an upward strand with a positive curl is a code of the official
positive kink that passes first over and then under itself, and the one with a negative curl is a
code of the official negative kink that passes first under and then over itself. -/
theorem isIso_ofOrientedCode_kink (positive : Bool) :
    (ofOrientedCode (Canon.VirtualTangleDiagram.kink positive)).IsIso
      (OrientedVirtualTangleDiagram.kink positive positive) := by
  cases positive
  · refine ⟨rfl, Equiv.refl (Fin 1), fun _ => 0, ?_, fun c => rfl, ?_⟩
    all_goals
      rintro (i | ⟨c, i⟩)
      · fin_cases i <;> rfl
      · fin_cases c
        fin_cases i <;> rfl
  · refine ⟨rfl, Equiv.refl (Fin 1), fun _ => 1, ?_, fun c => rfl, ?_⟩
    all_goals
      rintro (i | ⟨c, i⟩)
      · fin_cases i <;> rfl
      · fin_cases c
        fin_cases i <;> rfl

end Published3.Links.VirtualTangleCode
