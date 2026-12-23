/-
The height shift of an oriented code and the negative crossings of an oriented tangle diagram.
-/
import Canon.Lemmas.BarNatan.CodeRecord
import Canon.Lemmas.Khovanov.AnnularPlanarEquiv

/-!
# Height shifts and negative crossings

`KhovanovB.heightShift` is the shift of the homological degrees of an oriented link diagram given
by its code.  This file shows that it is minus the number of negative crossings,
`BarNatan.OrientedTangleDiagram.numNegative`, of the same diagram given as an oriented tangle
diagram without ends.  The height shift is thus the case without ends of the number of negative
crossings, up to sign, and every oriented code is such a case.

## Main results

* `SharedLemmas.heightShift_toCode`: the height shift of the code of a tangle diagram without ends.
* `SharedLemmas.exists_toCode_eq_and_heightShift_eq`: the same, starting from the code.
-/

namespace SharedLemmas

open BarNatan OrientedTangleDiagram

/-- The crossings of an oriented tangle diagram without ends have the same signs as in the code of
the diagram. -/
theorem sign_toCode (T : OrientedTangleDiagram []) : T.toCode.1.sign T.toCode.2 = T.sign := by
  funext c
  have h : T.toCode.1.oddOver c = T.oddOver c := Bool.true_beq _
  unfold Diagram.PD.sign
  rw [h]
  rfl

/-- **The height shift of a link diagram is minus its number of negative crossings**, the diagram
being given as an oriented tangle diagram without ends. -/
theorem heightShift_toCode (T : OrientedTangleDiagram []) :
    KhovanovB.heightShift T.toCode.1 T.toCode.2 = -(T.numNegative : ℤ) :=
  congrArg (fun f : Fin T.numCrossings → ℤ => -((Finset.univ.filter fun c => f c = -1).card : ℤ))
    (sign_toCode T)

/-- Every oriented code `D`, the directions of its free curves aside, is the code of an oriented
tangle diagram `T` without ends, and the height shift of `D` is minus the number of negative
crossings of `T`. -/
theorem exists_toCode_eq_and_heightShift_eq (D : Diagram.PD) (o : D.Orientation) :
    ∃ T : OrientedTangleDiagram [],
      T.toCode = ⟨D, o.out, o.out_edge, o.out_opp, fun _ => false⟩ ∧
        KhovanovB.heightShift D o = -(T.numNegative : ℤ) := by
  obtain ⟨T, hT⟩ := exists_toCode_eq D o
  refine ⟨T, hT, ?_⟩
  rw [← heightShift_toCode, hT]
  rfl

end SharedLemmas
