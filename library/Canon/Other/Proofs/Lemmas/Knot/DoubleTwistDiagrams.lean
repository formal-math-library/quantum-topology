import Canon.Other.Proofs.Knot.Families.TwoBridge
import Canon.Other.Proofs.Lemmas.Knot.DiagramExamples
import Canon.Other.Proofs.Lemmas.Knot.PlatExamples

/-!
# The smallest double twist diagrams

`J(2, -1)` and `J(-2, 1)` are the two trefoils, `J(2, -2)` is the figure eight, and `J(2, -3)`
and `J(-2, 3)` are the two five crossing codes of `5₂`.

## Main results

* `Canon.doubleTwistDiagram_two_neg_one`
* `Canon.doubleTwistDiagram_neg_two_one`
* `Canon.doubleTwistDiagram_two_neg_two`
* `Canon.fiveTwo_isIso_doubleTwistDiagram`
* `Canon.fiveTwo_mirror_isIso_doubleTwistDiagram`
-/

noncomputable section

namespace Canon

/-- `J(2, -1)` is the positive trefoil. -/
theorem doubleTwistDiagram_two_neg_one :
    (doubleTwistDiagram 2 (-1)).IsIso LinkDiagram.trefoil.toUnorientedDiagram :=
  ⟨by decide +kernel, Equiv.refl (Fin 3), fun _ => false, by decide +kernel⟩

/-- `J(-2, 1)` is the negative trefoil. -/
theorem doubleTwistDiagram_neg_two_one :
    (doubleTwistDiagram (-2) 1).IsIso LinkDiagram.trefoil.mirror.toUnorientedDiagram :=
  ⟨by decide +kernel, Equiv.refl (Fin 3), fun c => decide ((c : ℕ) ≠ 0), by decide +kernel⟩

/-- The renumbering of crossings between `J(2, -2)` and the figure eight. -/
private def eightEquiv : Fin 4 ≃ Fin 4 where
  toFun := ![2, 0, 1, 3]
  invFun := ![1, 2, 0, 3]
  left_inv := by decide
  right_inv := by decide

/-- `J(2, -2)` is the figure eight. -/
theorem doubleTwistDiagram_two_neg_two :
    (doubleTwistDiagram 2 (-2)).IsIso LinkDiagram.figureEight.toUnorientedDiagram :=
  ⟨by decide +kernel, eightEquiv, ![true, false, false, true], by decide +kernel⟩

/-- `J(2, -3)` is the five crossing plat code. -/
theorem fiveTwo_isIso_doubleTwistDiagram :
    LinkDiagram.fiveTwo.toUnorientedDiagram.IsIso (doubleTwistDiagram 2 (-3)) :=
  ⟨by decide +kernel, Equiv.refl (Fin 5), fun c : Fin 5 => decide (c = 1), by decide +kernel⟩

/-- `J(-2, 3)` is the mirrored five crossing plat code. -/
theorem fiveTwo_mirror_isIso_doubleTwistDiagram :
    LinkDiagram.fiveTwo.mirror.toUnorientedDiagram.IsIso (doubleTwistDiagram (-2) 3) :=
  ⟨by decide +kernel, Equiv.refl (Fin 5), fun c : Fin 5 => ![false, true, false, true, true] c,
    by decide +kernel⟩

end Canon

end
