/-
Kauffman brackets of cables of the standard small diagrams.
-/
import Canon.Diagram.Cable
import Canon.Diagram.Witnesses.Standard
import Canon.LinkPoly.KauffmanBracket
import Canon.Lemmas.Diagram.StateTable
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum.Basic
import Mathlib.Tactic.Ring

/-!
# Kauffman brackets of cables of the standard small diagrams

The Kauffman brackets of the cables with one copy of every component of the diagrams of the
unknot with one crossing, of the Hopf link and of the two trefoils, of the cables with two copies
of the two diagrams of the unknot with one crossing, and of cables of the Hopf link diagram with
different numbers of copies of its two components.  The state sums are computed by the kernel
from the coefficient lists of `Canon.Lemmas.Diagram.StateTable`.  The file also records the
writhes and the numbers of components of these diagrams.

## Main results

* `LinkPoly.CableWitness.kauffmanBracket_kink_cable_two`: the two parallel copies of the circle
  with one positive curl, which make a full twist, have bracket `A ^ 12 + A ^ 8 + A ^ 4 + 1`.
* `LinkPoly.CableWitness.kauffmanBracket_hopf_cable_two_one`: two copies of one component of the
  Hopf link diagram and one copy of the other.
-/

namespace LinkPoly

namespace CableWitness

open Diagram LaurentPolynomial Diagram.StateTable

set_option maxRecDepth 100000

/-! ### Writhes and numbers of components -/

/-- The writhes of the standard oriented diagrams: `1` and `-1` for the two diagrams of the unknot
with one crossing, `2` and `-2` for the two orientations of the Hopf link diagram, `-3` and `3`
for the left-handed and the right-handed trefoil. -/
theorem writhe_values :
    Example.kink.writhe Example.kinkOrientation = 1 ∧
      Example.kinkNeg.writhe Example.kinkNegOrientation = -1 ∧
      Example.hopf.writhe Example.hopfOrientation = 2 ∧
      Example.hopf.writhe Example.hopfOrientationNeg = -2 ∧
      Example.trefoilLeft.writhe Example.trefoilLeftOrientation = -3 ∧
      Example.trefoilRight.writhe Example.trefoilRightOrientation = 3 := by
  decide

/-- The numbers of components of the standard diagrams: one for the diagrams of knots, two for
the Hopf link. -/
theorem card_component_values :
    Fintype.card Example.kink.Component = 1 ∧ Fintype.card Example.kinkNeg.Component = 1 ∧
      Fintype.card Example.hopf.Component = 2 ∧ Fintype.card Example.trefoilLeft.Component = 1 ∧
      Fintype.card Example.trefoilRight.Component = 1 := by
  decide

/-! ### Cables with one copy of every component -/

/-- The circle with one positive curl: `-A ^ 3` times the bracket of a circle. -/
theorem kauffmanBracket_kink_cable_one :
    kauffmanBracket (Example.kink.cable fun _ => 1) = -T 3 * (-T 2 - T (-2)) := by
  have hl : (Example.kink.cable fun _ => 1).bracketCoeffs =
      [0, 0, 0, 1, 0, 1] := by
    decide +kernel
  refine (PD.sum_bracket_laurent _ (by decide +kernel) (m := -5) (by decide +kernel) hl).trans ?_
  simp only [laurentOfList, neg_mul, mul_sub, mul_neg, ← T_add]
  norm_num
  ring

/-- The circle with one negative curl: `-A ^ (-3)` times the bracket of a circle. -/
theorem kauffmanBracket_kinkNeg_cable_one :
    kauffmanBracket (Example.kinkNeg.cable fun _ => 1) = -T (-3) * (-T 2 - T (-2)) := by
  have hl : (Example.kinkNeg.cable fun _ => 1).bracketCoeffs =
      [1, 0, 1, 0, 0, 0] := by
    decide +kernel
  refine (PD.sum_bracket_laurent _ (by decide +kernel) (m := -5) (by decide +kernel) hl).trans ?_
  simp only [laurentOfList, neg_mul, mul_sub, mul_neg, ← T_add]
  norm_num
  ring

/-- The Hopf link diagram: `δ * (-A ^ 4 - A ^ (-4))`. -/
theorem kauffmanBracket_hopf_cable_one :
    kauffmanBracket (Example.hopf.cable fun _ => 1) = (-T 2 - T (-2)) * (-T 4 - T (-4)) := by
  have hl : (Example.hopf.cable fun _ => 1).bracketCoeffs =
      [0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0] := by
    decide +kernel
  refine (PD.sum_bracket_laurent _ (by decide +kernel) (m := -10) (by decide +kernel) hl).trans ?_
  simp only [laurentOfList, mul_sub, sub_mul, neg_mul, mul_neg, ← T_add]
  norm_num
  ring

/-- The left-handed trefoil: `δ * (A ^ 7 - A ^ 3 - A ^ (-5))`. -/
theorem kauffmanBracket_trefoilLeft_cable_one :
    kauffmanBracket (Example.trefoilLeft.cable fun _ => 1) =
      (-T 2 - T (-2)) * (T 7 - T 3 - T (-5)) := by
  have hl : (Example.trefoilLeft.cable fun _ => 1).bracketCoeffs =
      [0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, -1, 0, 0, 0] := by
    decide +kernel
  refine (PD.sum_bracket_laurent _ (by decide +kernel) (m := -15) (by decide +kernel) hl).trans ?_
  simp only [laurentOfList, mul_sub, sub_mul, neg_mul, ← T_add]
  norm_num
  ring

/-- The right-handed trefoil: `δ * (A ^ (-7) - A ^ (-3) - A ^ 5)`. -/
theorem kauffmanBracket_trefoilRight_cable_one :
    kauffmanBracket (Example.trefoilRight.cable fun _ => 1) =
      (-T 2 - T (-2)) * (T (-7) - T (-3) - T 5) := by
  have hl : (Example.trefoilRight.cable fun _ => 1).bracketCoeffs =
      [0, 0, 0, -1, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0] := by
    decide +kernel
  refine (PD.sum_bracket_laurent _ (by decide +kernel) (m := -15) (by decide +kernel) hl).trans ?_
  simp only [laurentOfList, mul_sub, sub_mul, neg_mul, ← T_add]
  norm_num
  ring

/-! ### Cables with two copies of the unknot with one crossing -/

/-- Two parallel copies of the circle with one positive curl, a diagram with four crossings: the
two copies make a full twist, and the bracket is `A ^ 12 + A ^ 8 + A ^ 4 + 1`. -/
theorem kauffmanBracket_kink_cable_two :
    kauffmanBracket (Example.kink.cable fun _ => 2) = T 12 + T 8 + T 4 + 1 := by
  have hl : (Example.kink.cable fun _ => 2).bracketCoeffs =
      [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0] := by
    decide +kernel
  refine (PD.sum_bracket_laurent _ (by decide +kernel) (m := -20) (by decide +kernel) hl).trans ?_
  simp only [laurentOfList]
  norm_num
  ring

/-- Two parallel copies of the circle with one negative curl: the bracket is
`A ^ (-12) + A ^ (-8) + A ^ (-4) + 1`. -/
theorem kauffmanBracket_kinkNeg_cable_two :
    kauffmanBracket (Example.kinkNeg.cable fun _ => 2) = T (-12) + T (-8) + T (-4) + 1 := by
  have hl : (Example.kinkNeg.cable fun _ => 2).bracketCoeffs =
      [0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
    decide +kernel
  refine (PD.sum_bracket_laurent _ (by decide +kernel) (m := -20) (by decide +kernel) hl).trans ?_
  simp only [laurentOfList]
  norm_num
  ring

/-! ### Cables of the Hopf link diagram with different numbers of copies -/

/-- The numbers of copies `a` for the component of the Hopf link diagram through the dart `0` of
its first crossing and `b` for the other component. -/
def hopfCopies (a b : ℕ) : Example.hopf.Component → ℕ :=
  fun i => if i = Example.hopf.componentOf ((0 : Fin 2), (0 : ZMod 4)) then a else b

/-- One copy of each component, written with `hopfCopies`. -/
theorem hopfCopies_one_one : hopfCopies 1 1 = fun _ => 1 :=
  funext fun _ => ite_self _

/-- Two copies of one component of the Hopf link diagram and none of the other: two circles
without crossings, with bracket `δ ^ 2`. -/
theorem kauffmanBracket_hopf_cable_two_zero :
    kauffmanBracket (Example.hopf.cable (hopfCopies 2 0)) = (-T 2 - T (-2)) ^ 2 := by
  have hl : (Example.hopf.cable (hopfCopies 2 0)).bracketCoeffs = [1, 0, 2, 0, 1] := by
    decide +kernel
  refine (PD.sum_bracket_laurent _ (by decide +kernel) (m := -4) (by decide +kernel) hl).trans ?_
  simp only [laurentOfList, sq, mul_sub, sub_mul, neg_mul, mul_neg, ← T_add]
  norm_num
  ring

/-- None of the first component of the Hopf link diagram and two copies of the other: again
two circles without crossings. -/
theorem kauffmanBracket_hopf_cable_zero_two :
    kauffmanBracket (Example.hopf.cable (hopfCopies 0 2)) = (-T 2 - T (-2)) ^ 2 := by
  have hl : (Example.hopf.cable (hopfCopies 0 2)).bracketCoeffs = [1, 0, 2, 0, 1] := by
    decide +kernel
  refine (PD.sum_bracket_laurent _ (by decide +kernel) (m := -4) (by decide +kernel) hl).trans ?_
  simp only [laurentOfList, sq, mul_sub, sub_mul, neg_mul, mul_neg, ← T_add]
  norm_num
  ring

/-- One component of the Hopf link diagram alone: a circle without crossings. -/
theorem kauffmanBracket_hopf_cable_zero_one :
    kauffmanBracket (Example.hopf.cable (hopfCopies 0 1)) = -T 2 - T (-2) := by
  have hl : (Example.hopf.cable (hopfCopies 0 1)).bracketCoeffs = [-1, 0, -1] := by
    decide +kernel
  refine (PD.sum_bracket_laurent _ (by decide +kernel) (m := -2) (by decide +kernel) hl).trans ?_
  simp only [laurentOfList]
  norm_num
  ring

/-- Two copies of one component of the Hopf link diagram and one of the other, a diagram with
four crossings: the bracket is `-(A ^ 10 + A ^ 6 + A ^ 2 + A ^ (-2) + A ^ (-6) + A ^ (-10))`
minus `A ^ 2 + A ^ (-2)`. -/
theorem kauffmanBracket_hopf_cable_two_one :
    kauffmanBracket (Example.hopf.cable (hopfCopies 2 1)) =
      -(T 10 + T 6 + T 2 + T (-2) + T (-6) + T (-10)) - (T 2 + T (-2)) := by
  have hl : (Example.hopf.cable (hopfCopies 2 1)).bracketCoeffs =
      [0, 0, 0, 0, 0, -1, 0, -1, 0, -2, 0, -2, 0, -1, 0, -1, 0, 0, 0, 0, 0] := by
    decide +kernel
  refine (PD.sum_bracket_laurent _ (by decide +kernel) (m := -20) (by decide +kernel) hl).trans ?_
  simp only [laurentOfList]
  norm_num
  ring

end CableWitness

end LinkPoly
