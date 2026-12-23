import Canon.Other.Proofs.Knot.Diagram.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# The writhe and the numbers of positive and negative crossings
-/

namespace Canon.LinkDiagram

open Finset

variable (D : LinkDiagram)

/-- The writhe is the number of positive crossings minus that of negative ones. -/
theorem writhe_eq_sub : D.writhe = (D.numPositive : ℤ) - D.numNegative := by
  simp only [writhe, sign, sum_ite, sum_const, numPositive, numNegative, Bool.not_eq_true]
  simp
  ring

end Canon.LinkDiagram
