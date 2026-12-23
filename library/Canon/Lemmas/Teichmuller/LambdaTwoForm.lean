/-
The two-form of an ideal triangulation as a sum over faces.
-/
import Canon.Teichmuller.LambdaTwoForm
import Mathlib.Tactic.Ring

/-!
# The exchange two-form face by face

The half sum over ordered pairs of edges of the skew-adjacency matrix against the wedges of
logarithmic differentials is the sum over the faces of the wedges of consecutive sides.

## Main statements

* `Teichmuller.lambdaTwoForm_eq_sum_side_wedges`.
-/

noncomputable section

open Finset

namespace Teichmuller

variable {S : Type*} [TopologicalSpace S] {F E : Type*} [Fintype F] [Fintype E] [DecidableEq E]

/-- The form is the sum over the faces of the wedges of consecutive sides, counterclockwise. -/
theorem lambdaTwoForm_eq_sum_side_wedges (T : Surface.IdealTriangulation S F E) (y v w : E → ℝ) :
    lambdaTwoForm T y v w = ∑ f, ∑ k : Fin 3,
      (v (T.side f k) / y (T.side f k) * (w (T.side f (k + 1)) / y (T.side f (k + 1))) -
        w (T.side f k) / y (T.side f k) * (v (T.side f (k + 1)) / y (T.side f (k + 1)))) := by
  have key : ∀ W : E → E → ℝ, (∑ e, ∑ e', (T.skewAdjacency e e' : ℝ) * W e e') =
      ∑ f, ∑ k : Fin 3,
        (W (T.side f k) (T.side f (k + 1)) - W (T.side f (k + 1)) (T.side f k)) := by
    intro W
    simp only [Surface.IdealTriangulation.skewAdjacency, Surface.skewAdjacency, Matrix.of_apply,
      Int.cast_sum, Int.cast_sub, Int.cast_ite, Int.cast_one, Int.cast_zero, sum_mul, sub_mul,
      ite_mul, one_mul, zero_mul]
    simp only [sum_sub_distrib]
    congr 1
    · rw [sum_congr rfl fun e _ => sum_comm, sum_comm]
      refine sum_congr rfl fun f _ => ?_
      rw [sum_congr rfl fun e _ => sum_comm, sum_comm]
      refine sum_congr rfl fun k _ => ?_
      simp [ite_and]
    · rw [sum_congr rfl fun e _ => sum_comm, sum_comm]
      refine sum_congr rfl fun f _ => ?_
      rw [sum_congr rfl fun e _ => sum_comm, sum_comm]
      refine sum_congr rfl fun k _ => ?_
      simp [ite_and]
  rw [lambdaTwoForm, key, mul_sum]
  refine sum_congr rfl fun f _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun k _ => ?_
  ring

end Teichmuller

end
