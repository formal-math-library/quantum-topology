/-
A lower bound for the sum of the contents of a Young diagram.
-/
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Assembly.ContentSum

/-!
# The content sum is at least minus the number of pairs

The transpose of a diagram has the opposite content sum.

## Main statement

* `SkeinStructure.PlaneCurve.neg_contentSum_le`.
-/

namespace SkeinStructure.PlaneCurve

/-- The content sum is at least minus the number of pairs of cells. -/
theorem neg_contentSum_le (μ : YoungDiagram) :
    -μ.contentSum ≤ (μ.cells.card.choose 2 : ℕ) := by
  have hc : μ.transpose.cells.card = μ.cells.card :=
    Finset.card_nbij' Prod.swap Prod.swap (fun c hc => YoungDiagram.mem_transpose.1 hc)
      (fun c hc => YoungDiagram.mem_transpose.2 (by simpa using hc)) (by simp [Set.LeftInvOn])
      (by simp [Set.RightInvOn, Set.LeftInvOn])
  have hs : μ.transpose.contentSum = -μ.contentSum := by
    simp only [YoungDiagram.contentSum, ← Finset.sum_neg_distrib, neg_sub]
    exact Finset.sum_nbij' Prod.swap Prod.swap (fun c hc => YoungDiagram.mem_transpose.1 hc)
      (fun c hc => YoungDiagram.mem_transpose.2 (by simpa using hc)) (by simp) (by simp) (by simp)
  rw [← hs, ← hc]
  exact contentSum_le _

end SkeinStructure.PlaneCurve
