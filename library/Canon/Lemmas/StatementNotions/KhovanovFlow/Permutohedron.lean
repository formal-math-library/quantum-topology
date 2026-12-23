/-
The slacks on a permutohedron.
-/
import Canon.Lemmas.StatementNotions.KhovanovFlow.Slack
import Canon.StatementNotions.Permutohedron
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# The slacks on a permutohedron

The slacks are not negative on a permutohedron, and the facets are the points where one of them is
zero.

## Main results

* `StatementNotions.KhovanovFlow.mem_permutohedron_iff`: a permutohedron in terms of slacks.
-/

open Finset

namespace StatementNotions.KhovanovFlow

variable {ι : Type*} {S T : Finset ι} {x y : ι → ℝ}

/-- The permutohedron in terms of slacks. -/
theorem mem_permutohedron_iff :
    x ∈ permutohedron S ↔ (∀ i ∉ S, x i = 0) ∧ IsPermutohedral x S := by
  refine ⟨fun h => ⟨h.1, sub_eq_zero.2 h.2.1, fun T hT => sub_nonneg.2 (h.2.2 T hT)⟩, fun h =>
    ⟨h.1, sub_eq_zero.1 h.2.slack_self, fun T hT => sub_nonneg.1 (h.2.slack_nonneg T hT)⟩⟩

/-- On a permutohedron the slacks are not negative. -/
theorem slack_nonneg (hx : x ∈ permutohedron S) (hT : T ⊆ S) : 0 ≤ slack x T :=
  (mem_permutohedron_iff.1 hx).2.slack_nonneg T hT

/-- On a permutohedron the slack of the set of all coordinates is zero. -/
theorem slack_self (hx : x ∈ permutohedron S) : slack x S = 0 :=
  (mem_permutohedron_iff.1 hx).2.slack_self

/-- A slack is a continuous function. -/
theorem continuous_slack : Continuous fun x : ι → ℝ => slack x T := by
  unfold slack
  fun_prop

/-- A slack is an affine function. -/
theorem slack_combo {a b : ℝ} (hab : a + b = 1) :
    slack (a • x + b • y) T = a * slack x T + b * slack y T := by
  obtain rfl : b = 1 - a := by linarith
  simp only [slack, Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum]
  ring

/-- The slack of a sum. -/
theorem slack_add (x u : ι → ℝ) (T : Finset ι) : slack (x + u) T = slack x T + ∑ i ∈ T, u i := by
  simp only [slack, Pi.add_apply, sum_add_distrib]
  ring

end StatementNotions.KhovanovFlow
