import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sums over strings of bits of products over the places

The sum over all strings `b : ι → Bool` of a product of factors `F t (b t)`, one for each place
`t`, is the product over the places of the sums `F t true + F t false`
(`sum_prod_apply_bool`). With `F t` the probabilities of the two outcomes of an independent
trial `t`, possibly multiplied by a function of the outcome, this computes the moments of
repeated independent trials that enter Chebyshev's inequality in
`Canon.Lemmas.Quantum.Sampling.TwoParts`.
-/

namespace Quantum

/-- The sum over all strings `b` of a product of factors `F t (b t)` is the product of the sums
`F t true + F t false`. -/
theorem sum_prod_apply_bool {ι : Type*} [Fintype ι] [DecidableEq ι] (F : ι → Bool → ℝ) :
    ∑ b : ι → Bool, ∏ t, F t (b t) = ∏ t, (F t true + F t false) := by
  have h := Finset.prod_univ_sum (fun _ : ι => (Finset.univ : Finset Bool)) F
  rw [Fintype.piFinset_univ] at h
  rw [← h]
  exact Finset.prod_congr rfl fun t _ => Fintype.sum_bool _

end Quantum
