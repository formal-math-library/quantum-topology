/-
An identity for the Killing form.
-/
import Mathlib.Algebra.Lie.Killing

/-!
# An identity for the Killing form

## Main results

* `StatementNotions.killingForm_sub_sub_eq`: an alternating expression in two elements `k + n` that
  does not change when the parts `n` are left out.
-/

namespace StatementNotions

open LieAlgebra

/-- Let `y` and `z` be the brackets of `k₁ + n₁` and `k₂ + n₂` with `s`, up to vectors `v₁` and
`v₂`.  If `n₁` and `n₂` are orthogonal to these and their bracket is orthogonal to `s`, they can be
left out in the alternating expression below. -/
theorem killingForm_sub_sub_eq {K L : Type*} [CommRing K] [LieRing L] [LieAlgebra K L]
    {s y z k₁ k₂ n₁ n₂ v₁ v₂ : L} (hy : y = ⁅k₁ + n₁, s⁆ + v₁) (hz : z = ⁅k₂ + n₂, s⁆ + v₂)
    (h₁ : killingForm K L n₁ v₂ = 0) (h₂ : killingForm K L n₂ v₁ = 0)
    (h : killingForm K L s ⁅n₁, n₂⁆ = 0) :
    killingForm K L (k₁ + n₁) z - killingForm K L y (k₂ + n₂) -
        killingForm K L s ⁅k₁ + n₁, k₂ + n₂⁆ =
      killingForm K L k₁ z - killingForm K L y k₂ - killingForm K L s ⁅k₁, k₂⁆ := by
  have hc (a b c : L) : killingForm K L a ⁅b, c⁆ = killingForm K L c ⁅a, b⁆ := by
    rw [← LieModule.traceForm_apply_lie_apply, LieModule.traceForm_comm]
  have hz' : killingForm K L n₁ z = killingForm K L s ⁅n₁, k₂⁆ := by
    rw [hz, map_add, h₁, add_zero, hc, lie_add, map_add, h, add_zero]
  have hy' : killingForm K L y n₂ = -killingForm K L s ⁅k₁, n₂⁆ := by
    rw [LieModule.traceForm_comm, hy, map_add, h₂, add_zero, hc, ← lie_skew, add_lie, neg_add,
      map_add, map_neg, map_neg, h, neg_zero, add_zero]
  simp only [map_add, LinearMap.add_apply, add_lie, lie_add, hz', hy', h]
  ring

end StatementNotions
