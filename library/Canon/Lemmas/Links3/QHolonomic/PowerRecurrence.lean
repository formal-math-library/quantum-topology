/-
The recurrence polynomial of the powers of the variable.
-/
import Canon.Lemmas.QHolonomic.RecurrenceCriteria

/-!
# The recurrence polynomial of the function `n ↦ tⁿ`

The powers of a unit `t` of infinite order satisfy `f(n + 1) = t f(n)`, and this is the recurrence
of least order.

## Main statements

* `Published3.isRecurrencePolynomial_zpow`: `L - t` is a recurrence polynomial of `n ↦ tⁿ`.
-/

open Polynomial QHolonomic

namespace Published3

/-- If `t` has infinite order, `L - t` is a recurrence polynomial of the function `n ↦ tⁿ`. -/
theorem isRecurrencePolynomial_zpow {R : Type*} [CommRing R] [IsDomain R] (t : Rˣ)
    (ht : ∀ k : ℤ, t ^ k = 1 → k = 0) :
    IsRecurrencePolynomial t (fun n : ℤ => ((t ^ n : Rˣ) : R)) (X - C (C (t : R))) := by
  rw [isRecurrencePolynomial_iff_forall_eval]
  refine ⟨(monic_X_sub_C _).isPrimitive, ⟨1, one_ne_zero, fun n => ?_⟩, fun γ hγ hdeg => ?_⟩
  · have h : (X - C (C (t : R)) : R[X][X]).natDegree < 2 := by
      rw [natDegree_X_sub_C]
      exact one_lt_two
    rw [sum_over_range' _ (fun j => by simp) 2 h, Finset.sum_range_succ, Finset.sum_range_one]
    simp [zpow_add]
    ring
  · rw [natDegree_X_sub_C, Nat.lt_one_iff] at hdeg
    rw [eq_C_of_natDegree_eq_zero hdeg] at hγ ⊢
    by_contra! h
    refine hγ (C_eq_zero.2 (Polynomial.eq_zero_of_infinite_isRoot _
      (Set.infinite_of_injective_forall_mem (f := fun n : ℤ => ((t ^ (2 * n) : Rˣ) : R)) ?_ ?_)))
    · intro a b hab
      have h1 : t ^ (2 * a - 2 * b) = 1 := by
        rw [zpow_sub, Units.ext hab, mul_inv_cancel]
      have := ht _ h1
      omega
    · intro n
      have h1 := h n
      rw [sum_C_index (by simp)] at h1
      exact (mul_eq_zero.1 h1).resolve_right (Units.ne_zero _)

end Published3
