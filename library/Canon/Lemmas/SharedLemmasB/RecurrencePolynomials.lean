/-
Recurrence polynomials are least recursions.
-/
import Canon.Lemmas.QHolonomic.RecurrenceCriteria
import Canon.QHolonomic.RecursionPolynomial

/-!
# Recurrence polynomials and recursions

A recurrence polynomial generates the extended recurrence ideal of a function on the integers; a
recursion kills a sequence on the natural numbers.  The first notion is expressed by the second: a
polynomial is a recurrence polynomial of `f` if and only if it is primitive, some multiple of it
by a polynomial in `M` is a recursion of `f` from every integer on, and no polynomial of smaller
degree is one.

## Main results

* `SharedLemmasB.RecurrencePolynomials.isRecurrencePolynomial_iff_isRecursionEverywhere`
-/

open Polynomial QHolonomic

namespace SharedLemmasB.RecurrencePolynomials

variable {R : Type*} [CommRing R]

/-- The polynomial `γ = ∑ γ_i(M) L ^ i` is a recursion of the function `f` from every integer `m`
on: as `M` acts on `f` at `m` by `t ^ (2 m)`, the sequence `n ↦ f (m + n)` satisfies the recursion
`∑ γ_i(t ^ (2 m) Q) E ^ i` for `q = t ^ 2`. -/
def IsRecursionEverywhere (t : Rˣ) (f : ℤ → R) (γ : R[X][X]) : Prop :=
  ∀ m : ℤ, IsRecursion ((t ^ 2 : Rˣ) : R) (fun n : ℕ => f (m + n))
    (γ.map (compRingHom (C ((t ^ (2 * m) : Rˣ) : R) * X)))

/-- A polynomial is a recursion from every integer on when the function satisfies its equation at
every integer. -/
theorem isRecursionEverywhere_iff (t : Rˣ) (f : ℤ → R) (γ : R[X][X]) :
    IsRecursionEverywhere t f γ ↔
      ∀ n : ℤ, (γ.sum fun i c => c.eval ((t ^ (2 * n) : Rˣ) : R) * f (n + i)) = 0 := by
  have key (m : ℤ) (n : ℕ) : ((γ.map (compRingHom (C ((t ^ (2 * m) : Rˣ) : R) * X))).sum
      fun i c => c.eval (((t ^ 2 : Rˣ) : R) ^ n) • f (m + (n + i : ℕ))) =
        γ.sum fun i c => c.eval ((t ^ (2 * (m + n)) : Rˣ) : R) * f (m + n + i) := by
    rw [sum_over_range' _ (by simp) (γ.natDegree + 1) (Nat.lt_succ_of_le natDegree_map_le),
      sum_over_range _ (by simp)]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h : t ^ (2 * (m + n)) = t ^ (2 * m) * (t ^ 2) ^ n := by
      rw [mul_add, zpow_add, zpow_mul t 2 n, zpow_natCast, zpow_ofNat]
    rw [coeff_map, coe_compRingHom_apply, eval_comp, eval_mul, eval_C, eval_X, smul_eq_mul, h,
      Units.val_mul, Units.val_pow_eq_pow_val (t ^ 2), Nat.cast_add, add_assoc]
  refine ⟨fun h n => ?_, fun h m n => (key m n).trans (h _)⟩
  simpa using (key n 0).symm.trans (h n 0)

/-- **Recurrence polynomials are least recursions.** -/
theorem isRecurrencePolynomial_iff_isRecursionEverywhere [IsDomain R] (t : Rˣ) (f : ℤ → R)
    (α : R[X][X]) : IsRecurrencePolynomial t f α ↔ α.IsPrimitive ∧
      (∃ s : R[X], s ≠ 0 ∧ IsRecursionEverywhere t f (C s * α)) ∧
        ∀ γ : R[X][X], γ ≠ 0 → IsRecursionEverywhere t f γ → α.natDegree ≤ γ.natDegree := by
  rw [isRecurrencePolynomial_iff_forall_eval]
  refine and_congr_right fun _ => and_congr (exists_congr fun s => and_congr_right fun hs => ?_)
    (forall₂_congr fun γ _ => ?_)
  · rw [isRecursionEverywhere_iff]
    refine forall_congr' fun n => ?_
    rw [sum_over_range' (C s * α) (by simp) (α.natDegree + 1)
      (Nat.lt_succ_of_le (natDegree_C_mul_le _ _)), sum_over_range α (by simp), Finset.mul_sum]
    simp only [coeff_C_mul, eval_mul, mul_assoc]
  · rw [isRecursionEverywhere_iff, ← not_imp_not]
    simp only [ne_eq, not_exists, not_not, not_lt]

end SharedLemmasB.RecurrencePolynomials
