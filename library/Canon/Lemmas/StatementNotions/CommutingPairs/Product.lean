import Mathlib.Algebra.Algebra.Hom
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.Module.Torsion.Field

/-!
# A closed product

Odd elements of a ring with an odd derivation span a left ideal which the derivation preserves.  If
the diagonal of its matrix vanishes, the product of the elements is closed.

## Main results

* `StatementNotions.CommutingPairs.map_prod_eq_zero`
-/

namespace StatementNotions.CommutingPairs

/-- **A closed product** of odd elements. -/
theorem map_prod_eq_zero {K A : Type*} [Field K] [CharZero K] [Ring A] [Algebra K A] {n : ℕ}
    (ε : A →ₐ[K] A) {D : A →ₗ[K] A} (hD : ∀ u v, D (u * v) = D u * v + ε u * D v) {κ : Fin n → A}
    (hκ : ∀ i u, κ i * u = ε u * κ i) (hε : ∀ i, ε (κ i) = -κ i) {m : Fin n → Fin n → A}
    (hm : ∀ i, D (κ i) = ∑ j, m i j * κ j) (h0 : ∀ i, m i i = 0) :
    D (List.ofFn κ).prod = 0 := by
  have hsq (i u) : κ i * u * κ i = 0 := by
    have h1 := hκ i (κ i)
    rw [hε, neg_mul, eq_neg_iff_add_eq_zero, ← two_smul K, smul_eq_zero] at h1
    rw [hκ, mul_assoc, h1.resolve_left two_ne_zero, mul_zero]
  -- a product with two equal factors vanishes
  have hl (i) : ∀ l : List (Fin n), i ∈ l → ∀ u, κ i * u * (l.map κ).prod = 0 := by
    intro l
    induction l with
    | nil => simp
    | cons j l ih =>
      intro hi u
      rw [List.map_cons, List.prod_cons, ← mul_assoc]
      rcases List.mem_cons.1 hi with rfl | hi
      · rw [hsq, zero_mul]
      · rw [mul_assoc (κ i), ih hi]
  have hr (i) : ∀ l : List (Fin n), i ∈ l → ∀ u, (l.map κ).prod * u * κ i = 0 := by
    intro l
    induction l with
    | nil => simp
    | cons j l ih =>
      intro hi u
      rw [List.map_cons, List.prod_cons, mul_assoc, mul_assoc]
      rcases List.mem_cons.1 hi with rfl | hi
      · rw [← mul_assoc (List.prod _), ← mul_assoc, hsq]
      · rw [← mul_assoc (List.prod _), ih hi, mul_zero]
  have h1 : D 1 = 0 := by simpa using hD 1 1
  have key : ∀ l' l : List (Fin n), (∀ i, i ∈ l ∨ i ∈ l') →
      (l.map κ).prod * D (l'.map κ).prod = 0 := by
    intro l'
    induction l' with
    | nil => simp [h1]
    | cons i l' ih =>
      intro l hi
      have h2 := ih (l ++ [i]) fun j ↦ by simpa [or_assoc] using hi j
      rw [List.map_append, List.prod_append, List.map_singleton, List.prod_singleton] at h2
      rw [List.map_cons, List.prod_cons, hD, hε, mul_add, neg_mul, mul_neg, ← mul_assoc _ (κ i), h2,
        neg_zero, add_zero, hm, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rcases hi j with hj | hj
      · rw [← mul_assoc, ← mul_assoc, hr j l hj, zero_mul]
      rcases List.mem_cons.1 hj with rfl | hj
      · simp [h0]
      · rw [mul_assoc, ← mul_one (κ j), hl j l' hj, mul_zero, mul_zero]
  simpa [List.ofFn_eq_map] using key (List.finRange n) [] fun i ↦ .inr (List.mem_finRange i)

end StatementNotions.CommutingPairs
