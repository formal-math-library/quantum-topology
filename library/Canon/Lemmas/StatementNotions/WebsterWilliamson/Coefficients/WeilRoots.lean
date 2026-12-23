import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coefficients.WeightPart

/-!
# Roots and inverses of Weil numbers

## Main results

* `WebsterWilliamson.isWeilNumber_of_pow`
* `WebsterWilliamson.isWeilNumber_zpow_mul_inv_iff`
-/

open StatementNotions.WebsterWilliamson

namespace WebsterWilliamson

variable {K : Type} [Field K] [CharZero K] {q : ℕ} {v : ℤ} {α : K}

/-- A number is a Weil number if one of its powers is. -/
theorem isWeilNumber_of_pow {n : ℕ} (hn : n ≠ 0) (h : IsWeilNumber (q ^ n) v (α ^ n)) :
    IsWeilNumber q v α := by
  lift α to algebraicClosure ℚ K using
    mem_algebraicClosure_iff.2 (.of_pow (Nat.pos_of_ne_zero hn) h.1)
  refine isWeilNumber_coe_iff.2 fun ψ ↦ (pow_left_inj₀ (norm_nonneg _) (by positivity) hn).1 ?_
  rw [← norm_pow, ← map_pow, isWeilNumber_coe_iff (α := α ^ n).1 h ψ, Nat.cast_pow,
    ← Real.rpow_natCast_mul q.cast_nonneg, mul_comm, Real.rpow_mul_natCast q.cast_nonneg]

/-- The inverse of a Weil number has the opposite weight. -/
theorem isWeilNumber_inv (h : IsWeilNumber q v α) : IsWeilNumber q (-v) α⁻¹ := by
  lift α to algebraicClosure ℚ K using mem_algebraicClosure_iff.2 h.1
  refine (isWeilNumber_coe_iff (α := α⁻¹)).2 fun ψ ↦ ?_
  rw [map_inv₀, norm_inv, isWeilNumber_coe_iff.1 h ψ, ← Real.rpow_neg q.cast_nonneg, Int.cast_neg,
    neg_div]

/-- The weights of the multiples of an inverse by powers of a square root of `q`. -/
theorem isWeilNumber_zpow_mul_inv_iff (hq : 0 < q) {r : K} (hr : r ^ 2 = q) {m : ℤ} :
    IsWeilNumber q v (r ^ m * α⁻¹) ↔ IsWeilNumber q (m - v) α := by
  have hr₀ : r ≠ 0 := by
    rintro rfl
    exact hq.ne' (by simpa using hr.symm)
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · simpa [mul_left_comm, mul_inv_cancel₀ (zpow_ne_zero m hr₀), ← sub_eq_neg_add] using
      isWeilNumber_zpow_mul hq hr (isWeilNumber_inv h) m
  · simpa using isWeilNumber_zpow_mul hq hr (isWeilNumber_inv h) m

end WebsterWilliamson
