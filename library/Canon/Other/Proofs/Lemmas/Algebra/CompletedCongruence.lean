import Canon.Other.Proofs.Lemmas.Algebra.CompletedExtend

/-!
# Congruences between continuous extensions

A congruence `F a * R ≡ R * G a` modulo an `ℏ`-adically closed ideal which holds for every
constant `a` holds for every series, `F` and `G` being extended continuously.

## Main results

* `Canon.HAdic.extend_mul_sub_mul_extend_mem_closedSpan`
-/

open scoped TensorProduct
open PowerSeries

noncomputable section

namespace Canon.HAdic

variable {k : Type*} [CommRing k] {A B : Type*} [Ring A] [Algebra k A] [Ring B] [Algebra k B]

/-- A continuous extension commutes with multiplication by `ℏ`. -/
theorem extend_X_mul (φ : A →ₐ[k] PowerSeries B) (u : PowerSeries A) :
    extend φ (X * u) = X * extend φ u := by
  refine PowerSeries.ext fun N ↦ ?_
  rcases N with - | N
  · rw [coeff_extend, coeff_zero_X_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
      coeff_zero_X_mul,
      map_zero, map_zero]
  rw [coeff_succ_X_mul, coeff_extend, coeff_extend, Finset.Nat.sum_antidiagonal_succ]
  simp [coeff_succ_X_mul]

/-- A congruence `F a * R ≡ R * G a` on constants holds on all series. -/
theorem extend_mul_sub_mul_extend_mem_closedSpan {S : Set (PowerSeries B)}
    {F G : A →ₐ[k] PowerSeries B} {R : PowerSeries B}
    (h : ∀ a, F a * R - R * G a ∈ closedSpan S) (u : PowerSeries A) :
    extend F u * R - R * extend G u ∈ closedSpan S := by
  refine (TwoSidedIdeal.mem_iInf _).2 fun N ↦ ?_
  suffices H : ∀ d i, N ≤ i + d → ∀ u : PowerSeries A,
      X ^ i * (extend F u * R - R * extend G u) ∈ TwoSidedIdeal.span (S ∪ {X ^ N}) by
    simpa using H N 0 (by omega) u
  intro d
  induction d with
  | zero =>
    intro i hi u
    rw [← Nat.sub_add_cancel (by simpa using hi : N ≤ i), pow_add]
    exact TwoSidedIdeal.mul_mem_right _ _ _
      (TwoSidedIdeal.mul_mem_left _ _ _ (TwoSidedIdeal.subset_span (Or.inr rfl)))
  | succ d ih =>
    intro i hi u
    set v : PowerSeries A := PowerSeries.mk fun p ↦ coeff (p + 1) u
    have hu : u = X * v + C (constantCoeff u) := eq_X_mul_shift_add_const u
    have hsplit : extend F u * R - R * extend G u = X * (extend F v * R - R * extend G v) +
        (F (constantCoeff u) * R - R * G (constantCoeff u)) := by
      conv_lhs => rw [hu]
      rw [map_add, map_add, extend_X_mul, extend_X_mul, extend_apply_C, extend_apply_C, add_mul,
        mul_add, mul_sub, ← mul_assoc R, (commute_X R).eq, mul_assoc, mul_assoc]
      abel
    rw [hsplit, mul_add, ← mul_assoc, ← pow_succ]
    exact add_mem (ih (i + 1) (by omega) v)
      (TwoSidedIdeal.mul_mem_left _ _ _ ((TwoSidedIdeal.mem_iInf _).1 (h _) N))

end Canon.HAdic

end
