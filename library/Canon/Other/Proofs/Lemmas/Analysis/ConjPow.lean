import Mathlib.Analysis.Complex.Circle

/-!
# Powers with conjugation

The power of a complex number by an integer in which a negative exponent conjugates instead of
inverting: it agrees with the power on the unit circle and is continuous everywhere.
-/

noncomputable section

open ComplexConjugate

namespace Canon

/-- The power `z ^ n` for `n ≥ 0` and the power `(conj z) ^ (-n)` for `n < 0`; on the unit circle
it is `z ^ n`. -/
def conjPow (n : ℤ) (z : ℂ) : ℂ :=
  if 0 ≤ n then z ^ n.toNat else conj z ^ (-n).toNat

@[simp]
lemma conjPow_natCast (n : ℕ) (z : ℂ) : conjPow n z = z ^ n := by
  simp [conjPow]

@[simp]
lemma conjPow_neg_natCast (n : ℕ) (z : ℂ) : conjPow (-(n : ℤ)) z = conj z ^ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [conjPow]
  · simp [conjPow, hn.ne']

lemma conjPow_mul (n : ℤ) (a b : ℂ) : conjPow n (a * b) = conjPow n a * conjPow n b := by
  unfold conjPow
  split_ifs <;> simp [mul_pow]

lemma conjPow_circle (n : ℤ) (u : Circle) : conjPow n u = ((u ^ n : Circle) : ℂ) := by
  obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
  · simp
  · simp [← Circle.coe_inv_eq_conj]

lemma norm_conjPow (n : ℤ) (z : ℂ) : ‖conjPow n z‖ = ‖z‖ ^ n.natAbs := by
  obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg <;> simp

/-- Equations between such powers depend only on the absolute values of the exponents and on
whether their signs agree. -/
lemma conjPow_eq_conjPow_iff (p q : ℤ) (a b : ℂ) : conjPow p a = conjPow q b ↔
    a ^ p.natAbs = (if 0 ≤ p * q then b else conj b) ^ q.natAbs := by
  have inj : ∀ z w : ℂ, conj z = w ↔ z = conj w := fun z w => by
    rw [← (starRingEnd ℂ).injective.eq_iff, Complex.conj_conj]
  obtain ⟨m, rfl | rfl⟩ := p.eq_nat_or_neg <;> obtain ⟨n, rfl | rfl⟩ := q.eq_nat_or_neg <;>
    simp only [conjPow_natCast, conjPow_neg_natCast, Int.natAbs_neg, Int.natAbs_natCast, neg_mul,
      mul_neg, neg_neg, neg_nonneg]
  · rw [if_pos (by positivity)]
  · split_ifs with h
    · rcases mul_eq_zero.1 (le_antisymm h (by positivity)) with h | h <;>
        simp [Nat.cast_eq_zero.1 h, ← map_pow, eq_comm (a := (1 : ℂ)), inj]
    · rfl
  · split_ifs with h
    · rcases mul_eq_zero.1 (le_antisymm h (by positivity)) with h | h <;>
        simp [Nat.cast_eq_zero.1 h, ← map_pow, inj]
    · rw [← map_pow, inj, map_pow]
  · rw [if_pos (by positivity), ← map_pow, ← map_pow, (starRingEnd ℂ).injective.eq_iff]

@[fun_prop]
lemma continuous_conjPow (n : ℤ) : Continuous (conjPow n) := by
  unfold conjPow
  split_ifs <;> fun_prop

end Canon
