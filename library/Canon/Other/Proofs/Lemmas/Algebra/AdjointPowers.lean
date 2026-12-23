import Canon.Other.Proofs.Lemmas.Algebra.ExpAdjoint

/-!
# Powers of an inner derivation

We expand a power of `ad x` as a binomial sum and bound the power of `ad x` that kills a power of
an element.
-/

noncomputable section

open Finset

namespace Canon

open ExpAdjoint in
/-- If `(ad x)^(a+1)` kills `y`, then `(ad x)^(n a + 1)` kills `y ^ n`. -/
lemma ExpAdjoint.ad_pow_pow_eq_zero {A : Type*} [Ring A] [Algebra ℚ A] {x y : A} {a : ℕ}
    (h : (adjoint ℚ x ^ (a + 1)) y = 0) (n : ℕ) :
    (adjoint ℚ x ^ (n * a + 1)) (y ^ n) = 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ y n, ad_pow_mul]
    refine sum_eq_zero fun p hp => ?_
    rw [mem_antidiagonal] at hp
    have : (n + 1) * a = n * a + a := by ring
    rcases le_or_gt (n * a + 1) p.1 with h1 | h1
    · rw [Module.End.pow_map_zero_of_le h1 ih, zero_mul, smul_zero]
    · rw [Module.End.pow_map_zero_of_le (show a + 1 ≤ p.2 by omega) h, mul_zero, smul_zero]

open ExpAdjoint in
/-- The powers of `ad x` as binomial sums. -/
lemma ExpAdjoint.ad_pow_apply {A : Type*} [Ring A] [Algebra ℚ A] (x y : A) (m : ℕ) :
    (adjoint ℚ x ^ m) y =
      ∑ p ∈ antidiagonal m, ((-1 : ℤ) ^ p.2 * (m.choose p.1 : ℤ)) • (x ^ p.1 * y * x ^ p.2) := by
  have hc : Commute (LinearMap.mulLeft ℚ x) (-LinearMap.mulRight ℚ x) :=
    (LinearMap.commute_mulLeft_right x x).neg_right
  rw [adjoint, sub_eq_add_neg, hc.add_pow', LinearMap.sum_apply]
  refine sum_congr rfl fun p _ => ?_
  have hs : ((-1 : Module.End ℚ A) ^ p.2) = (((-1 : ℤ) ^ p.2 : ℤ) : Module.End ℚ A) := by simp
  rw [neg_pow (LinearMap.mulRight ℚ x), hs, LinearMap.pow_mulLeft, LinearMap.pow_mulRight,
    LinearMap.smul_apply, Module.End.mul_apply, Module.End.mul_apply, Module.End.intCast_apply,
    LinearMap.mulRight_apply, LinearMap.mulLeft_apply, mul_smul_comm, ← natCast_zsmul, smul_smul,
    mul_comm, mul_assoc]

end Canon

end
