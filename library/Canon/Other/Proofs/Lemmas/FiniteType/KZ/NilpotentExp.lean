import Canon.Other.Proofs.Lemmas.FiniteType.KZ.NilpotentODE
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Exponentials of nilpotent elements

In a submodule closed under products and nilpotent, exponentials of multiples grow polynomially,
and conjugating by the exponential of a multiple of a logarithm costs at most an inverse square
root.
-/

noncomputable section

open Set Filter Topology NormedSpace

namespace Canon.NilpotentODE

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸]

/-- A submodule closed under products whose `n`-th power vanishes. -/
structure IsNilpotentSpace (I : Submodule ℂ 𝔸) (n : ℕ) : Prop where
  mul_le : I * I ≤ I
  pow_eq_bot : I ^ n = ⊥

variable {I : Submodule ℂ 𝔸} {n : ℕ}

namespace IsNilpotentSpace

variable (h : IsNilpotentSpace I n) {x : 𝔸}
include h

theorem mul_mem (hx : x ∈ I) {y : 𝔸} (hy : y ∈ I) : x * y ∈ I :=
  h.mul_le (Submodule.mul_mem_mul hx hy)

theorem pow_eq_zero (hx : x ∈ I) {k : ℕ} (hk : n ≤ k) : x ^ k = 0 := by
  have : x ^ n = 0 :=
    (Submodule.mem_bot ℂ).1 (h.pow_eq_bot ▸ Submodule.pow_mem_pow I hx n)
  rw [← Nat.add_sub_cancel' hk, pow_add, this, zero_mul]

theorem pow_succ_mem (hx : x ∈ I) : ∀ k, x ^ (k + 1) ∈ I
  | 0 => by simpa using hx
  | k + 1 => by rw [pow_succ]; exact h.mul_mem (pow_succ_mem hx k) hx

theorem exp_smul_eq_sum [CompleteSpace 𝔸] (hx : x ∈ I) (c : ℂ) :
    exp (c • x) = ∑ k ∈ Finset.range (n + 1), ((k.factorial : ℂ)⁻¹ * c ^ k) • x ^ k := by
  rw [exp_eq_tsum ℂ]
  exact (tsum_eq_sum fun k hk => by
    rw [smul_pow, h.pow_eq_zero hx (by simp at hk; omega), smul_zero, smul_zero]).trans
    (Finset.sum_congr rfl fun k _ => by rw [smul_pow, smul_smul])

theorem exp_smul_sub_one_mem [CompleteSpace 𝔸] (hx : x ∈ I) (c : ℂ) :
    exp (c • x) - 1 ∈ I := by
  rw [h.exp_smul_eq_sum hx, Finset.sum_range_succ']
  simpa using Submodule.sum_mem _ fun k _ => I.smul_mem _ (h.pow_succ_mem hx k)

theorem exp_conj_mem [CompleteSpace 𝔸] (hx : x ∈ I) (a b : ℂ) {y : 𝔸} (hy : y ∈ I) :
    exp (a • x) * y * exp (b • x) ∈ I := by
  have hl : exp (a • x) * y ∈ I := by
    simpa [sub_mul] using I.add_mem (h.mul_mem (h.exp_smul_sub_one_mem hx a) hy) hy
  simpa [mul_sub] using I.add_mem (h.mul_mem hl (h.exp_smul_sub_one_mem hx b)) hl

theorem norm_exp_smul_le [CompleteSpace 𝔸] (hx : x ∈ I) (c : ℂ) :
    ‖exp (c • x)‖ ≤ (∑ k ∈ Finset.range (n + 1), ‖x ^ k‖) * (1 + ‖c‖) ^ n := by
  rw [h.exp_smul_eq_sum hx, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => ?_)
  rw [norm_smul, norm_mul, norm_inv, Complex.norm_natCast, norm_pow, mul_comm _ (((1 : ℝ) + _) ^ n)]
  refine mul_le_mul_of_nonneg_right ((mul_le_of_le_one_left (by positivity) (inv_le_one_of_one_le₀
    (by exact_mod_cast k.factorial_pos))).trans ?_) (norm_nonneg _)
  exact (pow_le_pow_left₀ (norm_nonneg c) (by linarith) k).trans
    (pow_le_pow_right₀ (by linarith [norm_nonneg c]) (by simp at hk; omega))

end IsNilpotentSpace

section Exp

variable [CompleteSpace 𝔸] (C : 𝔸)

theorem exp_smul_add (a b : ℂ) : exp ((a + b) • C) = exp (a • C) * exp (b • C) := by
  let := NormedAlgebra.restrictScalars ℚ ℂ 𝔸
  rw [add_smul]
  exact exp_add_of_commute (((Commute.refl C).smul_left a).smul_right b)

theorem exp_neg_smul_mul (a : ℂ) : exp (-a • C) * exp (a • C) = 1 := by
  rw [← exp_smul_add, neg_add_cancel, zero_smul, exp_zero]

theorem exp_smul_mul_neg (a : ℂ) : exp (a • C) * exp (-a • C) = 1 := by
  rw [← exp_smul_add, add_neg_cancel, zero_smul, exp_zero]

theorem isUnit_exp_smul (a : ℂ) : IsUnit (exp (a • C)) :=
  ⟨⟨_, _, exp_smul_mul_neg C a, exp_neg_smul_mul C a⟩, rfl⟩

theorem hasDerivAt_exp_smul {l : ℝ → ℂ} {l' : ℂ} {t : ℝ} (hl : HasDerivAt l l' t) :
    HasDerivAt (fun u => exp (l u • C)) (l' • C * exp (l t • C)) t := by
  have := (hasDerivAt_exp_smul_const' (𝕂 := ℂ) C (l t)).scomp t hl
  simpa [Function.comp_def, smul_mul_assoc] using this

variable {C} {ω G : ℝ → 𝔸} {s : Set ℝ} {l l' : ℝ → ℂ}

/-- Removing the exponential of `l • C` from a solution. -/
theorem IsSolutionOn.gauge (h : IsSolutionOn ω G s) (hl : ∀ t ∈ s, HasDerivAt l (l' t) t) :
    IsSolutionOn (fun t => exp (-l t • C) * (ω t - l' t • C) * exp (l t • C))
      (fun t => exp (-l t • C) * G t) s := fun t ht => by
  have := (hasDerivAt_exp_smul C (l := fun t => -l t) (hl t ht).neg).mul (h t ht)
  refine this.congr_deriv ?_
  have hc : l' t • C * exp (-l t • C) = exp (-l t • C) * l' t • C :=
    ((((Commute.refl C).smul_right (-l t)).exp_right).smul_left (l' t)).eq
  simp only [neg_smul (l' t), neg_mul]
  rw [hc, mul_assoc (exp (-l t • C) * _), ← mul_assoc (exp (l t • C)), exp_smul_mul_neg, one_mul,
    mul_sub, sub_mul, neg_add_eq_sub, mul_assoc, mul_assoc]

/-- Restoring the exponential of `l • C`. -/
theorem IsSolutionOn.ungauge {Q : ℝ → 𝔸}
    (h : IsSolutionOn (fun t => exp (-l t • C) * (ω t - l' t • C) * exp (l t • C)) Q s)
    (hl : ∀ t ∈ s, HasDerivAt l (l' t) t) :
    IsSolutionOn ω (fun t => exp (l t • C) * Q t) s := fun t ht => by
  refine ((hasDerivAt_exp_smul C (hl t ht)).mul (h t ht)).congr_deriv ?_
  simp only [← mul_assoc]
  rw [exp_smul_mul_neg, one_mul, sub_mul, sub_mul, add_sub_cancel]

end Exp

theorem one_add_abs_log_pow_le (m : ℕ) {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    (1 + |Real.log t|) ^ m ≤ (1 + 2 * m : ℝ) ^ m * t ^ (-(1 / 2) : ℝ) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simpa using Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht ht1 (by norm_num)
  set a : ℝ := 1 / (2 * m) with ha
  have ha0 : 0 < a := by positivity
  have h1 : |Real.log t| * t ^ a ≤ 2 * m := by
    have := (Real.abs_log_mul_self_rpow_lt t a ht ht1 ha0).le
    rwa [abs_mul, abs_of_pos (Real.rpow_pos_of_pos ht a),
      show (1 : ℝ) / a = 2 * m by simp [ha]] at this
  have h2 : (1 + |Real.log t|) * t ^ a ≤ 1 + 2 * m := by
    rw [add_mul, one_mul]; exact add_le_add (Real.rpow_le_one ht.le ht1 ha0.le) h1
  have h3 : t ^ (-(1 / 2) : ℝ) = ((t ^ a) ^ m)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le, Real.rpow_neg ht.le]
    congr 2
    rw [ha]; field_simp
  rw [h3, ← div_eq_mul_inv, le_div_iff₀ (pow_pos (Real.rpow_pos_of_pos ht a) m), ← mul_pow]
  exact pow_le_pow_left₀ (by positivity) h2 m

variable [CompleteSpace 𝔸]

/-- Conjugation by `t ^ C` costs at most an inverse square root of `t`. -/
theorem IsNilpotentSpace.exists_norm_logConj_le (h : IsNilpotentSpace I n) {C : 𝔸} (hC : C ∈ I) :
    ∃ K, 0 ≤ K ∧ ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ r : 𝔸,
      ‖exp (-(Real.log t : ℂ) • C) * r * exp ((Real.log t : ℂ) • C)‖ ≤
        K * ‖r‖ * t ^ (-(1 / 2) : ℝ) := by
  set S := ∑ k ∈ Finset.range (n + 1), ‖C ^ k‖
  refine ⟨S ^ 2 * (1 + 2 * (2 * n : ℕ) : ℝ) ^ (2 * n), by positivity, fun t ht ht1 r => ?_⟩
  have hS := fun c => h.norm_exp_smul_le hC c
  calc _ ≤ (S * (1 + |Real.log t|) ^ n) * ‖r‖ * (S * (1 + |Real.log t|) ^ n) := by
        refine norm_mul_le_of_le (norm_mul_le_of_le ?_ le_rfl) ?_
        · simpa using hS (-(Real.log t : ℂ))
        · simpa using hS (Real.log t : ℂ)
    _ = S ^ 2 * ‖r‖ * (1 + |Real.log t|) ^ (2 * n) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left (one_add_abs_log_pow_le (2 * n) ht ht1)
        (by positivity)).trans_eq (by ring)

end Canon.NilpotentODE
