import Canon.Lemmas.StateIntegral.PhiContinuation
import Canon.Lemmas.StateIntegral.RootSums

/-!
# The continued integrand at a saddle point on the imaginary axis

At `X = ic`, `0 < c < 2π`, the exponent of the continued quantum dilogarithm is an expression in
`Li₂` and `log (1 - e^X)` at `z = e^X` minus the exponents of the two cyclic dilogarithms at
`e^(X/N)` and `e^(X/M)`. For `I_{1,2}` this identifies the residues at the two saddle points with
the summands of its evaluation.

## Main results

* `StateIntegral.exp_two_mul_leftExponent`: the square of the continuation through the cyclic
  dilogarithms.
* `StateIntegral.exp_leftExponent_eq_saddleSummand`: the summand at a saddle point.
-/

open Complex Finset

namespace StateIntegral

variable {M N : ℕ} {c : ℝ}

/-- The logarithms of the factors `1 - θ q ^ i` over a period add up to the principal logarithm
of `1 - θ ^ M`, for `θ` at angle `c / M` with `0 < c < 2π`. -/
theorem sum_log_one_sub_mul_pow (hM : 0 < M) (hMN : M.Coprime N) (hc0 : 0 < c)
    (hc1 : c < 2 * Real.pi) :
    ∑ i ∈ Icc 1 M, log (1 - exp ((c / M : ℝ) * I) * rootOfUnity N M ^ i) =
      log (1 - exp (c * I)) := by
  have hπ := Real.pi_pos
  have hq := isPrimitiveRoot_rootOfUnity hM hMN.symm
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hpow : exp ((c / M : ℝ) * I) ^ M = exp (c * I) := by
    rw [← exp_nat_mul]
    congr 1
    have : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
    push_cast
    field_simp
  have hne1 : exp (c * I) ≠ 1 := by
    intro e
    obtain ⟨n, hn⟩ := exp_eq_one_iff.1 e
    have h := congrArg Complex.im hn
    simp at h
    have h0 : (0 : ℝ) < n := by nlinarith
    have h1 : (n : ℝ) < 1 := by nlinarith
    norm_cast at h0 h1
    omega
  have hperm : ∀ F : ℕ → ℝ, ∑ i ∈ Icc 1 M, F (N * i % M) = ∑ i ∈ range M, F i := by
    intro F
    rw [← Nat.sum_range_mul_mod hM hMN.symm F]
    have e : ∑ i ∈ range (M + 1), F (N * i % M) =
        F (N * 0 % M) + ∑ i ∈ Icc 1 M, F (N * i % M) := by
      rw [Finset.range_eq_Ico, sum_eq_sum_Ico_succ_bot (Nat.succ_pos M), zero_add]
      rfl
    rw [sum_range_succ] at e
    simp only [Nat.mul_mod_left, mul_zero, Nat.zero_mod] at e
    linarith
  apply Complex.ext
  · simp only [re_sum, log_re]
    rw [← Real.log_prod, ← norm_prod]
    · congr 2
      rw [show ∏ i ∈ Icc 1 M, (1 - exp ((c / M : ℝ) * I) * rootOfUnity N M ^ i) =
          ∏ i ∈ range M, (1 - rootOfUnity N M ^ i * (exp ((c / M : ℝ) * I) * rootOfUnity N M)) by
        refine prod_nbij' (fun i => i - 1) (fun i => i + 1) ?_ ?_ ?_ ?_ fun i hi => ?_
        all_goals first
          | (intro i hi; simp only [mem_Icc, mem_range] at hi ⊢; omega)
          | skip
        simp only [mem_Icc] at hi
        nth_rw 1 [show i = i - 1 + 1 by omega]
        rw [pow_succ]
        ring,
        prod_one_sub_pow_mul hq hM, mul_pow, hq.pow_eq_one, mul_one, hpow]
    · intro i _
      refine norm_ne_zero_iff.2 (mul_comm (exp _) (rootOfUnity N M ^ i) ▸
        one_sub_mul_ne_zero (N := M) ?_ (hpow ▸ hne1))
      rw [← pow_mul, mul_comm, pow_mul, hq.pow_eq_one, one_pow]
  · rw [im_sum, im_log_one_sub_exp hc0 hc1]
    have him (i : ℕ) : (log (1 - exp ((c / M : ℝ) * I) * rootOfUnity N M ^ i)).im =
        (c / M + 2 * Real.pi * (N * i % M : ℕ) / M) / 2 - Real.pi / 2 := by
      have hr : ((N * i % M : ℕ) : ℝ) + 1 ≤ M := by exact_mod_cast Nat.mod_lt (N * i) hM
      have e : exp ((c / M : ℝ) * I) * rootOfUnity N M ^ i =
          exp (((c / M + 2 * Real.pi * (N * i % M : ℕ) / M : ℝ) : ℂ) * I) := by
        rw [rootOfUnity, ← exp_nat_mul, ← exp_add, exp_eq_exp_iff_exists_int]
        refine ⟨(N * i / M : ℕ), ?_⟩
        have hd : ((M * (N * i / M) + N * i % M : ℕ) : ℂ) = (N * i : ℕ) := by rw [Nat.div_add_mod]
        generalize N * i / M = d at hd ⊢
        generalize N * i % M = r at hd ⊢
        push_cast at hd ⊢
        have hd' : (N : ℂ) * i / M = d + r / M := by
          rw [← hd, add_div, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 hM.ne')]
        linear_combination (2 * (Real.pi : ℂ) * I) * hd'
      rw [e]
      refine im_log_one_sub_exp (by positivity) ?_
      rw [← add_div, div_lt_iff₀ hM']
      nlinarith
    simp only [him]
    rw [hperm fun r => (c / M + 2 * Real.pi * (r : ℝ) / M) / 2 - Real.pi / 2]
    have h2 := congrArg (fun x : ℤ => (x : ℝ)) (Nat.two_mul_sum_range M)
    push_cast at h2
    rw [show ∑ r ∈ range M, ((c / M + 2 * Real.pi * (r : ℝ) / M) / 2 - Real.pi / 2) =
        (c / M / 2 - Real.pi / 2) * M + Real.pi / M * ∑ r ∈ range M, (r : ℝ) by
      rw [mul_sum, show ∀ a : ℝ, a * M = ∑ _r ∈ range M, a by simp [mul_comm],
        ← sum_add_distrib]
      exact sum_congr rfl fun r _ => by ring]
    field_simp
    linear_combination Real.pi * h2

/-- The sum in the closed exponent at the reflected saddle point, through the cyclic
dilogarithm. -/
theorem exp_two_mul_rootVar_sum (hM : 0 < M) (hMN : M.Coprime N) (hc0 : 0 < c)
    (hc1 : c < 2 * Real.pi) :
    exp (2 * ∑ j ∈ Ico 1 M,
        log (1 - rootOfUnity N M ^ j * rootVar M N (-bandArg M N (c * I))) * ((j : ℂ) / M)) *
      exp (2 / M * log (1 - exp (c * I))) =
      cyclicDilogFull M (exp ((c / M : ℝ) * I)) (rootOfUnity N M) ^ 2 := by
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  have hq := isPrimitiveRoot_rootOfUnity hM hMN.symm
  have hv (j : ℕ) : rootOfUnity N M ^ j * rootVar M N (-bandArg M N (c * I)) =
      exp ((c / M : ℝ) * I) * rootOfUnity N M ^ (j + 1) := by
    have e : rootVar M N (-bandArg M N (c * I)) =
        exp ((c / M : ℝ) * I) * rootOfUnity N M := by
      rw [rootVar, bandArg, rootOfUnity, neg_mul, ← exp_add, ← exp_add, ← neg_one_mul,
        ← exp_pi_mul_I, ← exp_add]
      refine exp_eq_exp_iff_exists_int.2 ⟨1, ?_⟩
      push_cast
      field_simp
      ring
    rw [e, pow_succ]
    ring
  have hne (j : ℕ) : 1 - exp ((c / M : ℝ) * I) * rootOfUnity N M ^ j ≠ 0 := by
    rw [mul_comm]
    refine one_sub_mul_ne_zero (N := M)
      (by rw [← pow_mul, mul_comm, pow_mul, hq.pow_eq_one, one_pow]) ?_
    rw [← exp_nat_mul, show (M : ℂ) * ((c / M : ℝ) * I) = c * I by push_cast; field_simp]
    intro e
    obtain ⟨n, hn⟩ := exp_eq_one_iff.1 e
    have h := congrArg Complex.im hn
    simp at h
    have h0 : (0 : ℝ) < n := by nlinarith [Real.pi_pos]
    have h1 : (n : ℝ) < 1 := by nlinarith [Real.pi_pos]
    norm_cast at h0 h1
    omega
  rw [cyclicDilogFull_eq_exp hne, ← exp_nat_mul, ← exp_add,
    ← sum_log_one_sub_mul_pow hM hMN hc0 hc1]
  congr 1
  simp only [hv]
  have e1 : ∑ j ∈ Ico 1 M, log (1 - exp ((c / M : ℝ) * I) * rootOfUnity N M ^ (j + 1)) *
      ((j : ℂ) / M) =
      ∑ i ∈ Icc 1 M, ((i : ℂ) - 1) / M * log (1 - exp ((c / M : ℝ) * I) * rootOfUnity N M ^ i) := by
    have e2 : ∑ i ∈ Icc 1 M, ((i : ℂ) - 1) / M *
        log (1 - exp ((c / M : ℝ) * I) * rootOfUnity N M ^ i) =
        ∑ i ∈ Icc 2 M, ((i : ℂ) - 1) / M *
          log (1 - exp ((c / M : ℝ) * I) * rootOfUnity N M ^ i) := by
      refine (sum_subset (fun i hi => ?_) fun i hi hi' => ?_).symm
      · simp only [mem_Icc] at hi ⊢
        omega
      · obtain rfl : i = 1 := by
          simp only [mem_Icc] at hi hi'
          omega
        simp
    rw [e2]
    refine sum_nbij' (fun j => j + 1) (fun i => i - 1) ?_ ?_ ?_ ?_ fun j _ => ?_
    all_goals first
      | (intro i hi; simp only [mem_Icc, mem_Ico] at hi ⊢; omega)
      | skip
    push_cast
    ring
  rw [e1, mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  push_cast
  field_simp
  ring

/-- The square of the continued quantum dilogarithm times the Gaussian factor, at a point of the
imaginary axis, through the two cyclic dilogarithms. -/
theorem exp_two_mul_leftExponent (hM : 0 < M) (hN : 0 < N) (hMN : M.Coprime N) (hc0 : 0 < c)
    (hc1 : c < 2 * Real.pi) :
    exp (2 * leftExponent M N (c * I) -
        I * bandArg M N (c * I) ^ 2 / (4 * Real.pi * M * N)) *
      (cyclicDilogFull N (exp ((c / N : ℝ) * I)) (rootOfUnity M N) ^ 2 *
        cyclicDilogFull M (exp ((c / M : ℝ) * I)) (rootOfUnity N M) ^ 2) =
      exp (-(I * bandArg M N (c * I) ^ 2 / (4 * Real.pi * M * N)) +
        I / (Real.pi * M * N) *
          (bandArg M N (c * I) * log (1 - exp (c * I)) + dilog (exp (c * I))) +
        log (1 - exp (c * I)) * (2 + ((M : ℂ) + N) / (M * N))) := by
  have hb : bandArg N M (c * I) = bandArg M N (c * I) := by simp [bandArg, add_comm (M : ℂ) N]
  have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have h1 := exp_two_mul_rootVar_sum hM hMN hc0 hc1
  have h2 := exp_two_mul_rootVar_sum hN hMN.symm hc0 hc1
  rw [hb] at h2
  rw [← h1, ← h2, leftExponent, phiQuadratic, closedExponent, dualVar_neg_bandArg, ← exp_add,
    ← exp_add, ← exp_add, ← exp_add]
  congr 1
  generalize (∑ j ∈ Ico 1 M,
    log (1 - rootOfUnity N M ^ j * rootVar M N (-bandArg M N (c * I))) * ((j : ℂ) / M)) = SM
  generalize (∑ j ∈ Ico 1 N,
    log (1 - rootOfUnity M N ^ j * rootVar N M (-bandArg M N (c * I))) * ((j : ℂ) / N)) = SN
  field_simp
  ring

/-- At a saddle point of `I_{1,2}` on the imaginary axis the continued integrand is the summand of
the evaluation. -/
theorem exp_leftExponent_eq_saddleSummand (hM : 0 < M) (hN : 0 < N) (hMN : M.Coprime N)
    (hc : c = Real.pi / 3 ∨ c = 5 * Real.pi / 3) :
    -I * exp (2 * leftExponent M N (c * I) -
        I * bandArg M N (c * I) ^ 2 / (4 * Real.pi * M * N)) =
      exp (Real.pi * I * (2 + 3 * ((M : ℂ) + N + 1) ^ 2 - 6 * M * N) / (12 * M * N)) *
        (exp (I * rogersDilogAt (exp (c * I)) (c * I) / (Real.pi * M * N)) *
          (1 - exp (c * I)) ^ ((2 * (N : ℂ) + 1) * (2 * M + 1) / (2 * M * N))) /
        (cyclicDilogFull N (exp ((c / N : ℝ) * I)) (rootOfUnity M N) ^ 2 *
          cyclicDilogFull M (exp ((c / M : ℝ) * I)) (rootOfUnity N M) ^ 2) := by
  have hπ := Real.pi_pos
  have hπc : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 hπ.ne'
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have hc01 : 0 < c ∧ c < 2 * Real.pi := by
    rcases hc with rfl | rfl <;> constructor <;> linarith
  have h1 := one_sub_exp_pi_div_three_mul_I
  have hL : 1 - exp (c * I) ≠ 0 ∧
      -I * ((c : ℂ) * I) ^ 2 / (4 * Real.pi) + I * (c * I) * log (1 - exp (c * I)) / (2 * Real.pi) -
          I * Real.pi / 4 - log (1 - exp (c * I)) / 2 = 0 ∧
      (c : ℂ) * I / 2 - I * Real.pi / 2 - log (1 - exp (c * I)) = 0 := by
    rcases hc with rfl | rfl
    · rw [show ((Real.pi / 3 : ℝ) : ℂ) * I = Real.pi * I / 3 by push_cast; ring, h1,
        log_exp (by simp; linarith) (by simp; linarith)]
      refine ⟨exp_ne_zero _, ?_, by ring⟩
      field_simp
      ring_nf
      simp only [I_pow_three]
      ring
    · have e : exp (((5 * Real.pi / 3 : ℝ) : ℂ) * I) = exp (-(Real.pi : ℂ) * I / 3) :=
        exp_eq_exp_iff_exists_int.2 ⟨1, by push_cast; ring⟩
      have h2 : 1 - exp (-(Real.pi : ℂ) * I / 3) = exp (Real.pi * I / 3) := by
        linear_combination h1
      rw [e, h2, log_exp (by simp; linarith) (by simp; linarith)]
      refine ⟨exp_ne_zero _, ?_, by push_cast; ring⟩
      push_cast
      field_simp
      ring_nf
      simp only [I_pow_three]
      ring
  obtain ⟨hne, hL1, hL2⟩ := hL
  have key := exp_two_mul_leftExponent hM hN hMN hc01.1 hc01.2
  have hI : exp (Real.pi / 2 * I) = I := exp_pi_div_two_mul_I
  have hD0 := right_ne_zero_of_mul (key ▸ exp_ne_zero _)
  rw [eq_div_iff hD0, mul_assoc, key, cpow_def_of_ne_zero hne, ← exp_add, ← exp_add,
    rogersDilogAt]
  generalize log (1 - exp (c * I)) = L at hL1 hL2 ⊢
  generalize dilog (exp (c * I)) = D
  rw [bandArg, show ∀ a : ℂ, -I * exp a = exp (a + -(Real.pi / 2 * I)) from fun a => by
    rw [exp_add, exp_neg, hI, inv_I, mul_comm]]
  congr 1
  linear_combination (norm := skip) (1 / ((M : ℂ) * N)) * hL1 +
    (((M : ℂ) + N) / (M * N)) * hL2
  field_simp
  ring_nf
  simp only [I_sq, I_pow_three]
  ring

end StateIntegral
