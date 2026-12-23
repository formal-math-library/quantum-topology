import Canon.Lemmas.StateIntegral.StateSum
import Canon.Lemmas.StateIntegral.Volume
import Canon.Lemmas.NumberTheory.FloorSums

/-!
# The state sums of the figure-eight knot at its saddle points

For `A = 1`, `B = 2` the saddle points lie over `exp (±πi/3)`. On the unit circle the summand is
positive and, divided by the square of the modulus of the cyclic dilogarithm, runs through the
terms of the sum over roots `S_n(ω, ξ)`; the phases of the two cyclic dilogarithms are combined by
reciprocity of sums of residues. So the evaluation of `I_{1,2}` at the saddle points becomes the
evaluation of the figure-eight integral by sums over roots.

## Main results

* `StateIntegral.saddles_one_two`: the two saddle points.
* `StateIntegral.sum_summand_eq_sumNormSqCyclicDilog`: the sum over a period through `S_n(ω, ξ)`.
* `StateIntegral.saddleSum_eq_rootSums`: the sum over saddle points through `S_N` and `S_M`.
-/

open Complex Finset

namespace StateIntegral

variable {M N : ℕ} {u q ξ : ℂ}

/-- The two roots of `g(z) = 1` for `A = 1`, `B = 2`. -/
theorem gluingFunction_one_two_eq_one_iff (z : ℂ) :
    gluingFunction 1 2 z = 1 ↔
      z = exp (Real.pi * I / 3) ∨ z = exp (-Real.pi * I / 3) := by
  have hp := one_sub_exp_pi_div_three_mul_I
  have hm : exp (Real.pi * I / 3) * exp (-Real.pi * I / 3) = 1 := by
    rw [← exp_add, neg_mul, neg_div, add_neg_cancel, exp_zero]
  have hq : z ^ 2 - z + 1 = (z - exp (Real.pi * I / 3)) * (z - exp (-Real.pi * I / 3)) := by
    linear_combination (-z) * hp - hm
  rw [← sub_eq_zero (a := z), ← sub_eq_zero (a := z) (b := exp (-Real.pi * I / 3)),
    ← mul_eq_zero, ← hq, gluingFunction, pow_one]
  constructor
  · intro h
    have h1 : (1 - z) ^ 2 ≠ 0 := fun h0 => by simp [h0] at h
    rw [div_eq_one_iff_eq h1] at h
    linear_combination -h
  · intro h
    rw [div_eq_one_iff_eq]
    · linear_combination -h
    · intro h0
      have hz : z = 1 := by linear_combination -(pow_eq_zero_iff two_ne_zero).1 h0
      rw [hz] at h
      norm_num at h

/-- For `-1/6 < h < 0` the saddle points of `I_{1,2}` are `i/(6s)` and `5i/(6s)`. -/
theorem saddles_one_two {s h : ℝ} (hs : 0 < s) (h0 : -(1 / 6 : ℝ) < h) (h1 : h < 0) :
    saddles 1 2 s h = {I / (6 * s), 5 * I / (6 * s)} := by
  have hs' : (s : ℂ) ≠ 0 := ofReal_ne_zero.2 hs.ne'
  have key {w : ℂ} {c : ℝ} (hw : w = (c : ℂ) * I / (6 * s)) : s * w.im = c / 6 := by
    rw [hw, show (6 : ℂ) * s = ((6 * s : ℝ) : ℂ) by push_cast; ring, div_ofReal_im]
    simp
    field_simp
  ext w
  simp only [saddles, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
    gluingFunction_one_two_eq_one_iff]
  constructor
  · rintro ⟨hw | hw, hb0, hb1⟩
    all_goals
      obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 hw
      have hπ := Real.pi_pos
      have him := congrArg Complex.im hn
      simp at him
    · have hn0 : n = 0 := by
        have e : s * w.im = 1 / 6 + (n : ℝ) := by
          refine mul_left_cancel₀ (mul_ne_zero two_ne_zero hπ.ne') ?_
          linear_combination him
        have hlo : (-1 : ℝ) < n := by linarith
        have hhi : (n : ℝ) < 1 := by linarith
        norm_cast at hlo hhi
        omega
      left
      rw [eq_div_iff (mul_ne_zero (by norm_num) hs')]
      refine mul_left_cancel₀ (ofReal_ne_zero.2 hπ.ne') ?_
      rw [hn0] at hn
      push_cast at hn
      linear_combination 3 * hn
    · have hn0 : n = 1 := by
        have e : s * w.im = -(1 / 6) + (n : ℝ) := by
          refine mul_left_cancel₀ (mul_ne_zero two_ne_zero hπ.ne') ?_
          linear_combination him
        have hlo : (0 : ℝ) < n := by linarith
        have hhi : (n : ℝ) < 2 := by linarith
        norm_cast at hlo hhi
        omega
      right
      rw [eq_div_iff (mul_ne_zero (by norm_num) hs')]
      refine mul_left_cancel₀ (ofReal_ne_zero.2 hπ.ne') ?_
      rw [hn0] at hn
      push_cast at hn
      linear_combination 3 * hn
  · rintro (hw | hw)
    · have e := key (w := w) (c := 1) (by rw [hw]; push_cast; ring)
      refine ⟨Or.inl (congrArg exp ?_), by linarith, by linarith⟩
      rw [hw]
      field_simp
      norm_num
    · have e := key (w := w) (c := 5) (by rw [hw]; push_cast; ring)
      refine ⟨Or.inr (exp_eq_exp_iff_exists_int.2 ⟨1, ?_⟩), by linarith, by linarith⟩
      rw [hw]
      push_cast
      field_simp
      ring

/-- On the unit circle the gluing function for `A = 1`, `B = 2` is `‖1 - u‖ ^ (-2)`. -/
theorem gluingFunction_one_two_of_norm_eq_one (hu : ‖u‖ = 1) :
    gluingFunction 1 2 u = (((‖1 - u‖ ^ 2)⁻¹ : ℝ) : ℂ) := by
  rcases eq_or_ne u 1 with rfl | h1
  · simp [gluingFunction]
  have hu0 : u ≠ 0 := by rintro rfl; simp at hu
  have hc : (starRingEnd ℂ) u = u⁻¹ := (Complex.inv_eq_conj hu).symm
  have hn : ((‖1 - u‖ ^ 2 : ℝ) : ℂ) = (1 - u) * (1 - u⁻¹) := by
    rw [← hc, ← map_one (starRingEnd ℂ), ← map_sub, map_one, mul_conj, Complex.normSq_eq_norm_sq]
  rw [ofReal_inv, hn, gluingFunction, pow_one]
  have h2 : 1 - u ≠ 0 := sub_ne_zero.2 (Ne.symm h1)
  rw [div_eq_iff (pow_ne_zero 2 h2), show (1 - u) * (1 - u⁻¹) = (1 - u) ^ 2 * (-u⁻¹) by
    field_simp; ring, mul_inv, mul_comm _ ((1 - u) ^ 2), ← mul_assoc,
    mul_inv_cancel₀ (pow_ne_zero 2 h2), one_mul, inv_neg, inv_inv]

/-- The product in `S_n(ω, ξ)` as an exponential. -/
theorem prod_norm_rpow_eq_exp (hne : ∀ j : ℕ, 1 - ξ ^ j * u ≠ 0) :
    ∏ j ∈ Ico 1 N, ‖1 - ξ ^ j * u‖ ^ (2 * (j : ℝ) / N) =
      Real.exp (2 / N * ∑ j ∈ range N, (j : ℝ) * Real.log ‖1 - ξ ^ j * u‖) := by
  rw [mul_sum, Real.exp_sum]
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  rw [Finset.range_eq_Ico, ← Finset.insert_Ico_add_one_left_eq_Ico hN, prod_insert (by simp)]
  simp only [CharP.cast_eq_zero, zero_mul, mul_zero, Real.exp_zero, one_mul, zero_add]
  refine prod_congr rfl fun j _ => ?_
  rw [Real.rpow_def_of_pos (norm_pos_iff.2 (hne j))]
  congr 1
  ring

/-- The logarithms of the factors `‖1 - ξ ^ j u‖` over a period add up to `log ‖1 - u ^ N‖`. -/
theorem sum_log_norm_one_sub (hN : 0 < N) (hξ : IsPrimitiveRoot ξ N)
    (hne : ∀ j : ℕ, 1 - ξ ^ j * u ≠ 0) :
    ∑ j ∈ range N, Real.log ‖1 - ξ ^ j * u‖ = Real.log ‖1 - u ^ N‖ := by
  have h := Hyperbolic.pow_sub_pow_eq_prod_range hN hξ 1 u
  rw [one_pow] at h
  rw [h, norm_prod, Real.log_prod fun j _ => norm_ne_zero_iff.2 (hne j)]

/-- A factor `1 - ζ u` with `ζ ^ N = 1` does not vanish when `u ^ N ≠ 1`. -/
theorem one_sub_mul_ne_zero {ζ : ℂ} (hζ : ζ ^ N = 1) (hu1 : u ^ N ≠ 1) : 1 - ζ * u ≠ 0 := by
  intro h
  apply hu1
  have h' : ζ * u = 1 := by linear_combination -h
  have := congrArg (· ^ N) h'
  rwa [mul_pow, hζ, one_mul, one_pow] at this

/-- The product in `S_n(ω, ξ)` changes by `‖1 - u‖²` from `u` to `ξ u`. -/
theorem prod_norm_rpow_mul (hN : 0 < N) (hξ : IsPrimitiveRoot ξ N) (hu1 : u ^ N ≠ 1)
    (hω : ‖1 - u ^ N‖ = 1) :
    ∏ j ∈ Ico 1 N, ‖1 - ξ ^ j * (ξ * u)‖ ^ (2 * (j : ℝ) / N) =
      ‖1 - u‖ ^ 2 * ∏ j ∈ Ico 1 N, ‖1 - ξ ^ j * u‖ ^ (2 * (j : ℝ) / N) := by
  have hξu (j : ℕ) : (ξ ^ j) ^ N = 1 := by rw [← pow_mul, mul_comm, pow_mul, hξ.pow_eq_one, one_pow]
  have hne : ∀ j : ℕ, 1 - ξ ^ j * u ≠ 0 := fun j => one_sub_mul_ne_zero (hξu j) hu1
  have e (j : ℕ) : ξ ^ j * (ξ * u) = ξ ^ (j + 1) * u := by ring
  have hne' : ∀ j : ℕ, 1 - ξ ^ j * (ξ * u) ≠ 0 := fun j => e j ▸ hne (j + 1)
  have h0 : (0 : ℝ) < ‖1 - u‖ := norm_pos_iff.2 (by simpa using hne 0)
  rw [prod_norm_rpow_eq_exp hne, prod_norm_rpow_eq_exp hne', ← Real.exp_log (pow_pos h0 2),
    ← Real.exp_add, Real.log_pow]
  simp only [e]
  congr 1
  have hs := sum_log_norm_one_sub hN hξ hne
  rw [hω, Real.log_one] at hs
  have hlast : ξ ^ N * u = u := by rw [hξ.pow_eq_one, one_mul]
  have h1 := sum_range_succ (fun j : ℕ => (j : ℝ) * Real.log ‖1 - ξ ^ j * u‖) N
  have h2 := sum_range_succ (fun j : ℕ => Real.log ‖1 - ξ ^ j * u‖) N
  rw [sum_range_succ'] at h1 h2
  simp only [Nat.cast_add, Nat.cast_one, add_mul, one_mul, sum_add_distrib, hlast,
    CharP.cast_eq_zero, zero_mul, add_zero] at h1 h2
  simp only [pow_zero, one_mul] at h2
  have hN' : (N : ℝ) ≠ 0 := by positivity
  have hshift : ∑ j ∈ range N, (j : ℝ) * Real.log ‖1 - ξ ^ (j + 1) * u‖ =
      (∑ j ∈ range N, (j : ℝ) * Real.log ‖1 - ξ ^ j * u‖) + N * Real.log ‖1 - u‖ := by linarith
  rw [hshift, mul_add, ← mul_assoc, div_mul_cancel₀ _ hN']
  push_cast
  ring

/-- The summand on the unit circle runs through the terms of `S_n(ω, ξ)`. -/
theorem summand_mul_prod_norm_rpow (hN : 0 < N) (hq : IsPrimitiveRoot q N) (hu : ‖u‖ = 1)
    (hu1 : u ^ N ≠ 1) (hω : ‖1 - u ^ N‖ = 1) (k : ℕ) :
    summand 1 2 u q k * ((∏ j ∈ Ico 1 N, ‖1 - q⁻¹ ^ j * u‖ ^ (2 * (j : ℝ) / N) : ℝ) : ℂ) =
      ((∏ j ∈ Ico 1 N, ‖1 - q⁻¹ ^ j * (u * q ^ k)‖ ^ (2 * (j : ℝ) / N) : ℝ) : ℂ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hv : ‖u * q ^ (k + 1)‖ = 1 := by
      rw [norm_mul, norm_pow, hu, hq.norm'_eq_one hN.ne', one_pow, one_mul]
    have hvN : (u * q ^ (k + 1)) ^ N = u ^ N := by
      rw [mul_pow, ← pow_mul, mul_comm (k + 1), pow_mul, hq.pow_eq_one, one_pow, mul_one]
    have hstep := prod_norm_rpow_mul hN hq.inv (u := u * q ^ (k + 1)) (hvN ▸ hu1) (hvN ▸ hω)
    have e : q⁻¹ * (u * q ^ (k + 1)) = u * q ^ k := by
      field_simp [hq.ne_zero hN.ne']
      ring
    rw [e] at hstep
    have h0 : (0 : ℝ) < ‖1 - u * q ^ (k + 1)‖ :=
      norm_pos_iff.2 (sub_ne_zero.2 fun h => hu1 (by rw [← hvN, ← h, one_pow]))
    rw [summand_natCast] at ih ⊢
    rw [prod_range_succ, mul_comm (∏ i ∈ range k, _), mul_assoc, ih,
      gluingFunction_one_two_of_norm_eq_one hv, ← ofReal_mul, hstep, ← mul_assoc,
      inv_mul_cancel₀ (pow_pos h0 2).ne', one_mul]

/-- The squared modulus of the cyclic dilogarithm as a product of real powers. -/
theorem norm_cyclicDilog_sq (n : ℕ) (x ξ : ℂ) :
    ‖cyclicDilog n x ξ‖ ^ 2 = ∏ j ∈ Ico 1 n, ‖1 - ξ ^ j * x‖ ^ (2 * (j : ℝ) / n) := by
  rw [cyclicDilog, norm_prod, ← prod_pow]
  refine prod_congr rfl fun j _ => ?_
  rw [show ((j : ℂ) / n) = (((j : ℝ) / n : ℝ) : ℂ) by push_cast; ring, norm_cpow_real,
    ← Real.rpow_natCast (_ ^ _) 2, ← Real.rpow_mul (norm_nonneg _)]
  congr 1
  push_cast
  ring

/-- The sum over roots as a sum over the powers of a primitive root of unity. -/
theorem sumNormSqCyclicDilog_eq_sum_range (hN : 0 < N) (hq : IsPrimitiveRoot q N) (hu : u ≠ 0) :
    sumNormSqCyclicDilog N (u ^ N) ξ =
      ∑ k ∈ range N, ∏ j ∈ Ico 1 N, ‖1 - ξ ^ j * (u * q ^ k)‖ ^ (2 * (j : ℝ) / N) := by
  have himg : Polynomial.nthRootsFinset N (u ^ N) = (range N).image (fun k => u * q ^ k) := by
    ext z
    rw [Polynomial.mem_nthRootsFinset hN, mem_image]
    have : NeZero N := ⟨hN.ne'⟩
    constructor
    · intro hz
      obtain ⟨i, hi, hiz⟩ := hq.eq_pow_of_pow_eq_one (ξ := z / u)
        (by rw [div_pow, hz, div_self (pow_ne_zero N hu)])
      exact ⟨i, mem_range.2 hi, by rw [hiz, mul_div_cancel₀ z hu]⟩
    · rintro ⟨i, -, rfl⟩
      rw [mul_pow, ← pow_mul, mul_comm i, pow_mul, hq.pow_eq_one, one_pow, mul_one]
  simp only [sumNormSqCyclicDilog, norm_cyclicDilog_sq, himg]
  rw [sum_image]
  intro i hi j hj h
  exact hq.pow_inj (mem_range.1 hi) (mem_range.1 hj) (mul_left_cancel₀ hu h)

/-- Off its zeros the variant of the cyclic dilogarithm is an exponential. -/
theorem cyclicDilogFull_eq_exp (hne : ∀ j : ℕ, 1 - u * q ^ j ≠ 0) :
    cyclicDilogFull N u q = exp (∑ j ∈ Icc 1 N, (j : ℂ) / N * log (1 - u * q ^ j)) := by
  rw [cyclicDilogFull, exp_sum]
  exact prod_congr rfl fun j _ => by rw [cpow_def_of_ne_zero (hne j), mul_comm]

/-- The sum of the summands over a period is the square of the cyclic dilogarithm times the sum
over roots, up to the phase of that square. -/
theorem sum_summand_eq_sumNormSqCyclicDilog (hN : 0 < N) (hq : IsPrimitiveRoot q N) (hu : ‖u‖ = 1)
    (hu1 : u ^ N ≠ 1) (hω : ‖1 - u ^ N‖ = 1) :
    ∑ k ∈ range N, summand 1 2 u q k =
      cyclicDilogFull N u q ^ 2 *
        exp (-(((2 / N * ∑ j ∈ Icc 1 N, (j : ℝ) * (log (1 - u * q ^ j)).im : ℝ) : ℂ) * I)) *
        (sumNormSqCyclicDilog N (u ^ N) q⁻¹ : ℂ) := by
  have hu0 : u ≠ 0 := by rintro rfl; simp at hu
  have hne : ∀ j : ℕ, 1 - u * q ^ j ≠ 0 := fun j => by
    rw [mul_comm]
    exact one_sub_mul_ne_zero (by rw [← pow_mul, mul_comm, pow_mul, hq.pow_eq_one, one_pow]) hu1
  have hne' : ∀ j : ℕ, 1 - q⁻¹ ^ j * u ≠ 0 := fun j =>
    one_sub_mul_ne_zero (by rw [← pow_mul, mul_comm, pow_mul, hq.inv.pow_eq_one, one_pow]) hu1
  have hrefl : ∑ j ∈ Icc 1 N, (j : ℝ) * Real.log ‖1 - u * q ^ j‖ =
      ∑ i ∈ range N, ((N : ℝ) - i) * Real.log ‖1 - q⁻¹ ^ i * u‖ := by
    refine sum_nbij' (fun j => N - j) (fun i => N - i) ?_ ?_ ?_ ?_ fun j hj => ?_
    · intro j hj
      simp only [mem_Icc, mem_range] at hj ⊢
      omega
    · intro j hj
      simp only [mem_Icc, mem_range] at hj ⊢
      omega
    · intro j hj
      simp only [mem_Icc] at hj
      omega
    · intro j hj
      simp only [mem_range] at hj
      omega
    · simp only [mem_Icc] at hj
      rw [Nat.cast_sub hj.2, sub_sub_cancel]
      congr 3
      rw [inv_pow, mul_comm u]
      congr 2
      exact eq_inv_of_mul_eq_one_left
        (by rw [← pow_add, Nat.add_sub_cancel' hj.2, hq.pow_eq_one])
  have hs := sum_log_norm_one_sub hN hq.inv hne'
  rw [hω, Real.log_one] at hs
  have hD : cyclicDilogFull N u q ^ 2 *
      exp (-(((2 / N * ∑ j ∈ Icc 1 N, (j : ℝ) * (log (1 - u * q ^ j)).im : ℝ) : ℂ) * I)) *
        ((∏ j ∈ Ico 1 N, ‖1 - q⁻¹ ^ j * u‖ ^ (2 * (j : ℝ) / N) : ℝ) : ℂ) = 1 := by
    rw [cyclicDilogFull_eq_exp hne, prod_norm_rpow_eq_exp hne', ofReal_exp, ← exp_nat_mul,
      ← exp_add, ← exp_add, exp_eq_one_iff]
    refine ⟨0, ?_⟩
    rw [Int.cast_zero, zero_mul]
    have hRe : 2 / (N : ℝ) * ∑ j ∈ Icc 1 N, (j : ℝ) * Real.log ‖1 - u * q ^ j‖ +
        2 / N * ∑ j ∈ range N, (j : ℝ) * Real.log ‖1 - q⁻¹ ^ j * u‖ = 0 := by
      rw [hrefl, ← mul_add, ← sum_add_distrib]
      simp only [sub_mul, sub_add_cancel, ← mul_sum, hs, mul_zero]
    have hsplit : ((2 : ℕ) : ℂ) * ∑ j ∈ Icc 1 N, (j : ℂ) / N * log (1 - u * q ^ j) =
        ((2 / N * ∑ j ∈ Icc 1 N, (j : ℝ) * Real.log ‖1 - u * q ^ j‖ : ℝ) : ℂ) +
          ((2 / N * ∑ j ∈ Icc 1 N, (j : ℝ) * (log (1 - u * q ^ j)).im : ℝ) : ℂ) * I := by
      push_cast
      simp only [mul_sum, sum_mul, ← sum_add_distrib]
      refine sum_congr rfl fun j _ => ?_
      conv_lhs => rw [← re_add_im (log (1 - u * q ^ j)), log_re]
      ring
    rw [hsplit]
    have hc := congrArg (fun r : ℝ => (r : ℂ)) hRe
    simp only [ofReal_add, ofReal_zero] at hc
    linear_combination hc
  have hW : ((∏ j ∈ Ico 1 N, ‖1 - q⁻¹ ^ j * u‖ ^ (2 * (j : ℝ) / N) : ℝ) : ℂ) ≠ 0 :=
    right_ne_zero_of_mul_eq_one hD
  refine mul_right_cancel₀ hW ?_
  rw [sum_mul, mul_right_comm _ ((sumNormSqCyclicDilog N (u ^ N) q⁻¹ : ℝ) : ℂ), hD, one_mul,
    sumNormSqCyclicDilog_eq_sum_range hN hq hu0, ofReal_sum]
  exact sum_congr rfl fun k _ => summand_mul_prod_norm_rpow hN hq hu hu1 hω k

/-- The argument of `1 - exp (iφ)` for `0 < φ < 2π`. -/
theorem im_log_one_sub_exp {φ : ℝ} (h0 : 0 < φ) (h1 : φ < 2 * Real.pi) :
    (log (1 - exp (φ * I))).im = φ / 2 - Real.pi / 2 := by
  have hs : 0 < Real.sin (φ / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have e : 1 - exp (φ * I) =
      ((2 * Real.sin (φ / 2) : ℝ) : ℂ) * exp (((φ / 2 - Real.pi / 2 : ℝ) : ℂ) * I) := by
    have h2 : exp (((Real.pi / 2 : ℝ) : ℂ) * I) = I := by
      push_cast
      exact exp_pi_div_two_mul_I
    rw [ofReal_sub, sub_mul, exp_sub, h2, ofReal_mul, ofReal_ofNat, ofReal_sin, Complex.sin,
      show (φ : ℂ) * I = ((φ / 2 : ℝ) : ℂ) * I + ((φ / 2 : ℝ) : ℂ) * I by push_cast; ring,
      exp_add, neg_mul, exp_neg]
    field_simp [I_ne_zero]
  rw [e, log_ofReal_mul (by positivity) (exp_ne_zero _), add_im, ofReal_im, zero_add,
    log_exp (by simp; linarith) (by simp; linarith)]
  simp

/-- The phase of the cyclic dilogarithm at a root of `exp (±πi/3)`. -/
theorem sum_mul_im_log (hN : 0 < N) {a : ℝ} (ha : 0 < a) (ha' : a < 2 * Real.pi / N) :
    2 / N * ∑ j ∈ Icc 1 N, (j : ℝ) * (log (1 - exp (a * I) * rootOfUnity M N ^ j)).im =
      (a - Real.pi) * (N + 1) / 2 +
        2 * Real.pi * (∑ j ∈ range N, (j : ℝ) * (M * j % N : ℕ)) / N ^ 2 := by
  have hπ := Real.pi_pos
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have him (j : ℕ) : (log (1 - exp (a * I) * rootOfUnity M N ^ j)).im =
      (a + 2 * Real.pi * (M * j % N : ℕ) / N) / 2 - Real.pi / 2 := by
    have hr : ((M * j % N : ℕ) : ℝ) + 1 ≤ N := by exact_mod_cast Nat.mod_lt (M * j) hN
    have e : exp (a * I) * rootOfUnity M N ^ j =
        exp (((a + 2 * Real.pi * (M * j % N : ℕ) / N : ℝ) : ℂ) * I) := by
      rw [rootOfUnity, ← exp_nat_mul, ← exp_add, exp_eq_exp_iff_exists_int]
      refine ⟨(M * j / N : ℕ), ?_⟩
      have hd : ((N * (M * j / N) + M * j % N : ℕ) : ℂ) = (M * j : ℕ) := by rw [Nat.div_add_mod]
      generalize M * j / N = d at hd ⊢
      generalize M * j % N = r at hd ⊢
      push_cast at hd ⊢
      have hd' : (M : ℂ) * j / N = d + r / N := by
        rw [← hd, add_div, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 hN.ne')]
      linear_combination (2 * (Real.pi : ℂ) * I) * hd'
    rw [e]
    refine im_log_one_sub_exp (by positivity) ?_
    rw [lt_div_iff₀ hN'] at ha'
    rw [← sub_pos]
    have : 0 < 2 * Real.pi - a - 2 * Real.pi * (M * j % N : ℕ) / N := by
      rw [show 2 * Real.pi - a - 2 * Real.pi * (M * j % N : ℕ) / N =
        (2 * Real.pi * (N - 1 - (M * j % N : ℕ)) + (2 * Real.pi - a * N)) / N by field_simp; ring]
      exact div_pos (by nlinarith) hN'
    linarith
  simp only [him]
  have hI : ∑ j ∈ Icc 1 N, (j : ℝ) * (M * j % N : ℕ) =
      ∑ j ∈ range N, (j : ℝ) * (M * j % N : ℕ) := by
    rw [show ∑ j ∈ Icc 1 N, (j : ℝ) * (M * j % N : ℕ) =
      ∑ j ∈ range (N + 1), (j : ℝ) * (M * j % N : ℕ) from ?_, sum_range_succ, Nat.mul_mod_left]
    · simp
    · refine sum_subset (fun j hj => ?_) fun j hj hj' => ?_
      · simp only [mem_Icc, mem_range] at hj ⊢
        omega
      · have : j = 0 := by
          simp only [mem_Icc, mem_range] at hj hj'
          omega
        simp [this]
  have hJ : 2 * ∑ j ∈ Icc 1 N, (j : ℝ) = N * (N + 1) := by
    have e : ∑ j ∈ range (N + 1), (j : ℝ) = ∑ j ∈ Icc 1 N, (j : ℝ) := by
      refine (sum_subset (fun j hj => ?_) fun j hj hj' => ?_).symm
      · simp only [mem_Icc, mem_range] at hj ⊢
        omega
      · have : j = 0 := by
          simp only [mem_Icc, mem_range] at hj hj'
          omega
        simp [this]
    have h := congrArg (fun x : ℤ => (x : ℝ)) (Nat.two_mul_sum_range (N + 1))
    push_cast at h
    rw [← e]
    linear_combination h
  rw [show ∑ j ∈ Icc 1 N, (j : ℝ) * ((a + 2 * Real.pi * (M * j % N : ℕ) / N) / 2 - Real.pi / 2) =
      (a - Real.pi) / 2 * ∑ j ∈ Icc 1 N, (j : ℝ) +
        Real.pi / N * ∑ j ∈ Icc 1 N, (j : ℝ) * (M * j % N : ℕ) by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun j _ => by ring, hI]
  field_simp
  linear_combination (N : ℝ) * (a - Real.pi) * hJ

/-- The state sum at a root of `exp (±πi/3)` through the two sums over roots. -/
theorem stateSum_div_cyclicDilogFull (hM : 0 < M) (hN : 0 < N) (hMN : M.Coprime N) {P Q : ℤ}
    (hPQ : (M : ℤ) * P + N * Q = 1) {c : ℝ} (hc0 : 0 < c) (hc1 : c < 2 * Real.pi) {z : ℂ}
    (hz : exp (c * I) = z) (hz1 : z ≠ 1) (hg : gluingFunction 1 2 z = 1) (hω : ‖1 - z‖ = 1) :
    stateSum 1 2 M N P Q (exp ((c / N : ℝ) * I)) (exp ((c / M : ℝ) * I)) /
        (cyclicDilogFull N (exp ((c / N : ℝ) * I)) (rootOfUnity M N) ^ 2 *
          cyclicDilogFull M (exp ((c / M : ℝ) * I)) (rootOfUnity N M) ^ 2) =
      exp (I * (5 * Real.pi / 2 - c * (1 + 1 / (2 * N) + 1 / (2 * M)) -
          Real.pi * ((M : ℂ) ^ 2 + N ^ 2 + 1) / (6 * M * N))) *
        (sumNormSqCyclicDilog N z (rootOfUnity M N)⁻¹ : ℂ) *
        (sumNormSqCyclicDilog M z (rootOfUnity N M)⁻¹ : ℂ) := by
  have hMc : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have hxN : exp ((c / N : ℝ) * I) ^ N = z := by
    rw [← hz, ← exp_nat_mul]
    congr 1
    push_cast
    field_simp
  have hyM : exp ((c / M : ℝ) * I) ^ M = z := by
    rw [← hz, ← exp_nat_mul]
    congr 1
    push_cast
    field_simp
  have hq := isPrimitiveRoot_rootOfUnity hN hMN
  have hq' := isPrimitiveRoot_rootOfUnity hM hMN.symm
  have hD : ∀ {n : ℕ} {v p : ℂ}, IsPrimitiveRoot p n → v ^ n ≠ 1 →
      cyclicDilogFull n v p ≠ 0 := fun {n v p} hp hv => by
    rw [cyclicDilogFull_eq_exp fun j => by
      rw [mul_comm]
      exact one_sub_mul_ne_zero (by rw [← pow_mul, mul_comm, pow_mul, hp.pow_eq_one, one_pow]) hv]
    exact exp_ne_zero _
  rw [stateSum_eq_mul hM hN hMN hPQ (hxN.trans hyM.symm) (exp_ne_zero _) (hxN.symm ▸ hz1)
      (hxN.symm ▸ hg),
    sum_summand_eq_sumNormSqCyclicDilog hN hq (norm_exp_ofReal_mul_I _) (hxN.symm ▸ hz1)
      (hxN.symm ▸ hω),
    sum_summand_eq_sumNormSqCyclicDilog hM hq' (norm_exp_ofReal_mul_I _) (hyM.symm ▸ hz1)
      (hyM.symm ▸ hω),
    hxN, hyM]
  have hd1 := hD hq (v := exp ((c / N : ℝ) * I)) (hxN.symm ▸ hz1)
  have hd2 := hD hq' (v := exp ((c / M : ℝ) * I)) (hyM.symm ▸ hz1)
  rw [sum_mul_im_log hN (by positivity)
      ((div_lt_div_iff_of_pos_right (by exact_mod_cast hN)).2 hc1),
    sum_mul_im_log hM (by positivity) ((div_lt_div_iff_of_pos_right (by exact_mod_cast hM)).2 hc1)]
  have key (r₁ r₂ : ℂ) (e₁ e₂ : ℂ) (S₁ S₂ : ℂ) (h₁ : r₁ ≠ 0) (h₂ : r₂ ≠ 0) :
      r₁ * exp e₁ * S₁ * (r₂ * exp e₂ * S₂) / (r₁ * r₂) = exp (e₁ + e₂) * S₁ * S₂ := by
    rw [exp_add]
    field_simp
  rw [key _ _ _ _ _ _ (pow_ne_zero 2 hd1) (pow_ne_zero 2 hd2)]
  congr 3
  have hrec := congrArg (fun x : ℤ => (x : ℂ)) (Nat.sum_range_mul_mod_reciprocity hN hMN)
  simp only [Int.cast_mul, Int.cast_add, Int.cast_pow, Int.cast_sum, Int.cast_natCast,
    Int.cast_ofNat, Int.cast_one] at hrec
  push_cast
  field_simp
  linear_combination (-2 * (Real.pi : ℂ)) * hrec

/-- The finite evaluation of `I_{1,2}` at its two saddle points, times the factor relating it to
the integral of the figure-eight knot, through the sums over roots of `exp (±πi/3)`. -/
theorem saddleSum_eq_rootSums (hM : 0 < M) (hN : 0 < N) (hMN : M.Coprime N) {P Q : ℤ}
    (hPQ : (M : ℤ) * P + N * Q = 1) {h : ℝ} (h0 : -(1 / 6 : ℝ) < h) (h1 : h < 0) :
    let b : ℝ := √((M : ℝ) / N)
    let s : ℝ := √((M : ℝ) * N)
    let V : ℝ := 2 * (dilog (exp (Real.pi * I / 3))).im
    let ζN : ℂ := exp (-2 * Real.pi * I * M / N)
    let ζM : ℂ := exp (-2 * Real.pi * I * N / M)
    let ωp : ℂ := exp (Real.pi * I / 3)
    let ωm : ℂ := exp (-Real.pi * I / 3)
    exp (-(Real.pi * I * ((b : ℂ) ^ 2 + ((b : ℂ) ^ 2)⁻¹) / 12)) *
        (exp (Real.pi * I * (2 + 3 * ((M : ℂ) + N + 1) ^ 2 - 6 * M * N) / (12 * M * N)) *
            (s : ℂ)⁻¹ *
            ∑ᶠ w ∈ saddles 1 2 s h,
              let z : ℂ := exp (2 * Real.pi * s * w)
              let θp : ℂ := exp (2 * Real.pi * b * w)
              let θm : ℂ := exp (2 * Real.pi * w / b)
              exp (I * rogersDilogAt z (2 * Real.pi * s * w) / (Real.pi * M * N)) *
                  (1 - z) ^ ((2 * (N : ℂ) + 1) * (2 * M + 1) / (2 * M * N)) /
                ((1 + 2 * z / (1 - z)) * cyclicDilogFull N θp (rootOfUnity M N) ^ 2 *
                  cyclicDilogFull M θm (rootOfUnity N M) ^ 2) *
                stateSum 1 2 M N P Q θp θm) =
      ((((3 : ℝ) * M * N).sqrt)⁻¹ *
        (Real.exp (V / (2 * Real.pi * M * N)) * sumNormSqCyclicDilog N ωm ζN *
            sumNormSqCyclicDilog M ωm ζM -
          Real.exp (-(V / (2 * Real.pi * M * N))) * sumNormSqCyclicDilog N ωp ζN *
            sumNormSqCyclicDilog M ωp ζM) : ℝ) := by
  intro b s V ζN ζM ωp ωm
  have hπ := Real.pi_pos
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hMc : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have hb : 0 < b := by positivity
  have hs : 0 < s := by positivity
  have hb2 : (b : ℂ) ^ 2 = (M : ℂ) / N := by
    rw [← ofReal_pow, Real.sq_sqrt (by positivity)]
    push_cast
    rfl
  have hbN : (N : ℝ) * b = s := by
    refine ((Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).2 ?_).symm
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    field_simp
  have hbM : (M : ℝ) = b * s := by
    rw [← hbN, mul_left_comm, ← pow_two, Real.sq_sqrt (by positivity)]
    field_simp
  have hζN : (rootOfUnity M N)⁻¹ = ζN := by
    rw [rootOfUnity, ← exp_neg]
    congr 1
    ring
  have hζM : (rootOfUnity N M)⁻¹ = ζM := by
    rw [rootOfUnity, ← exp_neg]
    congr 1
    ring
  have hne : (I / (6 * s) : ℂ) ≠ 5 * I / (6 * s) := by
    intro e
    have h4 : 4 * I / (6 * (s : ℂ)) = 0 := by linear_combination -e
    simp [hs.ne'] at h4
  rw [saddles_one_two hs h0 h1, finsum_mem_pair hne]
  -- the two values of `θ` and of the logarithm of `z`
  have hval (c : ℝ) (k : ℂ) (hk : k = 3 * c / Real.pi) :
      2 * Real.pi * s * (k * I / (6 * s)) = c * I ∧
      2 * Real.pi * b * (k * I / (6 * s)) = ((c / N : ℝ) : ℂ) * I ∧
      2 * Real.pi * (k * I / (6 * s)) / b = ((c / M : ℝ) : ℂ) * I := by
    subst hk
    have hπc : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 hπ.ne'
    have hbc : (b : ℂ) ≠ 0 := ofReal_ne_zero.2 hb.ne'
    have hsc : (s : ℂ) ≠ 0 := ofReal_ne_zero.2 hs.ne'
    have e1 := congrArg (fun r : ℝ => (r : ℂ)) hbN
    have e2 := congrArg (fun r : ℝ => (r : ℂ)) hbM
    push_cast at e1 e2 ⊢
    refine ⟨?_, ?_, ?_⟩ <;> field_simp
    · ring
    · linear_combination 6 * (c : ℂ) * e1
    · linear_combination 6 * (c : ℂ) * e2
  obtain ⟨u1, u2, u3⟩ := hval (Real.pi / 3) 1 (by push_cast; field_simp [ofReal_ne_zero.2 hπ.ne'])
  obtain ⟨v1, v2, v3⟩ :=
    hval (5 * Real.pi / 3) 5 (by push_cast; field_simp [ofReal_ne_zero.2 hπ.ne'])
  rw [one_mul] at u1 u2 u3
  have hzp : exp ((Real.pi / 3 : ℝ) * I) = ωp := congrArg exp (by push_cast; ring)
  have hzm : exp ((5 * Real.pi / 3 : ℝ) * I) = ωm := by
    rw [exp_eq_exp_iff_exists_int]
    exact ⟨1, by push_cast; ring⟩
  simp only [u1, u2, u3, v1, v2, v3, hzp, hzm]
  rw [show ((Real.pi / 3 : ℝ) : ℂ) * I = Real.pi * I / 3 by push_cast; ring,
    show ((5 * Real.pi / 3 : ℝ) : ℂ) * I = 5 * Real.pi * I / 3 by push_cast; ring,
    rogersDilogAt_sixth, rogersDilogAt_five_sixths]
  have hp1 : 1 - ωp = ωm := one_sub_exp_pi_div_three_mul_I
  have hm1 : 1 - ωm = ωp := by linear_combination hp1
  have hωp0 : ωp ≠ 0 := exp_ne_zero _
  have hωm0 : ωm ≠ 0 := exp_ne_zero _
  have hdiff : ωp - ωm = (√3 : ℝ) * I := by
    simp only [ωp, ωm]
    rw [show (Real.pi : ℂ) * I / 3 = ((Real.pi / 3 : ℝ) : ℂ) * I by push_cast; ring,
      show -(Real.pi : ℂ) * I / 3 = ((-(Real.pi / 3) : ℝ) : ℂ) * I by push_cast; ring]
    apply Complex.ext <;>
      simp only [sub_re, sub_im, mul_re, mul_im, I_re, I_im, ofReal_re, ofReal_im,
        exp_ofReal_mul_I_re, exp_ofReal_mul_I_im, Real.cos_neg, Real.sin_neg,
        Real.sin_pi_div_three] <;> ring
  have hsum : ωp + ωm = 1 := by linear_combination -hp1
  have hprod : ωp * ωm = 1 := by
    simp only [ωp, ωm]
    rw [← exp_add, neg_mul, neg_div, add_neg_cancel, exp_zero]
  have hd1 : 1 + 2 * ωp / (1 - ωp) = (√3 : ℝ) * I := by
    rw [hp1, ← hdiff]
    field_simp
    linear_combination (ωm + 2) * hsum - 2 * hprod
  have hd2 : 1 + 2 * ωm / (1 - ωm) = -((√3 : ℝ) * I) := by
    rw [hm1, ← hdiff]
    field_simp
    linear_combination (ωp + 2) * hsum - 2 * hprod
  have hnorm : ‖ωp‖ = 1 ∧ ‖ωm‖ = 1 := by simp [ωp, ωm, norm_exp]
  have hz1 : ωp ≠ 1 ∧ ωm ≠ 1 :=
    ⟨fun e => hωm0 (by rw [← hp1, e, sub_self]), fun e => hωp0 (by rw [← hm1, e, sub_self])⟩
  have tp := stateSum_div_cyclicDilogFull hM hN hMN hPQ (c := Real.pi / 3) (by positivity)
    (by linarith) hzp hz1.1 ((gluingFunction_one_two_eq_one_iff _).2 (Or.inl rfl))
    (by rw [hp1]; exact hnorm.2)
  have tm := stateSum_div_cyclicDilogFull hM hN hMN hPQ (c := 5 * Real.pi / 3) (by positivity)
    (by linarith) hzm hz1.2 ((gluingFunction_one_two_eq_one_iff _).2 (Or.inr rfl))
    (by rw [hm1]; exact hnorm.1)
  rw [hζN, hζM] at tp tm
  have shape (E e d D1 D2 G : ℂ) : E * e / (d * D1 * D2) * G = E * e * d⁻¹ * (G / (D1 * D2)) := by
    simp only [div_eq_mul_inv, mul_inv]
    ring
  rw [shape, shape, tp, tm, hd1, hd2, cpow_def_of_ne_zero (hp1.symm ▸ hωm0),
    cpow_def_of_ne_zero (hm1.symm ▸ hωp0), hp1, hm1]
  have lp : log ωp = Real.pi * I / 3 := log_exp (by simp; linarith) (by simp; linarith)
  have lm : log ωm = -Real.pi * I / 3 := log_exp (by simp; linarith) (by simp; linarith)
  rw [lp, lm, hb2]
  have hI3 : exp (3 * Real.pi / 2 * I) = -I := by
    rw [show (3 : ℂ) * Real.pi / 2 * I = Real.pi * I + Real.pi / 2 * I by ring, exp_add,
      exp_pi_mul_I, exp_pi_div_two_mul_I, neg_one_mul]
  have hπc : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 hπ.ne'
  have join (A B E₁ F₁ G₁ E₂ F₂ G₂ V₁ V₂ d₁ d₂ S₁ T₁ S₂ T₂ t : ℂ)
      (h₁ : A + B + E₁ + F₁ + G₁ = 3 * Real.pi / 2 * I + V₁)
      (h₂ : A + B + E₂ + F₂ + G₂ = 3 * Real.pi / 2 * I + V₂) :
      exp A * (exp B * t * (exp E₁ * exp F₁ * d₁ * (exp G₁ * S₁ * T₁) +
        exp E₂ * exp F₂ * d₂ * (exp G₂ * S₂ * T₂))) =
      -I * t * (exp V₁ * d₁ * S₁ * T₁ + exp V₂ * d₂ * S₂ * T₂) := by
    have k₁ : exp A * exp B * exp E₁ * exp F₁ * exp G₁ = -I * exp V₁ := by
      rw [← exp_add, ← exp_add, ← exp_add, ← exp_add, h₁, exp_add, hI3]
    have k₂ : exp A * exp B * exp E₂ * exp F₂ * exp G₂ = -I * exp V₂ := by
      rw [← exp_add, ← exp_add, ← exp_add, ← exp_add, h₂, exp_add, hI3]
    linear_combination (t * d₁ * S₁ * T₁) * k₁ + (t * d₂ * S₂ * T₂) * k₂
  rw [join _ _ _ _ _ _ _ _ (((-(V / (2 * Real.pi * M * N)) : ℝ) : ℂ))
    (((V / (2 * Real.pi * M * N) : ℝ) : ℂ))]
  · rw [show ((3 : ℝ) * M * N).sqrt = √3 * s by
      rw [mul_assoc, Real.sqrt_mul (by norm_num)]]
    have h3 : ((√3 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (by positivity)
    push_cast
    field_simp [I_ne_zero, ofReal_ne_zero.2 hs.ne']
    ring
  · simp only [V]
    push_cast
    field_simp
    ring_nf
    simp only [I_sq]
    ring
  · simp only [V]
    push_cast
    field_simp
    ring_nf
    simp only [I_sq]
    ring

/-- For `n = 1` the sum over roots is `1`. -/
@[simp]
theorem sumNormSqCyclicDilog_one (ω ξ : ℂ) : sumNormSqCyclicDilog 1 ω ξ = 1 := by
  have h : Polynomial.nthRootsFinset 1 ω = {ω} := by
    ext x
    simp [Polynomial.mem_nthRootsFinset]
  simp [sumNormSqCyclicDilog, cyclicDilog, h]

/-- At a saddle point `θ₊ ^ N` and `θ₋ ^ M` are the point `z` over it, which is `exp (±πi/3)`. -/
theorem saddles_one_two_pow (hM : 0 < M) (hN : 0 < N) {h : ℝ} {w : ℂ}
    (hw : w ∈ saddles 1 2 (√((M : ℝ) * N)) h) :
    let b : ℝ := √((M : ℝ) / N)
    let s : ℝ := √((M : ℝ) * N)
    exp (2 * Real.pi * s * w) ∈
        ({exp (Real.pi * I / 3), exp (-Real.pi * I / 3)} : Set ℂ) ∧
      exp (2 * Real.pi * b * w) ^ N = exp (2 * Real.pi * s * w) ∧
      exp (2 * Real.pi * w / b) ^ M = exp (2 * Real.pi * s * w) := by
  intro b s
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hb : 0 < b := by positivity
  have hbN : (N : ℝ) * b = s := by
    refine ((Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).2 ?_).symm
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    field_simp
  have hbM : (M : ℝ) = b * s := by
    rw [← hbN, mul_left_comm, ← pow_two, Real.sq_sqrt (by positivity)]
    field_simp
  have e1 := congrArg (fun r : ℝ => (r : ℂ)) hbN
  have e2 := congrArg (fun r : ℝ => (r : ℂ)) hbM
  push_cast at e1 e2
  refine ⟨?_, ?_, ?_⟩
  · simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using
      (gluingFunction_one_two_eq_one_iff _).1 hw.1
  · rw [← exp_nat_mul]
    congr 1
    linear_combination 2 * (Real.pi : ℂ) * w * e1
  · rw [← exp_nat_mul]
    congr 1
    field_simp [ofReal_ne_zero.2 hb.ne']
    linear_combination w * e2

/-- No factor of `S_n(ω, ξ)` vanishes at `ω = exp (±πi/3)`, for `ξ = exp (-2πiM/N)`. -/
theorem one_sub_exp_pow_mul_ne_zero (hN : 0 < N) {ω x : ℂ}
    (hω : ω ∈ ({exp (Real.pi * I / 3), exp (-Real.pi * I / 3)} : Set ℂ)) (hx : x ^ N = ω)
    (j : ℕ) : 1 - exp (-2 * Real.pi * I * M / N) ^ j * x ≠ 0 := by
  have hp := one_sub_exp_pi_div_three_mul_I
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  refine one_sub_mul_ne_zero ?_ (N := N) ?_
  · rw [← exp_nat_mul, ← exp_nat_mul]
    exact exp_eq_one_iff.2 ⟨-((j : ℤ) * M), by push_cast; field_simp⟩
  · rw [hx]
    intro e
    rcases hω with rfl | rfl
    · exact exp_ne_zero _ (by rw [← hp, e, sub_self] : exp (-(Real.pi : ℂ) * I / 3) = 0)
    · exact exp_ne_zero (Real.pi * I / 3) (by linear_combination -hp - e)

/-- The evaluation through sums over roots for `M = N = 1`. -/
theorem rootSums_one_one (V : ℝ) (ωp ωm ξ : ℂ) :
    (((3 : ℝ) * (1 : ℕ) * (1 : ℕ)).sqrt)⁻¹ *
        (Real.exp (V / (2 * Real.pi * (1 : ℕ) * (1 : ℕ))) * sumNormSqCyclicDilog 1 ωm ξ *
            sumNormSqCyclicDilog 1 ωm ξ -
          Real.exp (-(V / (2 * Real.pi * (1 : ℕ) * (1 : ℕ)))) * sumNormSqCyclicDilog 1 ωp ξ *
            sumNormSqCyclicDilog 1 ωp ξ) =
      (Real.exp (V / (2 * Real.pi)) - Real.exp (-(V / (2 * Real.pi)))) / √3 := by
  simp only [Nat.cast_one, mul_one, sumNormSqCyclicDilog_one]
  ring

end StateIntegral
