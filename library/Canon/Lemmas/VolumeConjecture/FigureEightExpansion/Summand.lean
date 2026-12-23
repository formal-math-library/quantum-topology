import Canon.Lemmas.Analysis.Asymptotics.GaussianWindow.Expansion
import Canon.Lemmas.VolumeConjecture.FigureEightExpansion.LogSinTower

/-!
# The scaled exponent near the largest summand

With `η = N ^ (-1/2)` and `n / N = 5/6 + η t`, twice the `n`-th partial sum of `log (2 sin (kπ/N))`
is `log N + 2 N F(5/6) - √3 π t ^ 2 + R(η, t)` up to a high power of `η`, `F` the primitive of
`log (2 sin πx)` vanishing at `1/2`.  The remainder `R` is small and bounded on the window
`η t ^ 4 ≤ 1`, and its exponential has expansions of every order.

## Main results

* `VolumeConjecture.FigureEightExpansion.exists_remainder_le`: the bound of `R`.
* `VolumeConjecture.FigureEightExpansion.hasExpansion_exp_remainder`: the expansions of `exp R`.
-/

noncomputable section

namespace VolumeConjecture.FigureEightExpansion

open Finset Real GaussianWindow
open EulerMaclaurin (primitiveSum coeff abs_sub_taylor_le)
open scoped Nat

/-- The remainder of the scaled exponent. -/
def remainder (K : ℕ) (η t : ℝ) : ℝ :=
  (primitiveSum tower K (η ^ 2) (5 / 6 + η * t) -
      primitiveSum tower K (η ^ 2) (1 / 6 + -(η * (t + η))) - 2 * tower 0 (5 / 6)) / η ^ 2 +
    sqrt 3 * π * t ^ 2

/-- A Taylor term of the remainder. -/
def term (j i : ℕ) (η t : ℝ) : ℝ :=
  if 3 ≤ 2 * j + i then
    coeff j / i ! * tower (j + i) (5 / 6) * (η ^ (2 * j + i - 2) * t ^ i) +
      -(coeff j / i ! * (-1) ^ i * tower (j + i) (1 / 6)) * (η ^ (2 * j + i - 2) * (t + η) ^ i)
  else if j = 0 ∧ i = 2 then
    tower 2 (5 / 6) * (η ^ 1 * t ^ 1) + tower 2 (5 / 6) / 2 * (η ^ 2 * t ^ 0)
  else 0

/-- The Taylor error of the remainder. -/
def taylorError (K M : ℕ) (η t : ℝ) : ℝ :=
  ∑ j ∈ range K, coeff j * η ^ (2 * j) *
    ((tower j (5 / 6 + η * t) - ∑ i ∈ range M, (η * t) ^ i / i ! * tower (j + i) (5 / 6)) -
      (tower j (1 / 6 + -(η * (t + η))) -
        ∑ i ∈ range M, (-(η * (t + η))) ^ i / i ! * tower (j + i) (1 / 6)))

/-- On the window with `η < 1/300` the increments are at most `1/24` and `1/12`. -/
theorem increment_le {η t : ℝ} (h0 : 0 < η) (h1 : η < 1 / 300) (h2 : η * t ^ 4 ≤ 1) :
    |η * t| ≤ 1 / 24 ∧ |η * (t + η)| ≤ 1 / 12 := by
  have h : η * |t| ≤ 1 / 24 := by
    rcases le_or_gt |t| 8 with h | h
    · nlinarith [abs_nonneg t]
    · have h4 : 512 * |t| ≤ t ^ 4 := by
        have h3 : (512 : ℝ) ≤ |t| ^ 3 := by
          calc (512 : ℝ) = 8 ^ 3 := by norm_num
            _ ≤ |t| ^ 3 := pow_le_pow_left₀ (by norm_num) h.le 3
        calc 512 * |t| ≤ |t| ^ 3 * |t| := by gcongr
          _ = |t| ^ 4 := by ring
          _ = t ^ 4 := by rw [← abs_pow, abs_of_nonneg (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left h4 h0.le]
  rw [abs_mul, abs_of_pos h0]
  refine ⟨by linarith, ?_⟩
  rw [abs_mul, abs_of_pos h0]
  have := mul_le_mul_of_nonneg_left (abs_add_le t η) h0.le
  rw [abs_of_pos h0, mul_add] at this
  nlinarith

/-- The remainder is the sum of its Taylor terms and the error. -/
theorem remainder_eq {K M : ℕ} (hK : 2 ≤ K) (hM : 3 ≤ M) {η : ℝ} (hη : η ≠ 0) (t : ℝ) :
    remainder K η t =
      (∑ j ∈ range K, ∑ i ∈ range M, term j i η t) + taylorError K M η t / η ^ 2 := by
  have hc1 : tower 1 (5 / 6) = 0 := by
    show iteratedDeriv 0 logSin _ = 0
    rw [iteratedDeriv_zero, logSin_five_sixths]
  have hd1 : tower 1 (1 / 6) = 0 := by
    show iteratedDeriv 0 logSin _ = 0
    rw [iteratedDeriv_zero, logSin_one_sixth]
  have hd0 : tower 0 (1 / 6) = -tower 0 (5 / 6) := by
    rw [show (1 / 6 : ℝ) = 1 - 5 / 6 by norm_num, tower_zero_one_sub]
  have key : ∀ j i, coeff j * η ^ (2 * j) *
      ((η * t) ^ i / i ! * tower (j + i) (5 / 6) -
        (-(η * (t + η))) ^ i / i ! * tower (j + i) (1 / 6)) =
      η ^ 2 * term j i η t +
        ((if j = 0 ∧ i = 0 then 2 * tower 0 (5 / 6) else 0) +
          if j = 0 ∧ i = 2 then -(sqrt 3 * π * t ^ 2 * η ^ 2) else 0) := by
    intro j i
    rcases le_or_gt 3 (2 * j + i) with h | h
    · rw [term, if_pos h, if_neg (by omega), if_neg (by omega)]
      have e : η ^ (2 * j) * η ^ i = η ^ 2 * η ^ (2 * j + i - 2) := by
        rw [← pow_add, ← pow_add]; congr 1; omega
      rw [neg_pow, mul_pow, mul_pow, add_zero, add_zero]
      linear_combination (coeff j / (i ! : ℝ) * (t ^ i * tower (j + i) (5 / 6) -
        (-1) ^ i * (t + η) ^ i * tower (j + i) (1 / 6))) * e
    rcases (show j = 0 ∧ i = 0 ∨ j = 0 ∧ i = 2 ∨ j + i = 1 by omega) with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | hc
    · simp only [term, EulerMaclaurin.coeff_zero, Nat.factorial_zero, Nat.cast_one, hd0, pow_zero,
        zero_add, mul_zero]
      norm_num
      ring
    · simp only [term, EulerMaclaurin.coeff_zero, Nat.factorial_two, Nat.cast_ofNat,
        tower_two_five_sixths, tower_two_one_sixth, zero_add, mul_zero, pow_zero]
      norm_num
      ring
    · rw [term, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), hc,
        hc1, hd1]
      ring
  have hbase : ∑ j ∈ range K, ∑ i ∈ range M,
      ((if j = 0 ∧ i = 0 then 2 * tower 0 (5 / 6) else 0) +
        if j = 0 ∧ i = 2 then -(sqrt 3 * π * t ^ 2 * η ^ 2) else 0) =
      2 * tower 0 (5 / 6) - sqrt 3 * π * t ^ 2 * η ^ 2 := by
    have hK' : 0 < K := by omega
    have h0 : 0 < M := by omega
    have h2 : 2 < M := by omega
    simp [ite_and, sum_add_distrib, Finset.sum_ite_eq', hK', h0, h2, sub_eq_add_neg]
  have hsum : ∑ j ∈ range K, ∑ i ∈ range M, (η ^ 2 * term j i η t +
      ((if j = 0 ∧ i = 0 then 2 * tower 0 (5 / 6) else 0) +
        if j = 0 ∧ i = 2 then -(sqrt 3 * π * t ^ 2 * η ^ 2) else 0)) +
      taylorError K M η t =
      primitiveSum tower K (η ^ 2) (5 / 6 + η * t) -
        primitiveSum tower K (η ^ 2) (1 / 6 + -(η * (t + η))) := by
    rw [taylorError, ← sum_add_distrib]
    simp only [primitiveSum]
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [← sum_congr rfl fun i _ => key j i, ← mul_sum, sum_sub_distrib, ← pow_mul]
    ring
  rw [sum_congr rfl fun j _ => sum_add_distrib, sum_add_distrib, hbase] at hsum
  rw [remainder, ← hsum]
  simp only [← mul_sum]
  field_simp
  ring

/-- The Taylor error is small of high order. -/
theorem exists_taylorError_le (K M : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ η t : ℝ, 0 < η → η < 1 / 300 → η * t ^ 4 ≤ 1 →
      |taylorError K M η t| ≤ C * (η * (1 + |t|)) ^ M := by
  choose B hB hBx using exists_tower_bound
  refine ⟨∑ j ∈ range K, |coeff j| * (2 * B (j + M)),
    sum_nonneg fun j _ => mul_nonneg (abs_nonneg _) (mul_nonneg zero_le_two (hB _)), fun η t h0 h1 h2 => ?_⟩
  obtain ⟨hu, hv⟩ := increment_le h0 h1 h2
  rw [taylorError, sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
  rw [abs_mul, abs_mul, abs_pow, abs_of_pos h0, mul_assoc |coeff j| (2 * B (j + M))]
  have hη1 : η ≤ 1 := by linarith
  calc _ ≤ |coeff j| * 1 * (B (j + M) * |η * t| ^ M + B (j + M) * |-(η * (t + η))| ^ M) := by
        gcongr
        · exact pow_le_one₀ h0.le hη1
        · refine (abs_sub _ _).trans (add_le_add ?_ ?_)
          · exact abs_sub_taylor_le hasDerivAt_tower_of_mem (x := 5 / 6) ⟨by norm_num, by norm_num⟩
              M j _ (hBx _) _ ⟨by linarith [(abs_le.1 hu).1], by linarith [(abs_le.1 hu).2]⟩
          · exact abs_sub_taylor_le hasDerivAt_tower_of_mem (x := 1 / 6) ⟨by norm_num, by norm_num⟩
              M j _ (hBx _) _ ⟨by linarith [(abs_le.1 hv).2], by linarith [(abs_le.1 hv).1]⟩
    _ ≤ |coeff j| * 1 * (B (j + M) * (η * (1 + |t|)) ^ M + B (j + M) * (η * (1 + |t|)) ^ M) := by
        have := hB (j + M)
        rw [abs_neg, abs_mul, abs_mul, abs_of_pos h0]
        gcongr
        · linarith
        · exact (abs_add_le _ _).trans (by rw [abs_of_pos h0]; linarith)
    _ = _ := by ring

/-- A Taylor term has an expansion of every order. -/
theorem hasExpansion_term (L j i : ℕ) : HasExpansion L (term j i) := by
  unfold term
  split_ifs with h h'
  · have hp : Even (2 * j + i - 2 + i) := ⟨j + i - 1, by omega⟩
    exact ((HasExpansion.pow_mul_pow hp).const_mul _).add
      ((HasExpansion.pow_mul_add_pow hp).const_mul _)
  · exact ((HasExpansion.pow_mul_pow (a := 1) (b := 1) ⟨1, rfl⟩).const_mul _).add
      ((HasExpansion.pow_mul_pow (a := 2) (b := 0) ⟨1, rfl⟩).const_mul _)
  · exact HasExpansion.of_isBound (IsBound.zero L)

/-- A low Taylor term is `O(η (1 + |t|) ^ 3)`. -/
theorem exists_term_le (j i : ℕ) (hi : i ≤ 3) :
    ∃ C, 0 ≤ C ∧ ∀ η t : ℝ, 0 < η → η ≤ 1 → |term j i η t| ≤ C * η * (1 + |t|) ^ 3 := by
  have hmono : ∀ η t u : ℝ, ∀ k l : ℕ, 0 < η → η ≤ 1 → 1 ≤ k → l ≤ 3 → |u| ≤ 1 + |t| →
      |η ^ k * u ^ l| ≤ η * (1 + |t|) ^ 3 := by
    intro η t u k l h0 h1 hk hl hu
    rw [abs_mul, abs_pow, abs_pow, abs_of_pos h0]
    exact mul_le_mul ((pow_le_pow_of_le_one h0.le h1 hk).trans (pow_one η).le)
      ((pow_le_pow_left₀ (abs_nonneg u) hu l).trans (pow_le_pow_right₀ (one_le_one_add_abs t) hl))
      (by positivity) h0.le
  unfold term
  split_ifs with h h'
  · refine ⟨|coeff j / i ! * tower (j + i) (5 / 6)| +
      |-(coeff j / i ! * (-1) ^ i * tower (j + i) (1 / 6))|, by positivity, fun η t h0 h1 => ?_⟩
    refine (abs_add_le _ _).trans ?_
    rw [add_mul, add_mul, abs_mul _ (η ^ _ * t ^ i), abs_mul _ (η ^ _ * (t + η) ^ i)]
    rw [mul_assoc _ η, mul_assoc _ η]
    refine add_le_add (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _))
      (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _))
    · exact hmono η t t _ _ h0 h1 (by omega) hi (by linarith)
    · exact hmono η t _ _ _ h0 h1 (by omega) hi
        ((abs_add_le _ _).trans (by rw [abs_of_pos h0]; linarith))
  · refine ⟨|tower 2 (5 / 6)| + |tower 2 (5 / 6) / 2|, by positivity, fun η t h0 h1 => ?_⟩
    refine (abs_add_le _ _).trans ?_
    rw [add_mul, add_mul, abs_mul _ (η ^ 1 * t ^ 1), abs_mul _ (η ^ 2 * t ^ 0)]
    rw [mul_assoc _ η, mul_assoc _ η]
    exact add_le_add (mul_le_mul_of_nonneg_left (hmono η t t 1 1 h0 h1 le_rfl (by norm_num)
      (by linarith)) (abs_nonneg _)) (mul_le_mul_of_nonneg_left (hmono η t t 2 0 h0 h1
      (by norm_num) (by norm_num) (by linarith)) (abs_nonneg _))
  · exact ⟨0, le_rfl, fun η t _ _ => by simp⟩

/-- The remainder is `O(η (1 + |t|) ^ 3)` on the window. -/
theorem exists_remainder_le {K : ℕ} (hK : 2 ≤ K) :
    ∃ C, 0 ≤ C ∧ ∀ η t : ℝ, 0 < η → η < 1 / 300 → η * t ^ 4 ≤ 1 →
      |remainder K η t| ≤ C * η * (1 + |t|) ^ 3 := by
  obtain ⟨E, hE, herr⟩ := exists_taylorError_le K 3
  choose B hB hBt using fun j (i : Fin 3) => exists_term_le j i (by omega)
  refine ⟨(∑ j ∈ range K, ∑ i : Fin 3, B j i) + E,
    add_nonneg (sum_nonneg fun j _ => sum_nonneg fun i _ => hB j i) hE, fun η t h0 h1 h2 => ?_⟩
  rw [remainder_eq hK le_rfl h0.ne', add_mul, add_mul]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [sum_mul, sum_mul]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
    rw [← Fin.sum_univ_eq_sum_range (fun i => term j i η t), sum_mul, sum_mul]
    exact (abs_sum_le_sum_abs _ _).trans
      (sum_le_sum fun i _ => hBt j i η t h0 (by linarith))
  · rw [abs_div, abs_of_pos (pow_pos h0 2), div_le_iff₀ (pow_pos h0 2)]
    exact (herr η t h0 h1 h2).trans (le_of_eq (by ring))

/-- The remainder is bounded on the window. -/
theorem exists_remainder_bounded {K : ℕ} (hK : 2 ≤ K) :
    ∃ B, ∀ η t : ℝ, 0 < η → η < 1 / 300 → η * t ^ 4 ≤ 1 → |remainder K η t| ≤ B := by
  obtain ⟨C, hC, h⟩ := exists_remainder_le hK
  refine ⟨C * 12, fun η t h0 h1 h2 => (h η t h0 h1 h2).trans ?_⟩
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hC
  have ht := abs_nonneg t
  have e4 : |t| ^ 4 = t ^ 4 := by rw [← abs_pow, abs_of_nonneg (by positivity)]
  have h3 : |t| ^ 3 ≤ 1 + t ^ 4 := by
    rw [← e4]
    rcases le_total |t| 1 with h | h
    · linarith [pow_le_one₀ (n := 3) ht h, pow_nonneg ht 4]
    · linarith [pow_le_pow_right₀ h (show 3 ≤ 4 by norm_num)]
  have h13 : (1 + |t|) ^ 3 ≤ 4 * (1 + |t| ^ 3) := by
    nlinarith [mul_nonneg (sq_nonneg (|t| - 1)) (show (0 : ℝ) ≤ 1 + |t| by positivity)]
  have := mul_le_mul_of_nonneg_left (h13.trans (show 4 * (1 + |t| ^ 3) ≤ 4 * (2 + t ^ 4) by
    linarith)) h0.le
  linarith

/-- The exponential of the remainder has expansions of every order. -/
theorem hasExpansion_exp_remainder {K : ℕ} (hK : 2 ≤ K) (L : ℕ) :
    HasExpansion L fun η t => Real.exp (remainder K η t) := by
  obtain ⟨C, -, hC⟩ := exists_remainder_le hK
  obtain ⟨B, hB⟩ := exists_remainder_bounded hK
  obtain ⟨E, hE, herr⟩ := exists_taylorError_le K (L + 3)
  refine HasExpansion.exp ?_ (IsBound.of_le (D := 3) (by norm_num : (0 : ℝ) < 1 / 300)
    fun η t h0 h1 h2 => by rw [pow_one]; exact hC η t h0 h1 h2) (by norm_num) hB
  refine (HasExpansion.sum (range K) (F := fun j η t => ∑ i ∈ range (L + 3), term j i η t)
    fun j _ => HasExpansion.sum _ fun i _ => hasExpansion_term L j i).congr ?_
  refine IsBound.of_le (C := E) (D := L + 3) (by norm_num : (0 : ℝ) < 1 / 300)
    fun η t h0 h1 h2 => ?_
  rw [remainder_eq hK (show 3 ≤ L + 3 by omega) h0.ne', add_sub_cancel_left, abs_div,
    abs_of_pos (pow_pos h0 2), div_le_iff₀ (pow_pos h0 2)]
  refine (herr η t h0 h1 h2).trans ?_
  calc E * (η * (1 + |t|)) ^ (L + 3) = E * η ^ L * (1 + |t|) ^ (L + 3) * (η ^ 2 * η) := by
        rw [mul_pow, pow_add η]; ring
    _ ≤ E * η ^ L * (1 + |t|) ^ (L + 3) * η ^ 2 := mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_right (by positivity) (by linarith)) (by positivity)

/-- The exponential of the remainder is `1 + O(η)`. -/
theorem isBound_exp_remainder_sub_one {K : ℕ} (hK : 2 ≤ K) :
    IsBound 1 fun η t => Real.exp (remainder K η t) - 1 := by
  obtain ⟨C, -, hC⟩ := exists_remainder_le hK
  obtain ⟨B, hB⟩ := exists_remainder_bounded hK
  refine IsBound.of_le (C := Real.exp B * C) (D := 3) (by norm_num : (0 : ℝ) < 1 / 300)
    fun η t h0 h1 h2 => ?_
  have h : |Real.exp (remainder K η t) - 1| ≤
      Real.exp |remainder K η t| * |remainder K η t| := by
    have := Complex.norm_exp_sub_sum_le_norm_mul_exp (remainder K η t : ℂ) 1
    rw [← Complex.ofReal_exp] at this
    simp only [range_one, sum_singleton, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
      pow_one] at this
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Complex.norm_real] at this
    simpa [mul_comm] using this
  rw [pow_one, mul_assoc (Real.exp B), mul_assoc (Real.exp B)]
  exact h.trans (mul_le_mul (Real.exp_le_exp.2 (hB η t h0 h1 h2)) (hC η t h0 h1 h2)
    (abs_nonneg _) (Real.exp_nonneg _))

end VolumeConjecture.FigureEightExpansion
