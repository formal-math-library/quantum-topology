import Canon.Other.Proofs.Lemmas.Analysis.GaussianLatticeSum
import Canon.Other.Proofs.Lemmas.KnotPolynomial.VolumeConjecture.WhiteheadDouble.SineFactorial
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The moduli of the colour coefficients of a Whitehead double

At `exp (π i / N)` the moduli are, up to a common factor, `s_n! Σ_i (s_i! s_{n-i}!)⁻²` with the
products of sines `s`. Within `√N log N` of `N / 2` they are a Gaussian in `n` times `√(N / 2)`
times a common value, and outside they are negligible.

## Main results

* `Canon.WhiteheadDouble.tendsto_claspWeight`
* `Canon.WhiteheadDouble.claspWeight_le`
-/

noncomputable section

open Finset Filter Topology Real

namespace Canon.WhiteheadDouble

/-- A term of the modulus of a colour coefficient. -/
def claspTerm (N n i : ℕ) : ℝ :=
  sineFactorial N n / (sineFactorial N i * sineFactorial N (n - i)) ^ 2

/-- The modulus of a colour coefficient up to a common factor. -/
def claspWeight (N n : ℕ) : ℝ := ∑ i ∈ range (n + 1), claspTerm N n i

/-- The logarithm of the common value of the middle terms. -/
def centreLog (N : ℕ) : ℝ := N * topRate + (sineDefect N (N / 2) - 4 * sineDefect N (N / 4))

/-- The radius of the window. -/
def windowRadius (N : ℕ) : ℝ := √N * log N

variable {N n i : ℕ}

theorem claspTerm_pos (hi : i ≤ n) (hn : n < N) : 0 < claspTerm N n i :=
  div_pos (sineFactorial_pos hn)
    (pow_pos (mul_pos (sineFactorial_pos (by omega)) (sineFactorial_pos (by omega))) _)

theorem claspWeight_pos (hn : n < N) : 0 < claspWeight N n :=
  sum_pos (fun i hi => claspTerm_pos (by have := mem_range.1 hi; omega) hn) (by simp)

theorem log_claspTerm (hi : i ≤ n) (hn : n < N) :
    log (claspTerm N n i) = N * profile (n / N) (i / N) +
      (sineDefect N n - 2 * sineDefect N i - 2 * sineDefect N (n - i)) := by
  have h1 := (sineFactorial_pos (show n < N from hn)).ne'
  have h2 := (sineFactorial_pos (N := N) (n := i) (by omega)).ne'
  have h3 := (sineFactorial_pos (N := N) (n := n - i) (by omega)).ne'
  rw [claspTerm, log_div h1 (pow_ne_zero _ (mul_ne_zero h2 h3)), log_pow, log_mul h2 h3, profile]
  simp only [sineDefect, Nat.cast_sub hi, sub_div]
  ring

/-- The sine of `π n / N` bounds the concavity in the inner index. -/
theorem claspTerm_le (hN : 6 ≤ N) (hi : i ≤ n) (hn : n < N) :
    claspTerm N n i ≤ exp (N * topRate - π / 2 * ((n : ℝ) - N / 2) ^ 2 / N -
      π * sin (π * (n / N)) * ((i : ℝ) - n / 2) ^ 2 / N + 5 * (log N + 4)) := by
  rw [← exp_log (claspTerm_pos hi hn)]
  refine exp_le_exp.2 ?_
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  have hp := mul_le_mul_of_nonneg_left (profile_le (y := n / N) (x := i / N)
    ((div_le_one hN').2 (Nat.cast_le.2 hn.le)) (by positivity)
    (div_le_div_of_nonneg_right (Nat.cast_le.2 hi) hN'.le)) hN'.le
  rw [log_claspTerm hi hn]
  have d1 := abs_le.1 (abs_sineDefect_le hN hn)
  have d2 := abs_le.1 (abs_sineDefect_le hN (n := i) (by omega))
  have d3 := abs_le.1 (abs_sineDefect_le hN (n := n - i) (by omega))
  have e : (N : ℝ) * (topRate - π / 2 * ((n : ℝ) / N - 1 / 2) ^ 2 -
      π * sin (π * (n / N)) * ((i : ℝ) / N - n / N / 2) ^ 2) =
      N * topRate - π / 2 * ((n : ℝ) - N / 2) ^ 2 / N -
        π * sin (π * (n / N)) * ((i : ℝ) - n / 2) ^ 2 / N := by
    field_simp
  linarith

/-- A bound for all indices. -/
theorem claspWeight_le (hN : 6 ≤ N) (hn : n < N) :
    claspWeight N n ≤
      N * exp (N * topRate - π / 2 * ((n : ℝ) - N / 2) ^ 2 / N + 5 * (log N + 4)) := by
  refine (sum_le_card_nsmul _ _
    (exp (N * topRate - π / 2 * ((n : ℝ) - N / 2) ^ 2 / N + 5 * (log N + 4)))
    fun i hi => ?_).trans ?_
  · have hi' : i ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hi)
    refine (claspTerm_le hN hi' hn).trans (exp_le_exp.2 ?_)
    have hN' : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
    have hs : 0 ≤ sin (π * (n / N)) := sin_nonneg_of_nonneg_of_le_pi (by positivity)
      (mul_le_of_le_one_right pi_pos.le ((div_le_one hN').2 (Nat.cast_le.2 hn.le)))
    have : 0 ≤ π * sin (π * (n / N)) * ((i : ℝ) - n / 2) ^ 2 / N := by positivity
    linarith
  · rw [card_range, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 hn) (exp_pos _).le

/-- The centre differs from `N` times the top rate by a logarithm. -/
theorem abs_centreLog_sub_le (hN : 6 ≤ N) : |centreLog N - N * topRate| ≤ 5 * (log N + 4) := by
  obtain ⟨a, b⟩ := abs_le.1 (abs_sineDefect_le hN (n := N / 2) (by omega))
  obtain ⟨c, d⟩ := abs_le.1 (abs_sineDefect_le hN (n := N / 4) (by omega))
  rw [centreLog, add_sub_cancel_left]
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- The error in the window. -/
def windowError (N : ℕ) : ℝ := 1200 * log N ^ 3 / √N + 640 * log N / √N + 640 / N

/-- The logarithm of a term in the window. -/
theorem abs_log_claspTerm_sub_le (hN : 32 * windowRadius N ≤ N) (hN0 : 32 ≤ N)
    (hn : |(n : ℝ) - N / 2| ≤ windowRadius N) (hi : |(i : ℝ) - n / 2| ≤ windowRadius N) :
    i ≤ n ∧ n < N ∧ |log (claspTerm N n i) - (centreLog N - π / 2 * ((n : ℝ) - N / 2) ^ 2 / N -
      2 * π * ((i : ℝ) - n / 2) ^ 2 / N)| ≤ windowError N := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  obtain ⟨hn1, hn2⟩ := abs_le.1 hn
  obtain ⟨hi1, hi2⟩ := abs_le.1 hi
  have h32 : (32 : ℝ) ≤ N := Nat.ofNat_le_cast.2 hN0
  have hin : i ≤ n := Nat.cast_le.1 (by linarith : (i : ℝ) ≤ n)
  have hnN : n < N := Nat.cast_lt.1 (by linarith : (n : ℝ) < N)
  refine ⟨hin, hnN, ?_⟩
  rw [log_claspTerm hin hnN, centreLog]
  set u : ℝ := (n : ℝ) / N - 1 / 2
  set v : ℝ := (i : ℝ) / N - n / N / 2
  have hNu : (N : ℝ) * u = n - N / 2 := by simp only [u]; field_simp
  have hNv : (N : ℝ) * v = i - n / 2 := by simp only [v]; field_simp
  set r := windowRadius N / N
  have hu : |u| ≤ r := by
    rw [le_div_iff₀ hN', mul_comm]
    calc (N : ℝ) * |u| = |(N : ℝ) * u| := by rw [abs_mul, Nat.abs_cast]
      _ ≤ _ := by rwa [hNu]
  have hv : |v| ≤ r := by
    rw [le_div_iff₀ hN', mul_comm]
    calc (N : ℝ) * |v| = |(N : ℝ) * v| := by rw [abs_mul, Nat.abs_cast]
      _ ≤ _ := by rwa [hNv]
  have hr : r ≤ 1 / 32 := by rw [div_le_iff₀ hN']; linarith
  have hP := abs_profile_sub_le (u := u) (v := v) (by linarith) (by linarith)
  rw [show 1 / 2 + u = n / N by ring, show (n : ℝ) / N / 2 + v = i / N by ring] at hP
  have hP' : |(N : ℝ) * profile (n / N) (i / N) - (N * topRate -
      π / 2 * ((n : ℝ) - N / 2) ^ 2 / N - 2 * π * ((i : ℝ) - n / 2) ^ 2 / N)| ≤
      150 * N * (2 * r) ^ 3 := by
    rw [← hNu, ← hNv, show (N : ℝ) * profile (n / N) (i / N) - (N * topRate -
      π / 2 * (N * u) ^ 2 / N - 2 * π * (N * v) ^ 2 / N) =
        N * (profile (n / N) (i / N) - (topRate - π / 2 * u ^ 2 - 2 * π * v ^ 2)) by
      field_simp, abs_mul, Nat.abs_cast]
    calc (N : ℝ) * _ ≤ N * (150 * (|u| + |v|) ^ 3) := mul_le_mul_of_nonneg_left hP hN'.le
      _ ≤ N * (150 * (2 * r) ^ 3) := by gcongr; linarith
      _ = _ := by ring
  have hhalf : |((N / 2 : ℕ) : ℝ) - N / 2| ≤ 1 := by
    have h := Nat.div_add_mod N 2
    have : ((N % 2 : ℕ) : ℝ) ≤ 1 := by exact_mod_cast Nat.le_of_lt_succ (Nat.mod_lt N two_pos)
    have e : (2 : ℝ) * (N / 2 : ℕ) + (N % 2 : ℕ) = N := by exact_mod_cast h
    exact abs_le.2 ⟨by linarith [Nat.cast_nonneg (α := ℝ) (N % 2)], by
      linarith [Nat.cast_nonneg (α := ℝ) (N % 2)]⟩
  have hquart : |((N / 4 : ℕ) : ℝ) - N / 4| ≤ 1 := by
    have : ((N % 4 : ℕ) : ℝ) ≤ 4 := by exact_mod_cast (Nat.mod_lt N four_pos).le
    have e : (4 : ℝ) * (N / 4 : ℕ) + (N % 4 : ℕ) = N := by exact_mod_cast Nat.div_add_mod N 4
    exact abs_le.2 ⟨by linarith [Nat.cast_nonneg (α := ℝ) (N % 4)], by
      linarith [Nat.cast_nonneg (α := ℝ) (N % 4)]⟩
  have hD : ∀ k : ℕ, ∀ k₀ : ℕ, |(k : ℝ) - k₀| ≤ 2 * windowRadius N + 1 →
      (N : ℝ) / 4 ≤ k₀ + 1 → (k₀ : ℝ) ≤ N / 2 + 1 →
      |sineDefect N k - sineDefect N k₀| ≤ 16 * (2 * windowRadius N + 1) / N := by
    intro k k₀ hk hk₀ hk₀'
    obtain ⟨a, b⟩ := abs_le.1 hk
    refine (abs_sineDefect_sub_le (by omega) ?_ ?_ ?_ ?_).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hk (by norm_num)) hN'.le)
    all_goals
      rw [← Nat.cast_le (α := ℝ)]
      push_cast
      linarith
  have d1 := hD n (N / 2) (by
    obtain ⟨a, b⟩ := abs_le.1 hhalf
    exact abs_le.2 ⟨by linarith, by linarith⟩) (by linarith [abs_le.1 hhalf])
    (by linarith [abs_le.1 hhalf])
  have d2 := hD i (N / 4) (by
    obtain ⟨a, b⟩ := abs_le.1 hquart
    exact abs_le.2 ⟨by linarith, by linarith⟩) (by linarith [abs_le.1 hquart])
    (by linarith [abs_le.1 hquart])
  have d3 := hD (n - i) (N / 4) (by
    obtain ⟨a, b⟩ := abs_le.1 hquart
    rw [Nat.cast_sub hin]
    exact abs_le.2 ⟨by linarith, by linarith⟩) (by linarith [abs_le.1 hquart])
    (by linarith [abs_le.1 hquart])
  have e1 : 150 * (N : ℝ) * (2 * r) ^ 3 = 1200 * log N ^ 3 / √N := by
    have hs : √(N : ℝ) * √N = N := mul_self_sqrt hN'.le
    have hs0 : √(N : ℝ) ≠ 0 := (sqrt_pos.2 hN').ne'
    simp only [r, windowRadius]
    generalize hS : √(N : ℝ) = S at hs hs0
    rw [← hs]
    field_simp
    ring
  have e2 : 16 * (2 * windowRadius N + 1) / N * 5 ≤ 640 * log N / √N + 640 / N := by
    have hl : 0 ≤ log N := log_natCast_nonneg N
    have e : windowRadius N / N = log N / √N := by
      have hs : √(N : ℝ) * √N = N := mul_self_sqrt hN'.le
      have hs0 : √(N : ℝ) ≠ 0 := (sqrt_pos.2 hN').ne'
      rw [windowRadius]
      generalize hS : √(N : ℝ) = S at hs hs0
      rw [← hs]
      field_simp
    calc 16 * (2 * windowRadius N + 1) / N * 5 = 160 * (windowRadius N / N) + 80 / N := by ring
      _ ≤ _ := by
        rw [e, ← mul_div_assoc]
        gcongr <;> norm_num
  obtain ⟨p1, p2⟩ := abs_le.1 hP'
  obtain ⟨a1, b1⟩ := abs_le.1 d1
  obtain ⟨a2, b2⟩ := abs_le.1 d2
  obtain ⟨a3, b3⟩ := abs_le.1 d3
  rw [windowError]
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem tendsto_windowError : Tendsto windowError atTop (𝓝 0) := by
  have hs : ∀ k : ℕ, Tendsto (fun N : ℕ => log N ^ k / √(N : ℝ)) atTop (𝓝 0) := fun k => by
    have h := ((isLittleO_log_rpow_rpow_atTop (k : ℝ)
      (show (0 : ℝ) < 1 / 2 by norm_num)).tendsto_div_nhds_zero).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))
    refine h.congr fun N => ?_
    rw [Function.comp_apply, ← sqrt_eq_rpow, rpow_natCast]
  have h := (((hs 3).const_mul 1200).add ((hs 1).const_mul 640)).add
    ((tendsto_const_nhds (x := (640 : ℝ))).div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))
  simp only [mul_zero, add_zero] at h
  refine h.congr fun N => ?_
  simp only [windowError, pow_one, mul_div_assoc]

theorem eventually_windowRadius_le :
    ∀ᶠ N : ℕ in atTop, 32 * windowRadius N ≤ N ∧ 32 ≤ N := by
  have h : Tendsto (fun N : ℕ => log N / √(N : ℝ)) atTop (𝓝 0) := by
    have h := ((isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 2 by
        norm_num)).tendsto_div_nhds_zero).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa [Function.comp_def, sqrt_eq_rpow] using h
  filter_upwards [h.eventually_le_const (show (0 : ℝ) < 1 / 32 by norm_num),
    eventually_ge_atTop 32] with N hN h32
  refine ⟨?_, h32⟩
  have hs : (0 : ℝ) < √N := sqrt_pos.2 (Nat.cast_pos.2 (by omega))
  rw [div_le_iff₀ hs] at hN
  calc 32 * windowRadius N = √N * (32 * log N) := by rw [windowRadius]; ring
    _ ≤ √N * √N := by gcongr; linarith
    _ = N := mul_self_sqrt N.cast_nonneg

/-- The inner window of an index. -/
def innerWindow (N n : ℕ) : Finset ℕ :=
  (range (n + 1)).filter fun i : ℕ => |(i : ℝ) - n / 2| ≤ windowRadius N

/-- Outside the inner window the terms are negligible. -/
theorem sum_sdiff_innerWindow_le (hN : 32 * windowRadius N ≤ N) (hN0 : 32 ≤ N)
    (hn : |(n : ℝ) - N / 2| ≤ windowRadius N) :
    ∑ i ∈ range (n + 1) \ innerWindow N n, claspTerm N n i ≤
      exp (centreLog N - π / 2 * ((n : ℝ) - N / 2) ^ 2 / N) *
        exp (log N + 10 * (log N + 4) - π / 2 * log N ^ 2) := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  have hR : 0 ≤ windowRadius N := mul_nonneg (sqrt_nonneg _) (log_natCast_nonneg N)
  obtain ⟨hn1, hn2⟩ := abs_le.1 hn
  have h32 : (32 : ℝ) ≤ N := Nat.ofNat_le_cast.2 hN0
  have hnN : n < N := Nat.cast_lt.1 (by linarith : (n : ℝ) < N)
  set B := exp (centreLog N - π / 2 * ((n : ℝ) - N / 2) ^ 2 / N + 10 * (log N + 4) -
    π / 2 * log N ^ 2)
  refine (sum_le_card_nsmul _ _ B fun i hi => ?_).trans ?_
  · obtain ⟨hi, hi'⟩ := Finset.mem_sdiff.1 hi
    rw [innerWindow, Finset.mem_filter, not_and, not_le] at hi'
    refine (claspTerm_le (by omega) (Nat.lt_succ_iff.1 (mem_range.1 hi)) hnN).trans
      (exp_le_exp.2 ?_)
    have hsin : 1 / 2 ≤ sin (π * (n / N)) := by
      have h := one_sub_sq_div_two_le_cos (x := π * ((n : ℝ) / N - 1 / 2))
      rw [show π * ((n : ℝ) / N - 1 / 2) = π * (n / N) - π / 2 by ring, cos_sub_pi_div_two] at h
      have hu : |(n : ℝ) / N - 1 / 2| ≤ 1 / 32 := by
        rw [show (n : ℝ) / N - 1 / 2 = (n - N / 2) / N by field_simp, abs_div, Nat.abs_cast,
          div_le_iff₀ hN']
        linarith
      have hu2 : ((n : ℝ) / N - 1 / 2) ^ 2 ≤ (1 / 32) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hu 2
      have hp2 : π ^ 2 ≤ 16 := by nlinarith [pi_le_four, pi_pos]
      rw [show π * ((n : ℝ) / N) - π / 2 = π * ((n : ℝ) / N - 1 / 2) by ring, mul_pow] at h
      nlinarith [sq_nonneg ((n : ℝ) / N - 1 / 2)]
    have hq : log N ^ 2 ≤ ((i : ℝ) - n / 2) ^ 2 / N := by
      rw [le_div_iff₀ hN', ← sq_abs ((i : ℝ) - n / 2)]
      refine le_trans (le_of_eq ?_) (pow_le_pow_left₀ hR (hi' hi).le 2)
      rw [windowRadius, mul_pow, sq_sqrt hN'.le]
      ring
    have hc := abs_le.1 (abs_centreLog_sub_le (show 6 ≤ N by omega))
    have hm : π / 2 * log N ^ 2 ≤ π * sin (π * (n / N)) * ((i : ℝ) - n / 2) ^ 2 / N := by
      rw [mul_div_assoc]
      exact mul_le_mul (by nlinarith [pi_pos]) hq (sq_nonneg _) (by nlinarith [pi_pos])
    linarith
  · rw [nsmul_eq_mul, ← exp_add]
    calc _ ≤ (N : ℝ) * B := by
          refine mul_le_mul_of_nonneg_right (Nat.cast_le.2 ?_) (exp_pos _).le
          exact (card_le_card sdiff_subset).trans ((card_range _).le.trans hnN)
      _ = exp (log N) * B := by rw [exp_log hN']
      _ = _ := by rw [← exp_add]; ring_nf

/-- The Gaussian sum over the inner window. -/
def innerGauss (N n : ℕ) : ℝ :=
  ∑ i ∈ innerWindow N n, exp (-(2 * π * ((i : ℝ) - n / 2) ^ 2 / N))

/-- The weight in the window is the Gaussian sum times the middle value. -/
theorem claspWeight_window (hN : 32 * windowRadius N ≤ N) (hN0 : 32 ≤ N)
    (hn : |(n : ℝ) - N / 2| ≤ windowRadius N) :
    claspWeight N n ≤ exp (centreLog N - π / 2 * ((n : ℝ) - N / 2) ^ 2 / N) *
        (exp (windowError N) * innerGauss N n +
          exp (log N + 10 * (log N + 4) - π / 2 * log N ^ 2)) ∧
      exp (centreLog N - π / 2 * ((n : ℝ) - N / 2) ^ 2 / N) *
        (exp (-windowError N) * innerGauss N n) ≤ claspWeight N n := by
  have hsub : innerWindow N n ⊆ range (n + 1) := filter_subset _ _
  have hterm : ∀ i ∈ innerWindow N n,
      exp (centreLog N - π / 2 * ((n : ℝ) - N / 2) ^ 2 / N) *
        (exp (-windowError N) * exp (-(2 * π * ((i : ℝ) - n / 2) ^ 2 / N))) ≤ claspTerm N n i ∧
      claspTerm N n i ≤ exp (centreLog N - π / 2 * ((n : ℝ) - N / 2) ^ 2 / N) *
        (exp (windowError N) * exp (-(2 * π * ((i : ℝ) - n / 2) ^ 2 / N))) := by
    intro i hi
    obtain ⟨h1, h2, h3⟩ := abs_log_claspTerm_sub_le hN hN0 hn (mem_filter.1 hi).2
    obtain ⟨a, b⟩ := abs_le.1 h3
    rw [← exp_log (claspTerm_pos h1 h2), ← exp_add, ← exp_add, ← exp_add, ← exp_add]
    exact ⟨exp_le_exp.2 (by linarith), exp_le_exp.2 (by linarith)⟩
  rw [claspWeight, ← sum_sdiff hsub, mul_add, innerGauss, mul_sum, mul_sum, mul_sum, mul_sum]
  constructor
  · rw [add_comm]
    exact add_le_add (sum_le_sum fun i hi => (hterm i hi).2) (sum_sdiff_innerWindow_le hN hN0 hn)
  · refine (sum_le_sum fun i hi => (hterm i hi).1).trans (le_add_of_nonneg_left ?_)
    have hnN : n < N := by
      obtain ⟨hn1, hn2⟩ := abs_le.1 hn
      exact Nat.cast_lt.1 (by linarith [(Nat.ofNat_le_cast.2 hN0 : (32 : ℝ) ≤ N)] : (n : ℝ) < N)
    exact sum_nonneg fun i hi => (claspTerm_pos (Nat.lt_succ_iff.1
      (mem_range.1 (mem_sdiff.1 hi).1)) hnN).le

theorem integral_exp_neg_two_pi_sq : ∫ x : ℝ, exp (-(2 * π * x ^ 2)) = 1 / √2 := by
  have h := integral_gaussian (2 * π)
  simp only [neg_mul] at h
  rw [h, show π / (2 * π) = 1 / 2 by field_simp, sqrt_div zero_le_one, sqrt_one]

/-- The Gaussian sums over inner windows, divided by `√N`, tend to `1 / √2`. -/
theorem tendsto_innerGauss {n : ℕ → ℕ}
    (hn : ∀ᶠ N : ℕ in atTop, |(n N : ℝ) - N / 2| ≤ windowRadius N) :
    Tendsto (fun N => innerGauss N (n N) / √N) atTop (𝓝 (1 / √2)) := by
  have h := tendsto_sum_div_sqrt (f := fun x : ℝ => exp (-(2 * π * x ^ 2))) (by fun_prop)
    (C := 1) (c := 2 * π) (by positivity)
    (fun x => by rw [norm_eq_abs, abs_of_pos (exp_pos _), one_mul])
    (δ := fun N => (n N : ℝ) / 2) (I := fun N => innerWindow N (n N)) fun x => ?_
  · rw [integral_exp_neg_two_pi_sq] at h
    refine h.congr fun N => ?_
    rw [smul_eq_mul, innerGauss, inv_mul_eq_div]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    rcases N.eq_zero_or_pos with rfl | hN
    · simp
    · rw [div_pow, sq_sqrt (Nat.cast_nonneg _), mul_div_assoc]
  · filter_upwards [hn, eventually_windowRadius_le,
      (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop
        (|x| + 1)] with N hnN ⟨hN, h32⟩ hlog
    change |x| + 1 ≤ log N at hlog
    have hs : 1 ≤ √(N : ℝ) := one_le_sqrt.2 (Nat.one_le_cast.2 (by omega))
    set y := x * √N + n N / 2
    have hxy : |x * √N| + 1 ≤ windowRadius N := by
      rw [abs_mul, abs_of_nonneg (sqrt_nonneg (N : ℝ)), windowRadius]
      nlinarith [abs_nonneg x]
    obtain ⟨hn1, hn2⟩ := abs_le.1 hnN
    obtain ⟨hy1, hy2⟩ := abs_le.1 (show |x * √N| ≤ windowRadius N - 1 by linarith)
    have h32' : (32 : ℝ) ≤ N := Nat.ofNat_le_cast.2 h32
    have hfl := Int.floor_le y
    have hfl' := Int.lt_floor_add_one y
    have h0 : 0 ≤ ⌊y⌋ := Int.floor_nonneg.2 (by simp only [y]; linarith)
    refine ⟨⌊y⌋.toNat, ?_, Int.toNat_of_nonneg h0⟩
    have hc : ((⌊y⌋.toNat : ℕ) : ℝ) = (⌊y⌋ : ℝ) := by
      exact_mod_cast congrArg (Int.cast : ℤ → ℝ) (Int.toNat_of_nonneg h0)
    rw [innerWindow, mem_filter, mem_range, hc]
    refine ⟨Nat.lt_succ_iff.2 ((Nat.cast_le (α := ℝ)).1 ?_), ?_⟩
    · rw [hc]; simp only [y] at hfl; linarith
    · simp only [y] at hfl hfl'
      exact abs_le.2 ⟨by linarith, by linarith⟩

theorem tendsto_tail : Tendsto (fun N : ℕ =>
    exp (log N + 10 * (log N + 4) - π / 2 * log N ^ 2) / √N) atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun N => by positivity) ?_
    (tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))))
  filter_upwards [(tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R :=
      ℝ))).eventually_ge_atTop
    36, eventually_gt_atTop 0] with N hl hN
  change 36 ≤ log N at hl
  have hs : 1 ≤ √(N : ℝ) := one_le_sqrt.2 (Nat.one_le_cast.2 hN)
  refine (div_le_self (exp_pos _).le hs).trans ?_
  simp only [Function.comp_apply]
  exact exp_le_exp.2 (by nlinarith [pi_gt_three])

/-- In the window the weight is asymptotically Gaussian. -/
theorem tendsto_claspWeight {n : ℕ → ℕ}
    (hn : ∀ᶠ N : ℕ in atTop, |(n N : ℝ) - N / 2| ≤ windowRadius N) :
    Tendsto (fun N => claspWeight N (n N) /
      (exp (centreLog N - π / 2 * ((n N : ℝ) - N / 2) ^ 2 / N) * √N)) atTop (𝓝 (1 / √2)) := by
  have he := (continuous_exp.tendsto 0).comp tendsto_windowError
  have he' := (continuous_exp.tendsto (-0)).comp tendsto_windowError.neg
  rw [exp_zero] at he
  rw [neg_zero, exp_zero] at he'
  have hG := tendsto_innerGauss hn
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun N =>
    exp (-windowError N) * (innerGauss N (n N) / √N))
    (h := fun N => exp (windowError N) * (innerGauss N (n N) / √N) +
      exp (log N + 10 * (log N + 4) - π / 2 * log N ^ 2) / √N)
    (by simpa using he'.mul hG) (by simpa using (he.mul hG).add tendsto_tail) ?_ ?_
  all_goals
    filter_upwards [hn, eventually_windowRadius_le] with N hnN ⟨hN, h32⟩
    obtain ⟨hu, hl⟩ := claspWeight_window hN h32 hnN
    have hs : (0 : ℝ) < √N := sqrt_pos.2 (Nat.cast_pos.2 (by omega))
    have he := exp_pos (centreLog N - π / 2 * ((n N : ℝ) - N / 2) ^ 2 / N)
  · rw [le_div_iff₀ (mul_pos he hs)]
    exact le_of_eq_of_le (by field_simp) hl
  · rw [div_le_iff₀ (mul_pos he hs)]
    exact hu.trans_eq (by field_simp)

end Canon.WhiteheadDouble

end
