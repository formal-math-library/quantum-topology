import Canon.Lemmas.Analysis.Asymptotics.GaussianWindow.Sum
import Canon.Lemmas.VolumeConjecture.FigureEightExpansion.Summand
import Canon.Lemmas.VolumeConjecture.FigureEightExpansion.Unique
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Asymptotics.Defs

/-!
# The asymptotic expansion of the Kashaev invariant of the figure-eight knot

The sum `∑_{n < N} ∏_{k ≤ n} |1 - exp (2πik/N)| ^ 2` is `e ^ (Nς) N ^ (3/2) 3 ^ (-1/4)` times an
expansion in the powers of `2πi/N` with leading term `1`, where `ς = 2 Λ(π/6) / π`.  The summands
increase from `n = N/6` to `n = 5N/6` and decrease outside, so that outside a window about `5N/6`
they are negligible; inside, the sum is a Gaussian lattice sum.

## Main results

* `VolumeConjecture.FigureEightExpansion.exists_asymptotic_expansion`: the expansion to all orders.
-/

noncomputable section

namespace VolumeConjecture.FigureEightExpansion

open Finset Real Filter Topology GaussianWindow
open scoped Nat

/-- The growth rate `2 F(5/6)`. -/
def rate : ℝ := 2 * tower 0 (5 / 6)

/-- The growth rate is positive. -/
theorem rate_pos : 0 < rate := mul_pos two_pos tower_zero_five_sixths_pos

/-- The rate in terms of the Lobachevsky function. -/
theorem rate_eq : rate = 2 * Hyperbolic.lobachevsky (π / 6) / π := by
  rw [rate, tower_zero_five_sixths]; ring

/-- The coefficient of the Gaussian. -/
def gauss : ℝ := sqrt 3 * π

/-- The coefficient of the Gaussian is positive. -/
theorem gauss_pos : 0 < gauss := by unfold gauss; positivity

/-- The normalised sum `N ^ (-3/2) e ^ (-Nς) ∑_{n < N} exp (2 L_n)`. -/
def normalisedSum (N : ℕ) : ℝ :=
  step N * ∑ n ∈ range N, Real.exp (2 * partialSum N n - log N - N * rate)

/-- The exponential of the partial sum in the window. -/
theorem exists_window_eq {K : ℕ} :
    ∃ C, ∀ᶠ N : ℕ in atTop, ∀ n < N, step N * point (5 / 6) N n ^ 4 ≤ 1 →
      ∃ ε : ℝ, |ε| ≤ C * step N ^ (2 * K + 2) ∧
        2 * partialSum N n - log N - N * rate = -gauss * point (5 / 6) N n ^ 2 +
          remainder (K + 3) (step N) (point (5 / 6) N n) + ε := by
  obtain ⟨C, hC⟩ := exists_two_mul_partialSum_sub_le (K + 3) (by omega)
  refine ⟨C, ?_⟩
  filter_upwards [eventually_ge_atTop 24, tendsto_step.eventually_lt_const
    (show (0 : ℝ) < 1 / 300 by norm_num)] with N hN hη n hn hw
  have hη0 := step_pos (show 1 ≤ N by omega)
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  set t := point (5 / 6) N n with ht
  obtain ⟨hu, -⟩ := increment_le hη0 hη hw
  have hNη : (N : ℝ) * step N ^ 2 = 1 := by rw [step_sq, mul_inv_cancel₀ hN0.ne']
  have hx : (n : ℝ) / N = 5 / 6 + step N * t := by
    rw [ht, point, div_eq_iff hN0.ne']
    linear_combination -((n : ℝ) - 5 / 6 * N) * hNη
  have hn2 : N ≤ 2 * n := by
    have h : (1 : ℝ) / 2 * N ≤ n := (le_div_iff₀ hN0).1 (by linarith [(abs_le.1 hu).1, hx.ge])
    have h' : (N : ℝ) ≤ 2 * n := by linarith
    exact_mod_cast h'
  have hE := hC N n hn2 hn (by linarith [(abs_le.1 hu).2, hx.le]) hN
  have hy : 1 - (n : ℝ) / N - 1 / N = 1 / 6 + -(step N * (t + step N)) := by
    rw [hx, one_div, ← step_sq]; ring
  rw [hy, hx, show (1 : ℝ) / N = step N ^ 2 by rw [step_sq, one_div]] at hE
  refine ⟨_, hE.trans (le_of_eq ?_), ?_⟩
  · have : (N : ℝ) ^ 2 * (step N ^ 2) ^ 2 = 1 := by rw [← mul_pow, hNη, one_pow]
    calc C * (N : ℝ) ^ 2 * (step N ^ 2) ^ (K + 3)
        = C * step N ^ (2 * K + 2) * ((N : ℝ) ^ 2 * (step N ^ 2) ^ 2) := by ring
      _ = _ := by rw [this, mul_one]
  · rw [remainder, div_eq_mul_inv, show (step N ^ 2)⁻¹ = (N : ℝ) by rw [step_sq, inv_inv], rate,
      gauss]
    ring

/-- Partial sums increase between `N/6` and `5N/6`. -/
theorem partialSum_le_of_middle {N n m : ℕ} (hnm : n ≤ m) (hn : (N : ℝ) ≤ 6 * n)
    (hm : 6 * (m : ℝ) ≤ 5 * N) (hN : 0 < N) : partialSum N n ≤ partialSum N m := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnm
  simp only [partialSum, sum_range_add]
  refine le_add_of_nonneg_right (sum_nonneg fun k hk => logSin_nonneg ?_ ?_)
  all_goals have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  · rw [le_div_iff₀ hN']; push_cast; linarith [Nat.cast_nonneg (α := ℝ) k]
  · rw [div_le_iff₀ hN']
    have : ((k : ℝ) + 1) ≤ d := by exact_mod_cast mem_range.1 hk
    push_cast at hm ⊢
    linarith

/-- Partial sums decrease from `5N/6` on. -/
theorem partialSum_le_of_right {N n m : ℕ} (hmn : m ≤ n) (hm : 5 * (N : ℝ) ≤ 6 * m) (hn : n < N) :
    partialSum N n ≤ partialSum N m := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
  simp only [partialSum, sum_range_add]
  have hN' : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  refine add_le_of_nonpos_right (sum_nonpos fun k hk => logSin_nonpos' ?_ ?_)
  · rw [le_div_iff₀ hN']; push_cast; linarith [Nat.cast_nonneg (α := ℝ) k]
  · rw [div_lt_one hN']
    have : m + k + 1 < N := by have := mem_range.1 hk; omega
    exact_mod_cast this

/-- Partial sums up to `N/6` are not positive. -/
theorem partialSum_nonpos {N n : ℕ} (hn : 6 * (n : ℝ) ≤ N) (hN : 0 < N) :
    partialSum N n ≤ 0 := by
  refine sum_nonpos fun k hk => logSin_nonpos ?_ ?_
  all_goals have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  · positivity
  · rw [div_le_iff₀ hN']
    have : ((k : ℝ) + 1) ≤ n := by exact_mod_cast mem_range.1 hk
    linarith

/-- The summands outside the window are negligible. -/
theorem exists_outside_le (K : ℕ) :
    ∃ C, ∀ᶠ N : ℕ in atTop, ∀ n < N, ¬step N * point (5 / 6) N n ^ 4 ≤ 1 →
      Real.exp (2 * partialSum N n - log N - N * rate) ≤ C * step N ^ (2 * K + 2) := by
  obtain ⟨E, hE⟩ := exists_window_eq (K := K)
  obtain ⟨B, hB⟩ := exists_remainder_bounded (K := K + 3) (by omega)
  obtain ⟨D, hD, hdec⟩ := exists_weight_decay gauss_pos 1 (4 * (2 * K + 2))
  set A := Real.exp (B + |E|) * D with hA
  set A' := ((K + 1) ! : ℝ) / rate ^ (K + 1) with hA'
  have hA0 : 0 ≤ A := by positivity
  have hA'0 : 0 ≤ A' := by have := rate_pos; positivity
  refine ⟨A + A', ?_⟩
  filter_upwards [hE, eventually_ge_atTop 1, tendsto_step.eventually_lt_const
    (show (0 : ℝ) < 1 / 300 by norm_num)] with N hNw hN hη n hn hout
  have hη0 := step_pos hN
  have hη1 := step_le_one hN
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hNη : (N : ℝ) * step N ^ 2 = 1 := by rw [step_sq, mul_inv_cancel₀ hN0.ne']
  have hpow : (0 : ℝ) ≤ step N ^ (2 * K + 2) := by positivity
  -- the bound at a window point next to the complement
  have hedge : ∀ m < N, step N * point (5 / 6) N m ^ 4 ≤ 1 →
      1 ≤ step N * (1 + |point (5 / 6) N m|) ^ 4 →
      Real.exp (2 * partialSum N m - log N - N * rate) ≤ A * step N ^ (2 * K + 2) := by
    intro m hm hw h1
    obtain ⟨ε, hε, he⟩ := hNw m hm hw
    have hεE : ε ≤ |E| := (le_abs_self _).trans (hε.trans
      ((mul_le_mul_of_nonneg_right (le_abs_self E) hpow).trans
        (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hη0.le hη1))))
    set t := point (5 / 6) N m
    have hdt : Real.exp (-gauss * t ^ 2) ≤ D * step N ^ (2 * K + 2) := by
      have hd := hdec t
      rw [weight, Polynomial.eval_one, one_mul, abs_of_pos (Real.exp_pos _)] at hd
      calc Real.exp (-gauss * t ^ 2)
          ≤ Real.exp (-gauss * t ^ 2) * (step N * (1 + |t|) ^ 4) ^ (2 * K + 2) :=
            le_mul_of_one_le_right (Real.exp_nonneg _) (one_le_pow₀ h1)
        _ = Real.exp (-gauss * t ^ 2) * (1 + |t|) ^ (4 * (2 * K + 2)) *
              step N ^ (2 * K + 2) := by rw [pow_mul _ 4]; rw [mul_pow]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hd hpow
    calc Real.exp (2 * partialSum N m - log N - N * rate)
        = Real.exp (remainder (K + 3) (step N) t + ε) * Real.exp (-gauss * t ^ 2) := by
          rw [he, ← Real.exp_add]; ring_nf
      _ ≤ Real.exp (B + |E|) * (D * step N ^ (2 * K + 2)) :=
          mul_le_mul (Real.exp_le_exp.2 (add_le_add ((le_abs_self _).trans (hB _ _ hη0 hη hw)) hεE))
            hdt (Real.exp_nonneg _) (Real.exp_nonneg _)
      _ = _ := by rw [hA]; ring
  have hnb : ∀ m m' : ℕ, |(m' : ℝ) - m| ≤ 1 → ¬step N * point (5 / 6) N m' ^ 4 ≤ 1 →
      1 ≤ step N * (1 + |point (5 / 6) N m|) ^ 4 := by
    intro m m' hd h
    refine (not_le.1 h).le.trans (mul_le_mul_of_nonneg_left ?_ hη0.le)
    have h1 : |point (5 / 6) N m'| ≤ 1 + |point (5 / 6) N m| := by
      have : point (5 / 6) N m' = point (5 / 6) N m + step N * ((m' : ℝ) - m) := by
        simp only [point]; ring
      rw [this]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_pos hη0]
      nlinarith [abs_nonneg ((m' : ℝ) - m)]
    calc _ ≤ |point (5 / 6) N m'| ^ 4 := by rw [← abs_pow]; exact le_abs_self _
      _ ≤ _ := pow_le_pow_left₀ (abs_nonneg _) h1 4
  have hcentre : ∀ m : ℕ, |(m : ℝ) - 5 / 6 * N| ≤ 1 → step N * point (5 / 6) N m ^ 4 ≤ 1 := by
    intro m hm
    refine mul_le_one₀ hη1 (Even.pow_nonneg ⟨2, rfl⟩ _) ?_
    rw [point, mul_pow]
    refine mul_le_one₀ (pow_le_one₀ hη0.le hη1) (Even.pow_nonneg ⟨2, rfl⟩ _) ?_
    rw [← Even.pow_abs ⟨2, rfl⟩]
    exact pow_le_one₀ (abs_nonneg _) hm
  rcases le_or_gt (6 * (n : ℝ)) (5 * N) with hleft | hright
  · rcases le_or_gt (6 * (n : ℝ)) N with hlow | hmid
    · have h0 : Real.exp (2 * partialSum N n - log N - N * rate) ≤ Real.exp (-(N * rate)) :=
        Real.exp_le_exp.2 (by
          linarith [partialSum_nonpos hlow (show 0 < N by omega),
            Real.log_nonneg (show (1 : ℝ) ≤ N by exact_mod_cast hN)])
      have h1 : Real.exp (-(N * rate)) ≤ A' * step N ^ (2 * K + 2) := by
        have hp := Real.pow_div_factorial_le_exp (N * rate) (by have := rate_pos; positivity) (K + 1)
        rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by have := rate_pos; positivity)]
        refine le_of_eq_of_le ?_ hp
        rw [hA', show 2 * K + 2 = 2 * (K + 1) by ring, pow_mul, step_sq, inv_pow, mul_pow]
        have := rate_pos
        field_simp
      calc _ ≤ A' * step N ^ (2 * K + 2) := h0.trans h1
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hA0) hpow
    · have hex : ∃ m, n ≤ m ∧ step N * point (5 / 6) N m ^ 4 ≤ 1 := by
        refine ⟨⌊(5 / 6 : ℝ) * N⌋₊, Nat.le_floor (by linarith), hcentre _ ?_⟩
        rw [abs_le]
        constructor <;> linarith [Nat.floor_le (show 0 ≤ (5 / 6 : ℝ) * N by positivity),
          Nat.lt_floor_add_one ((5 / 6 : ℝ) * N)]
      obtain ⟨hnm, hmw⟩ := Nat.find_spec hex
      set m := Nat.find hex with hm
      have hne : n ≠ m := fun h => hout (h ▸ hmw)
      have hmle : (m : ℝ) ≤ 5 / 6 * N := by
        refine le_trans (Nat.cast_le.2 (Nat.find_le ⟨Nat.le_floor (by linarith), hcentre _ ?_⟩))
          (Nat.floor_le (by positivity))
        rw [abs_le]
        constructor <;> linarith [Nat.floor_le (show 0 ≤ (5 / 6 : ℝ) * N by positivity),
          Nat.lt_floor_add_one ((5 / 6 : ℝ) * N)]
      have hmN : m < N := by
        have : (m : ℝ) < N := by linarith
        exact_mod_cast this
      have hprev : ¬step N * point (5 / 6) N (m - 1) ^ 4 ≤ 1 := fun h =>
        Nat.find_min hex (show m - 1 < m by omega) ⟨by omega, h⟩
      have h1 := hedge m hmN hmw (hnb m (m - 1) (by
        rw [Nat.cast_sub (show 1 ≤ m by omega)]; norm_num) hprev)
      refine (Real.exp_le_exp.2 ?_).trans (h1.trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hA'0) hpow))
      linarith [partialSum_le_of_middle hnm hmid.le (by linarith) (show 0 < N by omega)]
  · set P : ℕ → Prop := fun m => 5 * (N : ℝ) ≤ 6 * m ∧ step N * point (5 / 6) N m ^ 4 ≤ 1 with hP
    classical
    set m := Nat.findGreatest P n with hm
    have hw : P m := by
      refine Nat.findGreatest_spec (m := ⌈(5 / 6 : ℝ) * N⌉₊) (Nat.ceil_le.2 (by linarith))
        ⟨by linarith [Nat.le_ceil ((5 / 6 : ℝ) * N)], hcentre _ ?_⟩
      rw [abs_le]
      constructor <;> linarith [Nat.le_ceil ((5 / 6 : ℝ) * N),
        Nat.ceil_lt_add_one (show 0 ≤ (5 / 6 : ℝ) * N by positivity)]
    have hmn : m ≤ n := Nat.findGreatest_le n
    have hne : m ≠ n := fun h => hout (h ▸ hw.2)
    have hnext : ¬step N * point (5 / 6) N (m + 1) ^ 4 ≤ 1 := fun h =>
      Nat.findGreatest_is_greatest (show m < m + 1 by omega) (show m + 1 ≤ n by omega)
        ⟨by push_cast; linarith [hw.1], h⟩
    have h1 := hedge m (by omega) hw.2 (hnb m (m + 1) (by push_cast; norm_num) hnext)
    refine (Real.exp_le_exp.2 ?_).trans (h1.trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hA'0) hpow))
    linarith [partialSum_le_of_right hmn hw.1 hn]

/-- The normalised sum differs from the window sum of `exp R` by `O(N ^ (-K))`. -/
theorem exists_normalisedSum_sub_le (K : ℕ) :
    ∃ C, ∀ᶠ N : ℕ in atTop,
      |normalisedSum N - windowSum gauss (5 / 6) (fun η t => Real.exp (remainder (K + 3) η t)) N| ≤
        C * ((N : ℝ)⁻¹) ^ K := by
  set G : ℝ → ℝ → ℝ := fun η t => Real.exp (remainder (K + 3) η t)
  obtain ⟨E, hE⟩ := exists_window_eq (K := K)
  obtain ⟨A, hA⟩ := exists_outside_le K
  have hlim := tendsto_windowSum gauss_pos (show (0 : ℝ) < 5 / 6 by norm_num) (by norm_num)
    (isBound_exp_remainder_sub_one (K := K + 3) (by omega))
  refine ⟨2 * |E| * (Real.sqrt (π / gauss) + 1) + |A|, ?_⟩
  have hsmall : ∀ᶠ N : ℕ in atTop, |E| * step N ^ (2 * K + 2) ≤ 1 := by
    have := (tendsto_step.pow (2 * K + 2)).const_mul |E|
    rw [zero_pow (by omega), mul_zero] at this
    exact this.eventually_le_const one_pos
  filter_upwards [hE, hA, hsmall, eventually_ge_atTop 1,
    hlim.eventually_le_const (show Real.sqrt (π / gauss) < Real.sqrt (π / gauss) + 1 by linarith)]
    with N hw ho hs hN hW
  have hη0 := step_pos hN
  have hη1 := step_le_one hN
  have hN' : step N * step N * N = 1 := by
    rw [← sq, step_sq, inv_mul_cancel₀]; positivity
  have hpK : step N ^ (2 * K + 2) ≤ ((N : ℝ)⁻¹) ^ K := by
    rw [← step_sq, ← pow_mul]
    exact pow_le_pow_of_le_one hη0.le hη1 (by omega)
  rw [normalisedSum, windowSum, ← sum_filter_add_sum_filter_not (range N)
    (fun n => step N * point (5 / 6) N n ^ 4 ≤ 1), mul_add, add_sub_right_comm, ← mul_sub,
    ← sum_sub_distrib, add_mul]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_of_pos hη0]
    calc _ ≤ step N * ∑ n ∈ (range N).filter (fun n => step N * point (5 / 6) N n ^ 4 ≤ 1),
          Real.exp (-gauss * point (5 / 6) N n ^ 2) * G (step N) (point (5 / 6) N n) *
            (2 * |E| * step N ^ (2 * K + 2)) := by
          refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans
            (sum_le_sum fun n hn => ?_)) hη0.le
          rw [mem_filter, mem_range] at hn
          obtain ⟨ε, hε, he⟩ := hw n hn.1 hn.2
          have hε' : |ε| ≤ |E| * step N ^ (2 * K + 2) :=
            hε.trans (mul_le_mul_of_nonneg_right (le_abs_self E) (by positivity))
          have h2 : |Real.exp ε - 1| ≤ 2 * |ε| := Real.abs_exp_sub_one_le (hε'.trans hs)
          rw [he, Real.exp_add, Real.exp_add, ← mul_sub_one, abs_mul,
            abs_of_pos (mul_pos (Real.exp_pos _) (Real.exp_pos _))]
          exact mul_le_mul_of_nonneg_left (h2.trans (by linarith))
            (mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _))
      _ = windowSum gauss (5 / 6) G N * (2 * |E| * step N ^ (2 * K + 2)) := by
          rw [← sum_mul, windowSum]; ring
      _ ≤ (Real.sqrt (π / gauss) + 1) * (2 * |E| * ((N : ℝ)⁻¹) ^ K) :=
          mul_le_mul hW (mul_le_mul_of_nonneg_left hpK (by positivity)) (by positivity)
            (by positivity)
      _ = _ := by ring
  · rw [abs_mul, abs_of_pos hη0]
    calc _ ≤ step N * ((N : ℝ) * (|A| * step N ^ (2 * K + 2))) := by
          refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans
            ((sum_le_card_nsmul _ _ (|A| * step N ^ (2 * K + 2)) fun n hn => ?_).trans ?_)) hη0.le
          · rw [mem_filter, mem_range] at hn
            rw [abs_of_pos (Real.exp_pos _)]
            exact (ho n hn.1 hn.2).trans
              (mul_le_mul_of_nonneg_right (le_abs_self A) (by positivity))
          · rw [nsmul_eq_mul]
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact_mod_cast (card_filter_le _ _).trans (card_range N).le
      _ = |A| * step N ^ (2 * K + 1) := by linear_combination |A| * step N ^ (2 * K + 1) * hN'
      _ ≤ _ := by
          rw [← step_sq, ← pow_mul]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hη0.le hη1 (by omega)) (abs_nonneg _)

/-- The Gaussian normalisation is `3 ^ (-1/4)`. -/
theorem sqrt_pi_div_gauss : Real.sqrt (π / gauss) = (3 : ℝ) ^ (-(1 / 4 : ℝ)) := by
  have h : π / gauss = (3 : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [gauss, Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow]
    field_simp
  rw [h, Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num)]
  norm_num

/-- The normalised sum has one expansion in powers of `1/N` to every order, with leading
coefficient `3 ^ (-1/4)`. -/
theorem exists_normalisedSum_expansion :
    ∃ c : ℕ → ℝ, c 0 = (3 : ℝ) ^ (-(1 / 4 : ℝ)) ∧ ∀ K, ∃ C : ℝ, ∀ᶠ N : ℕ in atTop,
      |normalisedSum N - ∑ i ∈ range K, c i * ((N : ℝ)⁻¹) ^ i| ≤ C * ((N : ℝ)⁻¹) ^ K := by
  obtain ⟨c, hc⟩ := exists_coefficients (s := normalisedSum) fun K => by
    obtain ⟨C₁, h₁⟩ := exists_normalisedSum_sub_le K
    obtain ⟨c, C₂, h₂⟩ := exists_windowSum_expansion gauss_pos
      (show (0 : ℝ) < 5 / 6 by norm_num) (by norm_num)
      (hasExpansion_exp_remainder (K := K + 3) (by omega) (2 * K + 1))
    refine ⟨c, C₁ + C₂, ?_⟩
    filter_upwards [h₁, h₂] with N h1 h2
    rw [abs_le] at h1 h2 ⊢
    rw [add_mul]
    constructor <;> linarith
  refine ⟨c, ?_, hc⟩
  obtain ⟨C, hC⟩ := hc 1
  obtain ⟨D, hD⟩ := exists_normalisedSum_sub_le 1
  have hlim := tendsto_windowSum gauss_pos (show (0 : ℝ) < 5 / 6 by norm_num) (by norm_num)
    (isBound_exp_remainder_sub_one (K := 1 + 3) (by omega))
  have hx : Tendsto (fun N : ℕ => ((N : ℝ)⁻¹) ^ 1) atTop (𝓝 0) := by
    simpa using tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)
  have h1 : Tendsto normalisedSum atTop (𝓝 (Real.sqrt (π / gauss))) := by
    have : Tendsto (fun N => normalisedSum N -
        windowSum gauss (5 / 6) (fun η t => Real.exp (remainder (1 + 3) η t)) N) atTop (𝓝 0) :=
      squeeze_zero_norm' hD (by simpa using hx.const_mul D)
    simpa using this.add hlim
  have h2 : Tendsto normalisedSum atTop (𝓝 (c 0)) := by
    have : Tendsto (fun N => normalisedSum N - c 0) atTop (𝓝 0) :=
      squeeze_zero_norm' (hC.mono fun N h => by simpa using h) (by simpa using hx.const_mul C)
    simpa using this.add_const (c 0)
  rw [tendsto_nhds_unique h2 h1, sqrt_pi_div_gauss]

/-- The summand in terms of the partial sum. -/
theorem prod_norm_sq_eq_exp {N n : ℕ} (hn : n < N) :
    ∏ k ∈ range n, ‖1 - Complex.exp (2 * π * Complex.I / N) ^ (k + 1)‖ ^ 2 =
      Real.exp (2 * partialSum N n) := by
  rw [partialSum, mul_sum, Real.exp_sum]
  refine prod_congr rfl fun k hk => ?_
  have hN : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have h0 : 0 < ((k : ℝ) + 1) / N := by positivity
  have h1 : ((k : ℝ) + 1) / N < 1 := by
    rw [div_lt_one hN]
    have : k + 1 < N := by have := mem_range.1 hk; omega
    exact_mod_cast this
  rw [show Complex.exp (2 * π * Complex.I / N) ^ (k + 1) =
      Complex.exp (((2 * π * (((k : ℝ) + 1) / N) : ℝ) : ℂ) * Complex.I) by
    rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring,
    norm_one_sub_exp h0 h1, logSin, two_mul (log _), Real.exp_add,
    Real.exp_log (by have := sin_pi_mul_pos h0 h1; positivity), sq]

/-- The asymptotic expansion of the Kashaev invariant of the figure-eight knot: with
`ς = 2 Λ(π/6) / π` there are constants `κ_i`, `κ_0 = 1`, such that for every `K` the quotient of the
sum by `e ^ (Nς) N ^ (3/2) 3 ^ (-1/4)` is `∑_{i < K} κ_i (2πi/N) ^ i + O(N ^ (-K))`. -/
theorem exists_asymptotic_expansion :
    ∃ κ : ℕ → ℂ, κ 0 = 1 ∧ ∀ K : ℕ, ∃ C : ℝ, ∀ᶠ N : ℕ in atTop,
      ‖(∑ n ∈ range N, ((∏ k ∈ range n,
          ‖1 - Complex.exp (2 * π * Complex.I / N) ^ (k + 1)‖ ^ 2 : ℝ) : ℂ)) /
          ((Real.exp (N * (2 * Hyperbolic.lobachevsky (π / 6) / π)) * (N : ℝ) ^ (3 / 2 : ℝ) *
            (3 : ℝ) ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) -
        ∑ i ∈ range K, κ i * (2 * π * Complex.I / N) ^ i‖ ≤ C * ((N : ℝ)⁻¹) ^ K := by
  obtain ⟨c, hc0, hc⟩ := exists_normalisedSum_expansion
  set w := (3 : ℝ) ^ (-(1 / 4 : ℝ)) with hw
  have hw0 : 0 < w := Real.rpow_pos_of_pos (by norm_num) _
  refine ⟨fun i => ((c i / w : ℝ) : ℂ) / (2 * π * Complex.I) ^ i, ?_, fun K => ?_⟩
  · simp [hc0, div_self hw0.ne']
  obtain ⟨C, hC⟩ := hc K
  refine ⟨C / w, ?_⟩
  filter_upwards [hC, eventually_ge_atTop 1] with N hN hN1
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN1
  have hs : (∑ n ∈ range N, Real.exp (2 * partialSum N n)) /
      (Real.exp (N * (2 * Hyperbolic.lobachevsky (π / 6) / π)) * (N : ℝ) ^ (3 / 2 : ℝ) * w) =
      normalisedSum N / w := by
    rw [normalisedSum, ← rate_eq, mul_sum, sum_div, sum_div]
    refine sum_congr rfl fun n _ => ?_
    rw [Real.exp_sub, Real.exp_sub, Real.exp_log hN0, step,
      show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hN0, Real.rpow_one,
      ← Real.sqrt_eq_rpow]
    field_simp
  have hk : ∀ i ∈ range K, ((c i / w : ℝ) : ℂ) / (2 * π * Complex.I) ^ i *
      (2 * π * Complex.I / N) ^ i = ((c i * ((N : ℝ)⁻¹) ^ i / w : ℝ) : ℂ) := by
    intro i _
    have : (2 * π * Complex.I : ℂ) ^ i ≠ 0 :=
      pow_ne_zero _ (mul_ne_zero (mul_ne_zero two_ne_zero (by exact_mod_cast pi_ne_zero))
        Complex.I_ne_zero)
    rw [div_pow, div_mul_div_comm, mul_comm ((2 * π * Complex.I : ℂ) ^ i) ((N : ℂ) ^ i),
      mul_div_mul_right _ _ this]
    push_cast
    rw [inv_pow]
    ring
  rw [sum_congr rfl hk, ← Complex.ofReal_sum, sum_congr rfl fun n hn =>
    prod_norm_sq_eq_exp (mem_range.1 hn), ← Complex.ofReal_sum,
    ← Complex.ofReal_div, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, hs, ← sum_div,
    ← sub_div, abs_div, abs_of_pos hw0, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right hN hw0.le

end VolumeConjecture.FigureEightExpansion
