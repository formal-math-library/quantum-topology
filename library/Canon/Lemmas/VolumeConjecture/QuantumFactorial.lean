/-
The exponential growth of quantum factorials at a root of unity.
-/
import Canon.Lemmas.VolumeConjecture.LogSinRiemann

/-!
# Quantum factorials at a root of unity

At `q = exp (2πi/n)` the absolute value of the leading coefficient of a quantum factorial `{k}!`
is, up to powers of `n`, the product of the `|2 sin (jπ/n)|` over the `j ≤ k` that `n` does not
divide.  Its logarithm, `VolumeConjecture.logSinFactorial n k`, is `-(n/π) Λ(kπ/n) + o(n)`,
uniformly in `k ≤ 2n`.

## Main results

* `VolumeConjecture.logSinFactorial_self_add`: `n` further factors cost `logSinFactorial n n`.
* `VolumeConjecture.eventually_abs_logSinFactorial_sub_le`: the uniform estimate.
-/

open Real Filter Topology

namespace VolumeConjecture

/-- `∑ log |2 sin (jπ/n)|` over `1 ≤ j ≤ k`; the terms with `n ∣ j` are `log 0 = 0`, so they are
left out. -/
noncomputable def logSinFactorial (n k : ℕ) : ℝ :=
  ∑ i ∈ Finset.range k, log |2 * sin (((i : ℝ) + 1) * (π / n))|

/-- The summand of `logSinFactorial` at a multiple of `n` vanishes. -/
theorem log_abs_two_mul_sin_nat_mul_pi (m : ℕ) : log |2 * sin (m * π)| = 0 := by
  simp [Real.sin_nat_mul_pi]

/-- The quantum factorial has a quasi-period `n`. -/
theorem logSinFactorial_self_add {n : ℕ} (hn : 0 < n) (k : ℕ) :
    logSinFactorial n (n + k) = logSinFactorial n n + logSinFactorial n k := by
  rw [logSinFactorial, Finset.sum_range_add]
  refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have h : (((n + i : ℕ) : ℝ) + 1) * (π / n) = ((i : ℝ) + 1) * (π / n) + π := by
    push_cast
    field_simp
    ring
  rw [h, Real.sin_add_pi, mul_neg, abs_neg]

/-- A summand of `logSinFactorial n k`, `k < n`, is at most `log 2 + log n` in absolute value. -/
theorem abs_log_abs_two_mul_sin_le_log_nat {n j : ℕ} (hj : 0 < j) (hjn : j < n) :
    abs (log |2 * sin ((j : ℝ) * (π / n))|) ≤ log 2 + log n := by
  have hn : (0 : ℝ) < n := by exact_mod_cast hj.trans hjn
  have hpi := Real.pi_pos
  set p := (j : ℝ) * (π / n) with hp
  have hp0 : 1 / (n : ℝ) * π ≤ p := by
    rw [hp, one_div, inv_mul_eq_div]
    exact le_mul_of_one_le_left (by positivity) (by exact_mod_cast hj)
  have hp1 : p ≤ π - π / n := by
    have h : (j : ℝ) + 1 ≤ n := by exact_mod_cast hjn
    have h' := mul_le_mul_of_nonneg_right h (show (0 : ℝ) ≤ π / n by positivity)
    rw [add_mul, one_mul, mul_div_cancel₀ _ hn.ne'] at h'
    linarith
  have hp' : 1 / (n : ℝ) * π = π / n := by ring
  have hlow : 2 / (n : ℝ) ≤ sin p := by
    have hle : π / n ≤ π / 2 ∨ π / 2 < π / n := le_or_gt _ _
    rcases hle with hle | hle
    · have h1 : sin (π / n) ≤ sin p := by
        rcases le_or_gt p (π / 2) with h | h
        · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [show 0 < π / n by positivity]) h
            (by linarith)
        · rw [← Real.sin_pi_sub p]
          exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [show 0 < π / n by positivity])
            (by linarith) (by linarith)
      have h2 := Real.mul_le_sin (show 0 ≤ π / n by positivity) hle
      have h3 : 2 / π * (π / n) = 2 / (n : ℝ) := by field_simp
      linarith
    · linarith
  have hpos : 0 < sin p := lt_of_lt_of_le (by positivity) hlow
  rw [abs_of_pos (show 0 < 2 * sin p by positivity), Real.log_mul two_ne_zero hpos.ne', abs_le]
  have h2 : log (2 / (n : ℝ)) ≤ log (sin p) := Real.log_le_log (by positivity) hlow
  rw [Real.log_div two_ne_zero hn.ne'] at h2
  have h3 : log (sin p) ≤ 0 := Real.log_nonpos hpos.le (Real.sin_le_one p)
  have h4 : 0 ≤ log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have h5 : 0 ≤ log 2 := Real.log_nonneg one_le_two
  constructor <;> linarith

/-- The estimate for a fixed `n` and `k < n`, in terms of a modulus of continuity `ω` of the
Lobachevsky function at distance `π/n`. -/
theorem abs_mul_logSinFactorial_add_lobachevsky_le {n k : ℕ} (hk : k < n) {ω : ℝ}
    (hω : ∀ x ∈ Set.Icc 0 π, ∀ y ∈ Set.Icc 0 π, |x - y| ≤ π / n →
      |Hyperbolic.lobachevsky x - Hyperbolic.lobachevsky y| ≤ ω) :
    |π / n * logSinFactorial n k + Hyperbolic.lobachevsky (k * (π / n))| ≤
      2 * (π / n * (log 2 + log n) + ω) := by
  have hpi := Real.pi_pos
  have hn : (0 : ℝ) < n := by exact_mod_cast (lt_of_le_of_lt k.zero_le hk)
  set h := π / (n : ℝ) with hh
  have hh0 : 0 < h := by positivity
  have hnh : (n : ℝ) * h = π := mul_div_cancel₀ _ hn.ne'
  have hω0 : 0 ≤ ω := by simpa [hh0.le] using hω 0 ⟨le_rfl, hpi.le⟩ 0 ⟨le_rfl, hpi.le⟩
  have hmem : ∀ i : ℕ, i ≤ n → (i : ℝ) * h ∈ Set.Icc 0 π := fun i hi =>
    ⟨by positivity, hnh ▸ mul_le_mul_of_nonneg_right (by exact_mod_cast hi) hh0.le⟩
  have hω' : ∀ i : ℕ, i < n → |Hyperbolic.lobachevsky (0 + i * h) -
      Hyperbolic.lobachevsky (0 + ((i : ℝ) + 1) * h)| ≤ ω := fun i hi => by
    rw [zero_add, zero_add]
    refine hω _ (hmem i hi.le) _ ?_ (by ring_nf; rw [abs_neg, abs_of_pos hh0])
    have := hmem (i + 1) hi
    push_cast at this
    exact this
  have hB : ∀ i : ℕ, i < k →
      abs (log |2 * sin (0 + ((i : ℝ) + 1) * h)|) ≤ log 2 + log n := fun i hi => by
    rw [zero_add]
    have := abs_log_abs_two_mul_sin_le_log_nat (Nat.succ_pos i) (show i + 1 < n by omega)
    push_cast at this
    exact this
  have hB0 : 0 ≤ log 2 + log (n : ℝ) :=
    add_nonneg (Real.log_nonneg one_le_two) (Real.log_natCast_nonneg n)
  set m := min k (n / 2) with hm
  have h1 := abs_mul_sum_Ico_log_abs_two_mul_sin_sub_le (h := h) (u := 0) hh0 (s := 0) (t := m)
    (Nat.zero_le _) (fun h0 => Or.inr (monotoneOn_log_abs_two_mul_sin.mono
      (Set.Icc_subset_Ioc (by push_cast; linarith) (by
        have : (2 : ℝ) * m ≤ n := by exact_mod_cast (show 2 * m ≤ n by omega)
        nlinarith))))
    (fun i hi => hB i (by have := Finset.mem_Ico.1 hi; omega))
    (fun _ => hω' 0 (by omega)) hB0 hω0
  have h2 := abs_mul_sum_Ico_log_abs_two_mul_sin_sub_le (h := h) (u := 0) hh0 (s := m) (t := k)
    (min_le_left _ _) (fun hmk => Or.inl (antitoneOn_log_abs_two_mul_sin.mono
      (Set.Icc_subset_Ico (by
        have : (n : ℝ) ≤ 2 * ((m : ℝ) + 1) := by exact_mod_cast (show n ≤ 2 * (m + 1) by omega)
        nlinarith) (by
        have : (k : ℝ) < n := by exact_mod_cast hk
        nlinarith))))
    (fun i hi => hB i (Finset.mem_Ico.1 hi).2)
    (fun _ => hω' m (by omega)) hB0 hω0
  have hsplit : logSinFactorial n k = ∑ i ∈ Finset.Ico 0 m, log |2 * sin (0 + ((i : ℝ) + 1) * h)| +
      ∑ i ∈ Finset.Ico m k, log |2 * sin (0 + ((i : ℝ) + 1) * h)| := by
    rw [Finset.sum_Ico_consecutive _ (Nat.zero_le _) (min_le_left _ _), ← Finset.range_eq_Ico]
    simp only [logSinFactorial, zero_add, hh]
  simp only [Nat.cast_zero, zero_mul, add_zero, zero_add, Hyperbolic.lobachevsky_zero] at h1
  simp only [zero_add] at h2
  simp only [zero_add] at hsplit
  rw [hsplit, mul_add]
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- **The growth of quantum factorials at a root of unity**: uniformly in `k ≤ 2n`,
`(π/n) ∑ log |2 sin (jπ/n)|` over `j ≤ k`, `n ∤ j`, tends to `-Λ(kπ/n)`. -/
theorem eventually_abs_logSinFactorial_sub_le {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ k ≤ 2 * n,
      |π / n * logSinFactorial n k + Hyperbolic.lobachevsky (k * (π / n))| ≤ ε := by
  have hpi := Real.pi_pos
  have hcont := Hyperbolic.FigureEightLongitude.continuous_lobachevsky
  obtain ⟨d, hd0, hd⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_Icc (a := (0 : ℝ)) (b := π)).uniformContinuousOn_of_continuous hcont.continuousOn)
    (ε / 40) (by positivity)
  have hstep : Tendsto (fun n : ℕ => π / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat π
  have hlog : Tendsto (fun n : ℕ => π / n * (log 2 + log n)) atTop (𝓝 0) := by
    have h2 : Tendsto (fun n : ℕ => Real.log n / (n : ℝ)) atTop (𝓝 0) := by
      have := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
        tendsto_natCast_atTop_atTop
      exact this.congr fun n => by simp
    have := (hstep.mul_const (log 2)).add (h2.const_mul π)
    simp only [zero_mul, mul_zero, add_zero] at this
    exact this.congr fun n => by ring
  filter_upwards [eventually_gt_atTop 0, (tendsto_order.1 hstep).2 d hd0,
    (tendsto_order.1 hlog).2 (ε / 40) (by positivity)] with n hn hnd hnlog
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hω : ∀ x ∈ Set.Icc 0 π, ∀ y ∈ Set.Icc 0 π, |x - y| ≤ π / n →
      |Hyperbolic.lobachevsky x - Hyperbolic.lobachevsky y| ≤ ε / 40 := fun x hx y hy hxy => by
    have := hd x hx y hy (by rw [Real.dist_eq]; exact hxy.trans_lt hnd)
    rw [Real.dist_eq] at this
    exact this.le
  have hlt : ∀ k < n, |π / n * logSinFactorial n k + Hyperbolic.lobachevsky (k * (π / n))| ≤
      ε / 10 := fun k hk => (abs_mul_logSinFactorial_add_lobachevsky_le hk hω).trans (by linarith)
  have hnh : (n : ℝ) * (π / n) = π := mul_div_cancel₀ _ hn'.ne'
  have hself : |π / n * logSinFactorial n n + Hyperbolic.lobachevsky (n * (π / n))| ≤ ε / 4 := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have h1 := hlt m (Nat.lt_succ_self m)
    have h2 : logSinFactorial (m + 1) (m + 1) = logSinFactorial (m + 1) m := by
      rw [logSinFactorial, Finset.sum_range_succ]
      have : ((m : ℝ) + 1) * (π / ((m + 1 : ℕ) : ℝ)) = ((1 : ℕ) : ℝ) * π := by
        push_cast at hnh ⊢
        rw [hnh, one_mul]
      rw [this, log_abs_two_mul_sin_nat_mul_pi, add_zero, logSinFactorial]
    have h3 := hω _ (show (m : ℝ) * (π / ((m + 1 : ℕ) : ℝ)) ∈ Set.Icc 0 π from
      ⟨by positivity, by
        conv_rhs => rw [← hnh]
        exact mul_le_mul_of_nonneg_right (by simp) (by positivity)⟩)
      _ (show ((m + 1 : ℕ) : ℝ) * (π / ((m + 1 : ℕ) : ℝ)) ∈ Set.Icc 0 π by
        rw [hnh]; exact ⟨hpi.le, le_rfl⟩)
      (by push_cast; ring_nf; rw [abs_neg, abs_of_pos (by positivity)])
    rw [h2]
    rw [abs_le] at h1 h3 ⊢
    constructor <;> linarith [h1.1, h1.2, h3.1, h3.2]
  rw [hnh, Hyperbolic.lobachevsky_pi, add_zero] at hself
  have hle : ∀ k ≤ n, |π / n * logSinFactorial n k + Hyperbolic.lobachevsky (k * (π / n))| ≤
      ε / 4 := fun k hk => by
    rcases hk.eq_or_lt with rfl | hk
    · rwa [hnh, Hyperbolic.lobachevsky_pi, add_zero]
    · exact (hlt k hk).trans (by linarith)
  intro k hk
  rcases le_or_gt k n with hkn | hkn
  · exact (hle k hkn).trans (by linarith)
  · obtain ⟨i, rfl⟩ : ∃ i, k = n + i := ⟨k - n, by omega⟩
    have h1 := hle i (by omega)
    have hper : Hyperbolic.lobachevsky (((n + i : ℕ) : ℝ) * (π / n)) =
        Hyperbolic.lobachevsky ((i : ℝ) * (π / n)) := by
      rw [Nat.cast_add, add_mul, hnh, add_comm, Hyperbolic.lobachevsky_add_pi]
    rw [logSinFactorial_self_add hn, hper, mul_add]
    rw [abs_le] at h1 hself ⊢
    constructor <;> linarith [h1.1, h1.2, hself.1, hself.2]

end VolumeConjecture
