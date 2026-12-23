import Canon.Other.Proofs.Lemmas.KnotPolynomial.VolumeConjecture.SixOne.Laplace

/-!
# Growth of the double sum of `6₁`

The double sum of `6₁` is dominated by the neighbourhood of the saddle of its interpolation, so it
is non-zero for large `N` and its logarithm grows like `N` times the real part of the saddle value.

## Main results

* `Canon.SixOne.eventually_ne_zero_and_tendsto_log_kashaevSum`
-/

noncomputable section

open Complex Finset Filter Topology

namespace Canon.SixOne

open QuantumDilog

variable {N : ℕ} {x₀ y₀ : ℂ}

/-- The logarithm of the modulus of the prefactor is `O(log N)`. -/
theorem exists_abs_log_norm_prefactor_le :
    ∃ C : ℝ, ∀ N : ℕ, 30 ≤ N → |Real.log ‖prefactor N‖| ≤ 2 * Real.log N + C := by
  obtain ⟨C, hC⟩ := FiveTwo.exists_abs_re_qdilog_zero_sub_le
  refine ⟨C, fun N hN => ?_⟩
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  have h := abs_le.1 (hC N hN)
  have e : Real.log ‖prefactor N‖ =
      Real.log N - ((qdilog N (1 / (2 * N))).re - N * (dilog (1 / 2)).re) := by
    rw [prefactor, norm_mul, norm_neg, norm_mul, norm_exp, norm_exp, Complex.norm_natCast,
      show (Real.pi * I / (2 * N) : ℂ).re = 0 by simp [Complex.div_re], Real.exp_zero, mul_one,
      Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]
    simp
    ring
  have hl := Real.log_natCast_nonneg N
  rw [e]
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- The logarithm of the modulus of a summand is `N` times the real potential up to `O(log N)`. -/
theorem log_norm_summand_le (hN : 6 ≤ N) {n k : ℕ} (hk : k ≤ n) (hn : n < N) :
    Real.log ‖summand N n k‖ ≤
        N * realValue ((n : ℝ) / N) ((k : ℝ) / N - (n : ℝ) / N / 2) + 5 * (Real.log N + 4) ∧
      0 < ‖summand N n k‖ := by
  have : NeZero N := ⟨by omega⟩
  have hq := isPrimitiveRoot_root (NeZero.ne N)
  have hpos : ∀ m, m < N → 0 < ‖qPochhammer (root N) m‖ := fun m hm =>
    norm_pos_iff.2 (Kashaev.qPochhammer_ne_zero hq hm)
  have hconj : ‖qPochhammer (root N)⁻¹ n‖ = ‖qPochhammer (root N) n‖ := by
    rw [Kashaev.qPochhammer_inv (hq.ne_zero (NeZero.ne N)), norm_mul, norm_mul, norm_pow, norm_inv,
      norm_pow, norm_neg, norm_one, hq.norm'_eq_one (NeZero.ne N)]
    simp
  have p1 := hpos n hn
  have p2 := hpos k (by omega)
  have p3 := hpos (n - k) (by omega)
  have e : ‖summand N n k‖ = ‖qPochhammer (root N) n‖ * ‖qPochhammer (root N) n‖ *
      (‖qPochhammer (root N) n‖ /
        (‖qPochhammer (root N) k‖ * ‖qPochhammer (root N) (n - k)‖)) := by
    rw [summand, norm_mul, norm_mul, norm_mul, norm_div, norm_mul, norm_inv, norm_pow, hconj,
      hq.norm'_eq_one (NeZero.ne N), one_pow, inv_one, mul_one]
  rw [e]
  refine ⟨?_, by positivity⟩
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul p1.ne' p1.ne',
    Real.log_div p1.ne' (by positivity), Real.log_mul p2.ne' p3.ne']
  have h1 := abs_le.1 (abs_log_norm_qPochhammer_add_le hN hn)
  have h2 := abs_le.1 (abs_log_norm_qPochhammer_add_le hN (show k < N by omega))
  have h3 := abs_le.1 (abs_log_norm_qPochhammer_add_le hN (show n - k < N by omega))
  rw [Nat.cast_sub hk] at h3
  rw [realValue, show (n : ℝ) / N / 2 + ((k : ℝ) / N - (n : ℝ) / N / 2) = (k : ℝ) / N by ring,
    show (n : ℝ) / N / 2 - ((k : ℝ) / N - (n : ℝ) / N / 2) = ((n : ℝ) - k) / N by ring]
  simp only [root] at h1 h2 h3 ⊢
  linarith [show (N : ℝ) * ((-3 * lobachevsky (Real.pi * ((n : ℝ) / N)) +
      lobachevsky (Real.pi * ((k : ℝ) / N)) + lobachevsky (Real.pi * (((n : ℝ) - k) / N))) /
          Real.pi) =
    -3 * (N * lobachevsky (Real.pi * ((n : ℝ) / N)) / Real.pi) +
      N * lobachevsky (Real.pi * ((k : ℝ) / N)) / Real.pi +
        N * lobachevsky (Real.pi * (((n : ℝ) - k) / N)) / Real.pi by ring]

/-- The summands outside the parallelogram are exponentially smaller than the saddle value. -/
theorem norm_summand_le (hs : IsSaddle x₀ y₀) (hN : 2000 ≤ N) {n k : ℕ} (hk : k ≤ n) (hn : n < N)
    (hout : ¬(n ∈ Ico (leftEnd N) (rightEnd N) ∧ k ∈ Ico (lowerEnd N n) (upperEnd N n))) :
    ‖summand N n k‖ ≤
      Real.exp (N * ((potential x₀ y₀).re - 1 / 500) + 5 * (Real.log N + 4)) := by
  obtain ⟨h, hpos⟩ := log_norm_summand_le (by omega) hk hn
  rw [← Real.exp_log hpos]
  refine Real.exp_le_exp.2 (h.trans ?_)
  obtain ⟨-, -, ha, hb⟩ := rectEnds hN
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  have hd : ∀ {i j : ℕ}, i ≤ j → (i : ℝ) / N ≤ (j : ℝ) / N := fun h =>
    div_le_div_of_nonneg_right (Nat.cast_le.2 h) hN'.le
  have hx1 : (n : ℝ) / N ≤ 1 := (div_le_one hN').2 (Nat.cast_le.2 hn.le)
  have hk' := hd hk
  have hk0 : 0 ≤ (k : ℝ) / N := by positivity
  have hv := le_re_potential_saddle hs
  suffices realValue ((n : ℝ) / N) ((k : ℝ) / N - (n : ℝ) / N / 2) ≤ 4991 / 10000 by
    linarith [mul_le_mul_of_nonneg_left
      (this.trans (show (4991 / 10000 : ℝ) ≤ (potential x₀ y₀).re - 1 / 500 by linarith)) hN'.le]
  have hw : |(k : ℝ) / N - (n : ℝ) / N / 2| ≤ (n : ℝ) / N / 2 :=
    abs_le.2 ⟨by linarith, by linarith⟩
  set x := (n : ℝ) / N with hx
  rcases le_total x (1 / 2) with hx0 | hx0
  · linarith [realValue_half_le (by positivity) hx0 hw]
  rcases lt_or_ge n (leftEnd N) with h1 | h1
  · linarith [realValue_left_le hx0 ((hd h1.le).trans (by linarith [ha.2])) hw]
  rcases le_or_gt (rightEnd N) n with h2 | h2
  · linarith [realValue_right_le (le_trans (by linarith [hb.1]) (hd h2)) hx1 hw]
  obtain ⟨-, -, -, -, -, u1, -, l1, -⟩ := innerEnds hN (Finset.mem_Ico.2 ⟨h1, h2⟩)
  have e : (2 * (n : ℝ) + 1) / (2 * N) / 2 = x / 2 + 1 / (4 * N) := by
    rw [hx]; field_simp; ring
  have h4 : 0 ≤ 1 / (4 * (N : ℝ)) := by positivity
  rw [Finset.mem_Ico, Finset.mem_Ico] at hout
  have hor : k < lowerEnd N n ∨ upperEnd N n ≤ k := by omega
  refine realValue_edge_le hx0 hx1 ?_ hw
  rw [e] at u1 l1
  rcases hor with h3 | h3
  · have := hd (show k + 1 ≤ lowerEnd N n from h3)
    rw [Nat.cast_add, Nat.cast_one, add_div] at this
    have : 1 / (4 * (N : ℝ)) ≤ 1 / N := div_le_div_of_nonneg_left zero_le_one hN' (by linarith)
    rw [abs_of_nonpos (by linarith)]
    linarith
  · have := hd h3
    rw [abs_of_nonneg (by linarith)]
    linarith

/-- The sum splits into the parallelogram and a small rest. -/
theorem norm_kashaevSum_sub_le (hs : IsSaddle x₀ y₀) (hN : 2000 ≤ N) :
    ‖kashaevSum N - prefactor N * rectangleSum N‖ ≤
      N * N * Real.exp (N * ((potential x₀ y₀).re - 1 / 500) + 5 * (Real.log N + 4)) := by
  obtain ⟨-, hle, -, -⟩ := rectEnds hN
  set T := (range N).sigma fun n => range (n + 1) with hT
  set R := (Ico (leftEnd N) (rightEnd N)).sigma fun n => Ico (lowerEnd N n) (upperEnd N n) with hR
  have hsub : R ⊆ T := fun p hp => by
    rw [hR, mem_sigma] at hp
    obtain ⟨-, h, -⟩ := innerEnds hN hp.1
    simp only [hT, mem_sigma, mem_range, Finset.mem_Ico] at hp ⊢
    omega
  have e1 : kashaevSum N = ∑ p ∈ T, summand N p.1 p.2 := by rw [kashaevSum, sum_sigma]
  have e2 : prefactor N * rectangleSum N = ∑ p ∈ R, summand N p.1 p.2 := by
    rw [rectangleSum, mul_sum, sum_sigma]
    refine sum_congr rfl fun n hn => ?_
    obtain ⟨-, h, -⟩ := innerEnds hN hn
    rw [mul_sum]
    refine sum_congr rfl fun k hk => ?_
    rw [Finset.mem_Ico] at hn hk
    exact (summand_eq (by omega) (by omega)).symm
  rw [e1, e2, ← sum_sdiff hsub, add_sub_cancel_right]
  refine (norm_sum_le_of_le _ (n := fun _ =>
      Real.exp (N * ((potential x₀ y₀).re - 1 / 500) + 5 * (Real.log N + 4)))
    fun p hp => ?_).trans ?_
  · simp only [Finset.mem_sdiff, hT, hR, mem_sigma, mem_range] at hp
    exact norm_summand_le hs hN (by omega) hp.1.1 hp.2
  · rw [sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    have h : (T \ R).card ≤ N * N := by
      refine (card_le_card sdiff_subset).trans ?_
      rw [hT, card_sigma]
      refine (sum_le_card_nsmul _ _ N fun n hn => ?_).trans (by simp)
      rw [card_range]
      exact mem_range.1 hn
    exact_mod_cast h

/-- The double sum divided by its predicted size tends to a non-zero limit. -/
theorem exists_tendsto_kashaevSum_div (hs : IsSaddle x₀ y₀) : ∃ G : ℂ, G ≠ 0 ∧
    Tendsto (fun N : ℕ => kashaevSum N / (prefactor N * N * exp (N * potential x₀ y₀))) atTop
      (𝓝 G) := by
  obtain ⟨G, hG, hlim⟩ := exists_tendsto_rectangleIntegral hs
  obtain ⟨C, hC⟩ := exists_abs_log_norm_prefactor_le
  obtain ⟨K, hK⟩ := exists_norm_rectangleSum_sub_le hs
  refine ⟨G, hG, ?_⟩
  set v := (potential x₀ y₀).re
  set Z : ℕ → ℂ := fun N => prefactor N * N * exp (N * potential x₀ y₀)
  have hpre : ∀ N : ℕ, 0 < N → prefactor N ≠ 0 := fun N hN => by
    simp [prefactor, Nat.cast_ne_zero.2 hN.ne']
  have hpow : ∀ p : ℕ, ∀ c : ℝ, 0 < c →
      Tendsto (fun N : ℕ => (N : ℝ) ^ p * Real.exp (-c * N)) atTop (𝓝 0) := fun p c hc => by
    have := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero p c hc).comp tendsto_natCast_atTop_atTop
    simpa [Function.comp_def, Real.rpow_natCast] using this
  have h1 : Tendsto (fun N : ℕ => (kashaevSum N - prefactor N * rectangleSum N) / Z N) atTop
      (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by simpa using
      (hpow 8 (1 / 500) (by norm_num)).const_mul (Real.exp (20 + C)) : Tendsto
        (fun N : ℕ => Real.exp (20 + C) * ((N : ℝ) ^ 8 * Real.exp (-(1 / 500) * N))) atTop (𝓝 0))
    filter_upwards [eventually_ge_atTop 2000] with N hN
    have hN' : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
    have hp := hpre N (by omega)
    have hlow : Real.exp (-(2 * Real.log N + C)) ≤ ‖prefactor N‖ := by
      rw [← Real.exp_log (norm_pos_iff.2 hp), Real.exp_le_exp]
      linarith [(abs_le.1 (hC N (by omega))).1]
    rw [norm_div, norm_mul, norm_mul, norm_exp, Complex.norm_natCast, mul_re, natCast_re,
      natCast_im, zero_mul, sub_zero, div_le_iff₀ (by positivity)]
    refine (norm_kashaevSum_sub_le hs hN).trans ?_
    calc (N : ℝ) * N * Real.exp (N * (v - 1 / 500) + 5 * (Real.log N + 4))
        = Real.exp (20 + C) * (N ^ 8 * Real.exp (-(1 / 500) * N)) *
            (Real.exp (-(2 * Real.log N + C)) * N * Real.exp (N * v)) := by
          have e : ∀ p : ℕ, (N : ℝ) ^ p = Real.exp (p * Real.log N) := fun p => by
            rw [← Real.log_pow, Real.exp_log (by positivity)]
          rw [e 8, show (N : ℝ) = Real.exp ((1 : ℕ) * Real.log N) by rw [← e, pow_one]]
          simp only [← Real.exp_add, Real.log_exp]
          push_cast
          ring_nf
      _ ≤ _ := by gcongr
  have h2 : Tendsto (fun N : ℕ => (rectangleSum N - N ^ 2 * rectangleIntegral N x₀.im y₀.im) /
      (N * exp (N * potential x₀ y₀))) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by simpa using
      (hpow 1 (1 / 100000000) (by norm_num)).const_mul (13 * Real.exp K) : Tendsto
        (fun N : ℕ => 13 * Real.exp K * ((N : ℝ) ^ 1 * Real.exp (-(1 / 100000000) * N))) atTop (𝓝
            0))
    filter_upwards [eventually_ge_atTop 2000] with N hN
    have hN' : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
    rw [norm_div, norm_mul, norm_exp, Complex.norm_natCast, mul_re, natCast_re, natCast_im,
      zero_mul, sub_zero, div_le_iff₀ (by positivity)]
    refine (hK N hN).trans (le_of_eq ?_)
    rw [errorBound, show (N : ℝ) * (v - 1 / 100000000) + K = K + -(1 / 100000000) * N + N * v by
        ring,
      Real.exp_add, Real.exp_add, pow_one]
    ring
  have := (h1.add h2).add hlim
  rw [zero_add, zero_add] at this
  refine this.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have := hpre N hN
  have := exp_ne_zero ((N : ℂ) * potential x₀ y₀)
  simp only [Z]
  field_simp
  ring

/-- For a saddle, the double sum of `6₁` is eventually non-zero and its logarithm grows like `N`
times the real part of the saddle value. -/
theorem eventually_ne_zero_and_tendsto_log_kashaevSum {x₀ y₀ : ℂ} (hs : IsSaddle x₀ y₀) :
    (∀ᶠ N : ℕ in atTop, kashaevSum N ≠ 0) ∧
      Tendsto (fun N : ℕ => Real.log ‖kashaevSum N‖ / N) atTop (𝓝 (potential x₀ y₀).re) := by
  obtain ⟨G, hG, hratio⟩ := exists_tendsto_kashaevSum_div hs
  obtain ⟨C, hC⟩ := exists_abs_log_norm_prefactor_le
  have hne := hratio.eventually_ne hG
  refine ⟨hne.mono fun N hN h => hN (by rw [h, zero_div]), ?_⟩
  have hlogN : Tendsto (fun N : ℕ => Real.log N / N) atTop (𝓝 0) := by
    have h1 := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
      tendsto_natCast_atTop_atTop
    simpa [Function.comp_def] using h1
  have h3 : Tendsto (fun N : ℕ => Real.log ‖prefactor N‖ / N) atTop (𝓝 0) := by
    have hbd := (hlogN.const_mul 2).add (tendsto_const_div_atTop_nhds_zero_nat C)
    rw [mul_zero, zero_add] at hbd
    refine squeeze_zero_norm' ?_ hbd
    filter_upwards [eventually_ge_atTop 30] with N hN
    rw [norm_div, Real.norm_eq_abs, Real.norm_natCast, ← mul_div_assoc, ← add_div]
    exact div_le_div_of_nonneg_right (hC N hN) (Nat.cast_nonneg N)
  have h4 := (hratio.norm.log (norm_ne_zero_iff.2 hG)).div_atTop
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have := ((h3.add hlogN).add h4).add_const (potential x₀ y₀).re
  rw [add_zero, add_zero, zero_add] at this
  refine this.congr' ?_
  filter_upwards [hne, eventually_gt_atTop 0] with N hN hN0
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN0
  have hp : 0 < ‖prefactor N‖ := norm_pos_iff.2 (by simp [prefactor, Nat.cast_ne_zero.2 hN0.ne'])
  have hk : kashaevSum N ≠ 0 := fun h => hN (by rw [h, zero_div])
  rw [norm_div, norm_mul, norm_mul, norm_exp, Complex.norm_natCast, mul_re, natCast_re, natCast_im,
    zero_mul, sub_zero, Real.log_div (norm_ne_zero_iff.2 hk) (by positivity),
    Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_mul hp.ne' hN'.ne', Real.log_exp]
  field_simp
  ring

end Canon.SixOne

end
