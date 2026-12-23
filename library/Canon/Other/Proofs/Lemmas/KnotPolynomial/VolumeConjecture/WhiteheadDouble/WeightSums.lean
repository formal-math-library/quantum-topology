import Canon.Other.Proofs.Lemmas.KnotPolynomial.VolumeConjecture.WhiteheadDouble.Weights

/-!
# Sums of the moduli against a chirp

Summed against `exp (i λ x² / N)`, `x` the distance to the middle colour, the moduli of the colour
coefficients are of order `N` times their middle value, and their second moment is at most
`N² (log N)³` times it.

## Main results

* `Canon.WhiteheadDouble.tendsto_sum_claspWeight_mul_chirp`
* `Canon.WhiteheadDouble.exists_sum_claspWeight_mul_sq_le`
-/

noncomputable section

open Finset Filter Topology Real

namespace Canon.WhiteheadDouble

/-- The indices within the radius of the middle. -/
def outerWindow (N : ℕ) : Finset ℕ :=
  (range N).filter fun n : ℕ => |(n : ℝ) - N / 2| ≤ windowRadius N

/-- The Gaussian about the middle index times the middle value. -/
def middleGauss (N n : ℕ) : ℝ :=
  exp (centreLog N - π / 2 * ((n : ℝ) - ((N : ℝ) - 1) / 2) ^ 2 / N) * √N

/-- The bound on the terms outside the window. -/
def outsideBound (N : ℕ) : ℝ := exp (log N + 10 * (log N + 4) - π / 2 * log N ^ 2)

theorem tendsto_log_natCast : Tendsto (fun N : ℕ => log N) atTop atTop :=
  tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))

theorem one_le_windowRadius {N : ℕ} (hN : 32 ≤ N) (hl : 1 ≤ log N) : 1 ≤ windowRadius N :=
  one_le_mul_of_one_le_of_one_le (one_le_sqrt.2 (Nat.one_le_cast.2 (by omega))) hl

theorem abs_div_two_sub_le (N : ℕ) : |((N / 2 : ℕ) : ℝ) - N / 2| ≤ 1 := by
  have e : (2 : ℝ) * (N / 2 : ℕ) + (N % 2 : ℕ) = N := by exact_mod_cast Nat.div_add_mod N 2
  have : ((N % 2 : ℕ) : ℝ) ≤ 1 := by exact_mod_cast Nat.le_of_lt_succ (Nat.mod_lt N two_pos)
  exact abs_le.2 ⟨by linarith [Nat.cast_nonneg (α := ℝ) (N % 2)],
    by linarith [Nat.cast_nonneg (α := ℝ) (N % 2)]⟩

/-- Uniformly in the window the weights are Gaussian. -/
theorem eventually_abs_claspWeight_sub_le {ε : ℝ} (hε : 0 < ε) : ∀ᶠ N : ℕ in atTop,
    ∀ n : ℕ, |(n : ℝ) - N / 2| ≤ windowRadius N →
      |claspWeight N n - 1 / √2 * middleGauss N n| ≤ ε * middleGauss N n := by
  classical
  by_contra h
  rw [not_eventually] at h
  set n : ℕ → ℕ := fun N => if h : ∃ n : ℕ, |(n : ℝ) - N / 2| ≤ windowRadius N ∧
      ε * middleGauss N n < |claspWeight N n - 1 / √2 * middleGauss N n| then h.choose else N / 2
    with hndef
  have hn : ∀ᶠ N : ℕ in atTop, |(n N : ℝ) - N / 2| ≤ windowRadius N := by
    filter_upwards [eventually_windowRadius_le, tendsto_log_natCast.eventually_ge_atTop 1]
      with N ⟨_, h32⟩ hl
    simp only [hndef]
    split_ifs with hx
    · exact hx.choose_spec.1
    · exact (abs_div_two_sub_le N).trans (one_le_windowRadius h32 hl)
  -- moving the centre by one half does not matter in the window
  have hshift : Tendsto (fun N : ℕ => π / 2 * ((n N : ℝ) - N / 2 + 1 / 4) / N) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun N : ℕ => π * (log N / √N)) ?_ ?_
    · filter_upwards [hn, eventually_windowRadius_le,
        tendsto_log_natCast.eventually_ge_atTop 1] with N h ⟨_, h32⟩ hl
      have hN : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
      have hR := one_le_windowRadius h32 hl
      have hlog : windowRadius N / N = log N / √N := by
        have hs : √(N : ℝ) ≠ 0 := (sqrt_pos.2 hN).ne'
        rw [windowRadius, div_eq_div_iff hN.ne' hs, mul_right_comm, mul_self_sqrt hN.le]
        ring
      rw [norm_eq_abs, abs_div, Nat.abs_cast, ← hlog, ← mul_div_assoc, abs_mul,
        abs_of_pos (by positivity : (0 : ℝ) < π / 2)]
      refine div_le_div_of_nonneg_right ?_ hN.le
      obtain ⟨a, b⟩ := abs_le.1 h
      have : |(n N : ℝ) - N / 2 + 1 / 4| ≤ 2 * windowRadius N :=
        abs_le.2 ⟨by linarith, by linarith⟩
      calc π / 2 * _ ≤ π / 2 * (2 * windowRadius N) :=
            mul_le_mul_of_nonneg_left this (by positivity)
        _ = _ := by ring
    · have h := ((isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 2 by
          norm_num)).tendsto_div_nhds_zero).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))
      simpa [Function.comp_def, sqrt_eq_rpow] using h.const_mul π
  have hlim := (tendsto_claspWeight hn).mul ((continuous_exp.tendsto 0).comp hshift)
  rw [exp_zero, mul_one] at hlim
  obtain ⟨N, hN, hN', hN0⟩ := (h.and_eventually
    ((hlim.eventually (Metric.ball_mem_nhds _ hε)).and (eventually_gt_atTop 0))).exists
  simp only [not_forall, not_le, exists_prop] at hN
  have hg : 0 < middleGauss N (n N) :=
    mul_pos (exp_pos _) (sqrt_pos.2 (Nat.cast_pos.2 hN0))
  have hNR : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hspec := hN.choose_spec.2
  rw [show hN.choose = n N by simp only [hndef, dif_pos hN]] at hspec
  have heq : claspWeight N (n N) /
      (exp (centreLog N - π / 2 * ((n N : ℝ) - N / 2) ^ 2 / N) * √N) *
        exp (π / 2 * ((n N : ℝ) - N / 2 + 1 / 4) / N) =
      claspWeight N (n N) / middleGauss N (n N) := by
    rw [middleGauss, show centreLog N - π / 2 * ((n N : ℝ) - ((N : ℝ) - 1) / 2) ^ 2 / N =
      centreLog N - π / 2 * ((n N : ℝ) - N / 2) ^ 2 / N -
        π / 2 * ((n N : ℝ) - N / 2 + 1 / 4) / N by field_simp; ring, exp_sub (_ - _)]
    field_simp
  simp only [Real.dist_eq, Function.comp_apply] at hN'
  rw [heq, div_sub' hg.ne', abs_div, abs_of_pos hg, div_lt_iff₀ hg,
    mul_comm (middleGauss N (n N))] at hN'
  linarith

theorem claspWeight_le_of_not_mem_outerWindow {N : ℕ} (hN0 : 32 ≤ N)
    {n : ℕ} (hn : n ∈ range N \ outerWindow N) :
    claspWeight N n ≤ exp (centreLog N) * outsideBound N := by
  obtain ⟨hn, hn'⟩ := mem_sdiff.1 hn
  rw [outerWindow, mem_filter, not_and, not_le] at hn'
  have hR : 0 ≤ windowRadius N := mul_nonneg (sqrt_nonneg _) (log_natCast_nonneg N)
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  refine (claspWeight_le (by omega) (mem_range.1 hn)).trans ?_
  rw [outsideBound, ← exp_add]
  nth_rewrite 1 [← exp_log hN']
  rw [← exp_add]
  refine exp_le_exp.2 ?_
  have hc := abs_le.1 (abs_centreLog_sub_le (show 6 ≤ N by omega))
  have hq : log N ^ 2 ≤ ((n : ℝ) - N / 2) ^ 2 / N := by
    rw [le_div_iff₀ hN', ← sq_abs ((n : ℝ) - N / 2)]
    refine le_trans (le_of_eq ?_) (pow_le_pow_left₀ hR (hn' hn).le 2)
    rw [windowRadius, mul_pow, sq_sqrt hN'.le]
    ring
  have := mul_le_mul_of_nonneg_left hq (show (0 : ℝ) ≤ π / 2 by positivity)
  rw [mul_div_assoc]
  linarith

theorem tendsto_pow_mul_outsideBound (k : ℕ) :
    Tendsto (fun N : ℕ => (N : ℝ) ^ k * outsideBound N) atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun N => mul_nonneg (by positivity) (exp_pos _).le) ?_
    (tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp tendsto_log_natCast))
  filter_upwards [tendsto_log_natCast.eventually_ge_atTop (k + 60), eventually_gt_atTop 0]
    with N hl hN
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  simp only [Function.comp_apply, outsideBound]
  rw [← exp_log hN', ← exp_nat_mul, ← exp_add, exp_log hN']
  refine exp_le_exp.2 ?_
  have hk : (0 : ℝ) ≤ k := k.cast_nonneg
  nlinarith [pi_gt_three]

/-- The window eventually contains every point of the lattice about the middle. -/
theorem eventually_exists_mem_outerWindow (x : ℝ) : ∀ᶠ N : ℕ in atTop,
    ∃ j ∈ outerWindow N, (j : ℤ) = ⌊x * √N + ((N : ℝ) - 1) / 2⌋ := by
  filter_upwards [eventually_windowRadius_le,
    tendsto_log_natCast.eventually_ge_atTop (|x| + 3)] with N ⟨hN, h32⟩ hl
  have hs : 1 ≤ √(N : ℝ) := one_le_sqrt.2 (Nat.one_le_cast.2 (by omega))
  have hxy : |x * √N| + 3 ≤ windowRadius N := by
    rw [abs_mul, abs_of_nonneg (sqrt_nonneg (N : ℝ)), windowRadius]
    nlinarith [abs_nonneg x]
  set y := x * √N + ((N : ℝ) - 1) / 2
  obtain ⟨hy1, hy2⟩ := abs_le.1 (show |x * √N| ≤ windowRadius N - 3 by linarith)
  have h32' : (32 : ℝ) ≤ N := Nat.ofNat_le_cast.2 h32
  have hfl := Int.floor_le y
  have hfl' := Int.lt_floor_add_one y
  have h0 : 0 ≤ ⌊y⌋ := Int.floor_nonneg.2 (by simp only [y]; linarith)
  refine ⟨⌊y⌋.toNat, ?_, Int.toNat_of_nonneg h0⟩
  have hc : ((⌊y⌋.toNat : ℕ) : ℝ) = (⌊y⌋ : ℝ) := by
    exact_mod_cast congrArg (Int.cast : ℤ → ℝ) (Int.toNat_of_nonneg h0)
  rw [outerWindow, mem_filter, mem_range, hc]
  refine ⟨(Nat.cast_lt (α := ℝ)).1 ?_, ?_⟩
  · rw [hc]; simp only [y] at hfl; linarith
  · simp only [y] at hfl hfl'
    exact abs_le.2 ⟨by linarith, by linarith⟩

/-- The limit of the sums against a chirp. -/
theorem tendsto_sum_claspWeight_mul_chirp (l : ℝ) : ∃ L : ℂ, L ≠ 0 ∧
    Tendsto (fun N : ℕ => (∑ n ∈ range N, (claspWeight N n : ℂ) *
        Complex.exp (Complex.I * l * ((n : ℝ) - ((N : ℝ) - 1) / 2 : ℝ) ^ 2 / N)) /
      ((exp (centreLog N) * N : ℝ) : ℂ)) atTop (𝓝 L) := by
  set b : ℂ := (π / 2 : ℂ) - Complex.I * l
  have hb : 0 < b.re := by simp [b]; positivity
  set f : ℝ → ℂ := fun x => Complex.exp (-b * x ^ 2) with hf
  refine ⟨((1 / √2 : ℝ) : ℂ) * ∫ x, f x, mul_ne_zero (by simp) ?_, ?_⟩
  · have hb0 : b ≠ 0 := fun h => by simp [h] at hb
    rw [hf, integral_gaussian_complex hb, Complex.cpow_ne_zero_iff_of_exponent_ne_zero (by
        norm_num)]
    exact div_ne_zero (Complex.ofReal_ne_zero.2 pi_ne_zero) hb0
  have hbound : ∀ x : ℝ, ‖f x‖ ≤ 1 * exp (-(π / 2 * x ^ 2)) := fun x => by
    rw [one_mul, hf, Complex.norm_exp]
    refine le_of_eq (congrArg _ ?_)
    simp [b, pow_two]
  have hlat := tendsto_sum_div_sqrt (f := f) (by fun_prop) (show 0 < π / 2 by positivity) hbound
    (δ := fun N => ((N : ℝ) - 1) / 2) (I := outerWindow) eventually_exists_mem_outerWindow
  set P : ℕ → ℕ → ℂ := fun N n =>
    Complex.exp (Complex.I * l * ((n : ℝ) - ((N : ℝ) - 1) / 2 : ℝ) ^ 2 / N)
  have hP : ∀ N n, ‖P N n‖ = 1 := fun N n => by
    rw [show P N n = Complex.exp (((l * ((n : ℝ) - ((N : ℝ) - 1) / 2) ^ 2 / N : ℝ) : ℂ) *
      Complex.I) by simp only [P]; push_cast; ring_nf, Complex.norm_exp_ofReal_mul_I]
  have hgauss : ∀ N : ℕ, 0 < N → ∀ n, (middleGauss N n : ℂ) * P N n =
      ((exp (centreLog N) * √N : ℝ) : ℂ) * f (((n : ℝ) - ((N : ℝ) - 1) / 2) / √N) := fun N hN n =>
          by
    have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
    have hs : ((√N : ℝ) : ℂ) ^ 2 = N := by
      rw [← Complex.ofReal_pow, sq_sqrt N.cast_nonneg, Complex.ofReal_natCast]
    rw [middleGauss, mul_comm (exp _) √N, mul_comm (exp (centreLog N)), Complex.ofReal_mul,
      Complex.ofReal_mul, mul_assoc, mul_assoc, Complex.ofReal_exp, Complex.ofReal_exp, hf]
    simp only [P, ← Complex.exp_add]
    congr 2
    push_cast
    rw [div_pow, hs]
    simp only [b]
    field_simp
    ring
  set G : ℕ → ℝ := fun N => ∑ n ∈ outerWindow N,
    exp (-(π / 2 * (((n : ℝ) - ((N : ℝ) - 1) / 2) / √N) ^ 2))
  have hG : ∃ B, ∀ᶠ N : ℕ in atTop, G N / √N ≤ B := by
    have h := tendsto_sum_div_sqrt (f := fun x : ℝ => exp (-(π / 2 * x ^ 2))) (by fun_prop)
      (C := 1) (show 0 < π / 2 by positivity)
      (fun x => by rw [norm_eq_abs, abs_of_pos (exp_pos _), one_mul])
      (δ := fun N => ((N : ℝ) - 1) / 2) (I := outerWindow) eventually_exists_mem_outerWindow
    refine ⟨(∫ x : ℝ, exp (-(π / 2 * x ^ 2))) + 1,
      (h.eventually_le_const (lt_add_one _)).mono fun N hN => ?_⟩
    rwa [smul_eq_mul, inv_mul_eq_div] at hN
  obtain ⟨B, hB⟩ := hG
  have hdiff : Tendsto (fun N : ℕ =>
      (∑ n ∈ range N, (claspWeight N n : ℂ) * P N n) / ((exp (centreLog N) * N : ℝ) : ℂ) -
        ((1 / √2 : ℝ) : ℂ) * ((√N)⁻¹ • ∑ n ∈ outerWindow N,
          f (((n : ℝ) - ((N : ℝ) - 1) / 2) / √N))) atTop (𝓝 0) := by
    rw [NormedAddGroup.tendsto_nhds_zero]
    intro ε hε
    have hB0 : 0 ≤ max B 0 := le_max_right _ _
    filter_upwards [eventually_abs_claspWeight_sub_le (div_pos hε (by
        linarith : 0 < 2 * (max B 0 + 1))),
      hB, eventually_windowRadius_le,
      (tendsto_pow_mul_outsideBound 0).eventually_le_const (show (0 : ℝ) < ε / 4 by positivity)]
      with N hw hBN ⟨hR, h32⟩ htail
    set ε' := ε / (2 * (max B 0 + 1))
    have hN : 0 < N := by omega
    have hNR : (0 : ℝ) < N := Nat.cast_pos.2 hN
    have hsN : (0 : ℝ) < √N := sqrt_pos.2 hNR
    set D := exp (centreLog N) * N with hD
    have hD0 : 0 < D := mul_pos (exp_pos _) hNR
    have hmain : ((1 / √2 : ℝ) : ℂ) * ((√N)⁻¹ • ∑ n ∈ outerWindow N,
        f (((n : ℝ) - ((N : ℝ) - 1) / 2) / √N)) =
        (∑ n ∈ outerWindow N, ((1 / √2 * middleGauss N n : ℝ) : ℂ) * P N n) / (D : ℂ) := by
      simp only [Complex.ofReal_mul (1 / √2), mul_assoc, hgauss N hN, ← mul_sum]
      rw [Complex.real_smul, hD]
      have hs : ((√N : ℝ) : ℂ) * ((√N : ℝ) : ℂ) = N := by
        rw [← Complex.ofReal_mul, mul_self_sqrt hNR.le, Complex.ofReal_natCast]
      have : ((√N : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hsN.ne'
      push_cast
      rw [← hs]
      field_simp
      exact sum_congr rfl fun x _ => by ring_nf
    rw [hmain, ← sum_sdiff (show outerWindow N ⊆ range N from filter_subset _ _), ← sub_div,
      add_sub_assoc, ← sum_sub_distrib, norm_div, Complex.norm_real, norm_eq_abs, abs_of_pos hD0,
      div_lt_iff₀ hD0]
    refine (norm_add_le _ _).trans_lt ?_
    have h1 : ‖∑ n ∈ range N \ outerWindow N, (claspWeight N n : ℂ) * P N n‖ ≤ ε / 4 * D := by
      refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ (exp (centreLog N) * outsideBound N)
        fun n hn => ?_).trans ?_)
      · rw [norm_mul, hP, mul_one, Complex.norm_real, norm_eq_abs,
          abs_of_pos (claspWeight_pos (mem_range.1 (mem_sdiff.1 hn).1))]
        exact claspWeight_le_of_not_mem_outerWindow h32 hn
      · rw [nsmul_eq_mul, hD]
        rw [pow_zero, one_mul] at htail
        calc _ ≤ (N : ℝ) * (exp (centreLog N) * (ε / 4)) := by
              refine mul_le_mul ?_ (mul_le_mul_of_nonneg_left htail (exp_pos _).le)
                (mul_nonneg (exp_pos _).le (exp_pos _).le) hNR.le
              exact Nat.cast_le.2 ((card_le_card sdiff_subset).trans (card_range N).le)
          _ = _ := by ring
    have h2 : ‖∑ n ∈ outerWindow N, ((claspWeight N n : ℂ) * P N n -
        ((1 / √2 * middleGauss N n : ℝ) : ℂ) * P N n)‖ ≤ ε / 2 * D := by
      have hsum : ∑ n ∈ outerWindow N, middleGauss N n = exp (centreLog N) * √N * G N := by
        simp only [G, mul_sum, middleGauss]
        refine sum_congr rfl fun n _ => ?_
        rw [sub_eq_add_neg (centreLog N), exp_add, div_pow, sq_sqrt hNR.le]
        ring_nf
      calc ‖∑ n ∈ outerWindow N, ((claspWeight N n : ℂ) * P N n -
            ((1 / √2 * middleGauss N n : ℝ) : ℂ) * P N n)‖
          ≤ ∑ n ∈ outerWindow N, ε' * middleGauss N n := by
            refine (norm_sum_le _ _).trans (sum_le_sum fun n hn => ?_)
            rw [← sub_mul, ← Complex.ofReal_sub, norm_mul, hP, mul_one, Complex.norm_real,
              norm_eq_abs]
            exact hw n (mem_filter.1 hn).2
        _ ≤ ε' * (exp (centreLog N) * √N * (√N * max B 0)) := by
            rw [← mul_sum, hsum]
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity))
              (by positivity)
            rw [← div_le_iff₀' hsN]
            exact hBN.trans (le_max_left _ _)
        _ = ε' * max B 0 * D := by
            rw [hD]
            nth_rewrite 3 [← mul_self_sqrt hNR.le]
            ring
        _ ≤ ε / 2 * D := by
            refine mul_le_mul_of_nonneg_right ?_ hD0.le
            simp only [ε']
            rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]
            nlinarith
    nlinarith
  simpa [P] using hdiff.add (hlat.const_mul ((1 / √2 : ℝ) : ℂ))

/-- The second moment of the weights. -/
theorem exists_sum_claspWeight_mul_sq_le : ∃ C : ℝ, ∀ᶠ N : ℕ in atTop,
    ∑ n ∈ range N, claspWeight N n * (|2 * (n : ℝ) + 1 - N| + 1) ^ 2 ≤
      C * exp (centreLog N) * (N : ℝ) ^ 2 * log N ^ 3 := by
  refine ⟨2 * 200 + 1, ?_⟩
  filter_upwards [eventually_abs_claspWeight_sub_le zero_lt_one, eventually_windowRadius_le,
    tendsto_log_natCast.eventually_ge_atTop 1,
    (tendsto_pow_mul_outsideBound 1).eventually_le_const (show (0 : ℝ) < 1 / 4 by norm_num)]
    with N hw ⟨hR, h32⟩ hl htail
  have hNR : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  have hR1 := one_le_windowRadius h32 hl
  set E := exp (centreLog N) with hE
  have hE0 : 0 < E := exp_pos _
  rw [← sum_sdiff (show outerWindow N ⊆ range N from filter_subset _ _)]
  have h1 : ∑ n ∈ range N \ outerWindow N,
      claspWeight N n * (|2 * (n : ℝ) + 1 - N| + 1) ^ 2 ≤ E * (N : ℝ) ^ 2 := by
    refine (sum_le_card_nsmul _ _ (E * outsideBound N * (4 * (N : ℝ) ^ 2)) fun n hn => ?_).trans ?_
    · have hnN : n < N := mem_range.1 (mem_sdiff.1 hn).1
      have hn1 : (n : ℝ) + 1 ≤ N := by exact_mod_cast hnN
      refine mul_le_mul (claspWeight_le_of_not_mem_outerWindow h32 hn) ?_ (sq_nonneg _)
        (mul_nonneg hE0.le (exp_pos _).le)
      have : |2 * (n : ℝ) + 1 - N| + 1 ≤ 2 * N := by
        have : |2 * (n : ℝ) + 1 - N| ≤ N :=
          abs_le.2 ⟨by linarith [Nat.cast_nonneg (α := ℝ) n], by linarith⟩
        have : (1 : ℝ) ≤ N := Nat.one_le_cast.2 (by omega)
        linarith
      calc _ ≤ (2 * (N : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) this 2
        _ = _ := by ring
    · rw [nsmul_eq_mul]
      rw [pow_one] at htail
      calc _ ≤ (N : ℝ) * (E * outsideBound N * (4 * (N : ℝ) ^ 2)) := by
            refine mul_le_mul_of_nonneg_right ?_ (by rw [outsideBound]; positivity)
            exact Nat.cast_le.2 ((card_le_card sdiff_subset).trans (card_range N).le)
        _ = E * (N : ℝ) ^ 2 * (4 * ((N : ℝ) * outsideBound N)) := by ring
        _ ≤ E * (N : ℝ) ^ 2 * 1 := by gcongr; linarith
        _ = _ := mul_one _
  set R := windowRadius N with hRdef
  have h2 : ∑ n ∈ outerWindow N, claspWeight N n * (|2 * (n : ℝ) + 1 - N| + 1) ^ 2 ≤
      (3 * R + 1) * (2 * (E * √N) * (16 * R ^ 2)) := by
    refine (sum_le_card_nsmul _ _ (2 * (E * √N) * (16 * R ^ 2)) fun n hn => ?_).trans ?_
    · obtain ⟨hnN, hn'⟩ := mem_filter.1 hn
      refine mul_le_mul ?_ ?_ (sq_nonneg _) (by positivity)
      · have hg : middleGauss N n ≤ E * √N := by
          refine mul_le_mul_of_nonneg_right (exp_le_exp.2 ?_) (sqrt_nonneg _)
          have : 0 ≤ π / 2 * ((n : ℝ) - ((N : ℝ) - 1) / 2) ^ 2 / N := by positivity
          linarith
        have hg0 : 0 ≤ middleGauss N n := mul_nonneg (exp_pos _).le (sqrt_nonneg _)
        have h2 : 1 / √2 ≤ 1 := (div_le_one (sqrt_pos.2 two_pos)).2 (one_le_sqrt.2 one_le_two)
        nlinarith [(abs_le.1 (hw n hn')).2, mul_le_mul_of_nonneg_right h2 hg0]
      · obtain ⟨a, b⟩ := abs_le.1 hn'
        calc _ ≤ (4 * R) ^ 2 := pow_le_pow_left₀ (by positivity) (by
              have : |2 * (n : ℝ) + 1 - N| ≤ 2 * R + 1 := abs_le.2 ⟨by linarith, by linarith⟩
              linarith) 2
          _ = _ := by ring
    · rw [nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have hcard : (outerWindow N).card ≤ (Finset.Icc ⌈(N : ℝ) / 2 - R⌉₊ ⌊(N : ℝ) / 2 + R⌋₊).card :=
          by
        refine card_le_card fun n hn => Finset.mem_Icc.2 ?_
        obtain ⟨a, b⟩ := abs_le.1 (mem_filter.1 hn).2
        exact ⟨Nat.ceil_le.2 (by linarith), Nat.le_floor (by linarith)⟩
      rw [Nat.card_Icc] at hcard
      refine (Nat.cast_le.2 hcard).trans ?_
      have hf := Nat.floor_le (show (0 : ℝ) ≤ (N : ℝ) / 2 + R by positivity)
      have hc := Nat.le_ceil ((N : ℝ) / 2 - R)
      rcases le_or_gt ⌈(N : ℝ) / 2 - R⌉₊ (⌊(N : ℝ) / 2 + R⌋₊ + 1) with h | h
      · rw [Nat.cast_sub h]
        push_cast
        linarith
      · rw [Nat.sub_eq_zero_of_le h.le, Nat.cast_zero]
        positivity
  have hs : √(N : ℝ) * √N = N := mul_self_sqrt hNR.le
  calc _ ≤ E * (N : ℝ) ^ 2 + (3 * R + 1) * (2 * (E * √N) * (16 * R ^ 2)) := add_le_add h1 h2
    _ ≤ E * (N : ℝ) ^ 2 * log N ^ 3 + 4 * R * (2 * (E * √N) * (16 * R ^ 2)) := by
        refine add_le_add (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hl))
          (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    _ = E * (N : ℝ) ^ 2 * log N ^ 3 + 64 * 2 * E * ((√N * √N) * (√N * √N)) * log N ^ 3 := by
        simp only [hRdef, windowRadius]; ring
    _ ≤ _ := by
        rw [hs]
        have : 0 ≤ 2 * E * (N : ℝ) ^ 2 * log N ^ 3 := by positivity
        linarith

end Canon.WhiteheadDouble

end
