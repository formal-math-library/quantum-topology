import Canon.Other.Proofs.Lemmas.KnotPolynomial.TorusKnotAsymptotics.Integral

/-!
# Growth of the weighted Gauss sum of a torus knot

The weighted Gauss sum in colour `N` grows at least linearly and at most cubically in `N`: where
the periodic term vanishes, the integral along the axis takes over.

## Main results

* `Canon.TorusKnotAsymptotics.exists_gaussSum_bounds`
-/

noncomputable section

open Complex MeasureTheory Filter Topology Finset

namespace Canon.TorusKnotAsymptotics

variable {p q : ℕ}

/-- The integral along the axis is of order `ε ^ (3 / 2)` as the width tends to zero. -/
theorem tendsto_axisIntegral (hp : 0 < p) (hq : 2 ≤ q) :
    ∃ L : ℂ, L ≠ 0 ∧ Tendsto (fun ε : ℝ => axisIntegral p q ε / ((ε * √ε : ℝ) : ℂ))
      (𝓝[>] 0) (𝓝 L) := by
  have hq0 : 0 < q := by omega
  set Q := ∫ s : ℝ, s ^ 2 * Real.exp (-(s ^ 2 / 4))
  have hQi : Integrable fun s : ℝ => s ^ 2 * Real.exp (-(s ^ 2 / 4)) := by
    refine (integrable_rpow_mul_exp_neg_mul_sq (show (0 : ℝ) < 1 / 4 by norm_num)
      (show (-1 : ℝ) < 2 by norm_num)).congr (Eventually.of_forall fun s => ?_)
    dsimp only
    rw [Real.rpow_two]
    ring_nf
  have hQ : 0 < Q := integral_pos_of_integrable_nonneg_nonzero (x := 1) (by fun_prop) hQi
    (fun s => by positivity) (by norm_num)
  refine ⟨omega * Q, mul_ne_zero omega_ne_zero (ofReal_ne_zero.2 hQ.ne'), ?_⟩
  set F : ℝ → ℝ → ℂ := fun ε s =>
    (s : ℂ) * (kernel p q (omega * ((√ε * s : ℝ) : ℂ)) / ((√ε : ℝ) : ℂ)) *
      Real.exp (-(s ^ 2 / 4))
  have hscale : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      axisIntegral p q ε / ((ε * √ε : ℝ) : ℂ) = ∫ s, F ε s := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    rw [Set.mem_Ioi] at hε
    have hr : (0 : ℝ) < √ε := Real.sqrt_pos.2 hε
    have hr' : ((√ε : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 hr.ne'
    have hε' : (ε : ℂ) ≠ 0 := ofReal_ne_zero.2 hε.ne'
    have hsub := Measure.integral_comp_mul_left
      (fun x : ℝ => (x : ℂ) * kernel p q (omega * x) * Real.exp (-(x ^ 2 / (4 * ε)))) √ε
    rw [abs_inv, abs_of_pos hr, Complex.real_smul] at hsub
    have he : ∀ s : ℝ, (√ε * s) ^ 2 / (4 * ε) = s ^ 2 / 4 := fun s => by
      rw [mul_pow, Real.sq_sqrt hε.le]; field_simp
    simp only [he] at hsub
    have hsq : ((√ε : ℝ) : ℂ) ^ 2 = ε := by rw [← ofReal_pow, Real.sq_sqrt hε.le]
    rw [show axisIntegral p q ε = ∫ x : ℝ, (x : ℂ) * kernel p q (omega * x) *
      Real.exp (-(x ^ 2 / (4 * ε))) from rfl, div_eq_iff (by simp [hε.ne', hr.ne'])]
    push_cast at hsub ⊢
    rw [inv_mul_eq_div, eq_div_iff hr'] at hsub
    rw [← hsub, ← integral_mul_const, ← integral_mul_const]
    refine integral_congr_ae (Eventually.of_forall fun s => ?_)
    simp only [F]
    push_cast
    field_simp
    linear_combination ((s : ℂ) * kernel p q (((√ε : ℝ) : ℂ) * s * omega)) * hsq
  obtain ⟨C, hC0, hC⟩ := exists_norm_denom_inv_le hp hq
  have hcont : ∀ ε : ℝ, Continuous (F ε) := fun ε => by
    have hd : Continuous fun s : ℝ => denom p q (omega * ((√ε * s : ℝ) : ℂ)) :=
      differentiable_denom.continuous.comp (by fun_prop)
    refine (continuous_ofReal.mul (((Continuous.div (by fun_prop) hd fun s => ?_)).div_const _)).mul
      (by fun_prop)
    simpa using denom_ne_zero_line hp hq0 (√ε * s) 0 (Or.inl rfl)
  refine Tendsto.congr' (hscale.mono fun ε h => h.symm) ?_
  have hlim := tendsto_integral_filter_of_dominated_convergence (μ := volume)
    (l := 𝓝[>] (0 : ℝ)) (F := F) (f := fun s => omega * ((s ^ 2 * Real.exp (-(s ^ 2 / 4)) : ℝ) : ℂ))
    (fun s : ℝ => C * q * (s ^ 2 * Real.exp (-(s ^ 2 / 4) + q * |s|)))
    (Eventually.of_forall fun ε => (hcont ε).aestronglyMeasurable) ?_ ?_ ?_
  · rwa [integral_const_mul, integral_complex_ofReal] at hlim
  · filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iic_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with ε hε hε1
    refine Eventually.of_forall fun s => ?_
    rw [Set.mem_Ioi] at hε
    rw [Set.mem_Iic] at hε1
    have hr : (0 : ℝ) < √ε := Real.sqrt_pos.2 hε
    have hr1 : √ε ≤ 1 := Real.sqrt_le_one.2 hε1
    have hd : ‖(denom p q (omega * ((√ε * s : ℝ) : ℂ)))⁻¹‖ ≤ C := by
      simpa using hC (√ε * s) 0 (by simpa using height_pos.le) (Or.inr (Or.inl rfl))
    have hw : ‖(q : ℂ) * (omega * ((√ε * s : ℝ) : ℂ))‖ = q * (√ε * |s|) := by
      rw [norm_mul, norm_mul, norm_omega, norm_real, Complex.norm_natCast, Real.norm_eq_abs,
        abs_mul, abs_of_pos hr, one_mul]
    simp only [F, kernel, norm_mul, norm_div, norm_real, Real.norm_eq_abs, abs_of_pos hr,
      abs_of_pos (Real.exp_pos _)]
    have hs := (norm_sinh_le_mul ((q : ℂ) * (omega * ((√ε * s : ℝ) : ℂ))))
    rw [hw] at hs
    have he : Real.exp (q * (√ε * |s|)) ≤ Real.exp (q * |s|) := Real.exp_le_exp.2
      (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (abs_nonneg s) hr1) q.cast_nonneg)
    rw [norm_inv] at hd
    calc |s| * (‖sinh ((q : ℂ) * (omega * ((√ε * s : ℝ) : ℂ)))‖ /
          ‖denom p q (omega * ((√ε * s : ℝ) : ℂ))‖ / √ε) * Real.exp (-(s ^ 2 / 4))
        ≤ |s| * (q * (√ε * |s|) * Real.exp (q * |s|) * C / √ε) * Real.exp (-(s ^ 2 / 4)) := by
          rw [div_eq_mul_inv (b := ‖denom p q (omega * ((√ε * s : ℝ) : ℂ))‖)]
          gcongr
          exact hs.trans (mul_le_mul_of_nonneg_left he (by positivity))
      _ = C * q * (|s| ^ 2 * (Real.exp (-(s ^ 2 / 4)) * Real.exp (q * |s|))) := by
          field_simp
      _ = _ := by rw [← Real.exp_add, sq_abs]
  · refine Integrable.mono' ((hQi.const_mul 0).add
      ((integrable_rpow_mul_exp_neg_mul_sq (show (0 : ℝ) < 1 / 8 by norm_num)
        (show (-1 : ℝ) < 2 by norm_num)).const_mul (C * q * Real.exp (2 * (q : ℝ) ^ 2))))
      (by fun_prop) (Eventually.of_forall fun s => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    simp only [Pi.add_apply, zero_mul, zero_add, Real.rpow_two]
    rw [mul_assoc (C * (q : ℝ))]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [mul_left_comm, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (sq_nonneg s)
    nlinarith [sq_nonneg (|s| - 4 * q), sq_abs s]
  · refine Eventually.of_forall fun s => ?_
    have hk : HasDerivAt (fun x : ℝ => kernel p q (omega * ((x * s : ℝ) : ℂ))) (omega * s) 0 := by
      have h1 : HasDerivAt (kernel p q) 1 0 := by
        have hd := (differentiable_denom (p := p) (q := q) 0).hasDerivAt
        have hne : denom p q 0 ≠ 0 := by rw [denom_zero]; exact Nat.cast_ne_zero.2 hq0.ne'
        refine ((((hasDerivAt_id (0 : ℂ)).const_mul (q : ℂ)).csinh).div hd hne).congr_deriv ?_
        have hq' : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hq0.ne'
        simp [denom_zero]
        field_simp
      have h2 : HasDerivAt (fun x : ℝ => omega * ((x * s : ℝ) : ℂ)) (omega * s) 0 := by
        simpa using (((hasDerivAt_id (0 : ℝ)).mul_const s).ofReal_comp).const_mul omega
      have h3 := h1.comp_of_eq (0 : ℝ) h2 (by simp)
      simpa [Function.comp_def] using h3
    have hslope := hk.tendsto_slope
    have hsqrt : Tendsto Real.sqrt (𝓝[>] (0 : ℝ)) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · simpa using (Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with ε hε using (Real.sqrt_pos.2 hε).ne'
    have h := ((hslope.comp hsqrt).const_mul (s : ℂ)).mul_const
      ((Real.exp (-(s ^ 2 / 4)) : ℝ) : ℂ)
    convert h using 1
    · funext ε
      simp [F, slope, kernel, div_eq_inv_mul]
    · push_cast
      ring_nf

/-- The weighted Gauss sum grows at least linearly and at most cubically in the colour, as far as
the unweighted sum vanishes. -/
theorem exists_gaussSum_bounds (hp : 0 < p) (hq : 2 ≤ q) (hpq : p.Coprime q)
    (h0 : ∀ N, 0 < N → balanceSum p q N = 0) :
    ∃ κ C : ℝ, 0 < κ ∧ ∀ᶠ N : ℕ in atTop,
      κ * N ≤ ‖gaussSum p q N‖ ∧ ‖gaussSum p q N‖ ≤ C * (N : ℝ) ^ 3 := by
  classical
  have hq0 : 0 < q := by omega
  obtain ⟨L, hL, hlim⟩ := tendsto_axisIntegral hp hq
  set M : ℝ := ((p * q : ℕ) : ℝ)
  have hM : 0 < M := Nat.cast_pos.2 (by positivity)
  set c := Real.pi / (2 * M)
  have hc : 0 < c := by positivity
  have hw : ∀ N : ℕ, width p q N = c / N := fun N => by simp only [width, c, M]; ring
  have hεlim : Tendsto (fun N : ℕ => width p q N) atTop (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · simp only [hw]
      exact tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    · filter_upwards [eventually_gt_atTop 0] with N hN using width_pos hp hq0 hN
  set R := (range (4 * (p * q))).image fun r => ‖jump p q (r + 1)‖
  set δ := (insert 1 (R.filter (0 < ·))).min' (Finset.insert_nonempty _ _) with hδdef
  have hδ : 0 < δ := by
    have h := Finset.min'_mem (insert 1 (R.filter (0 < ·))) (Finset.insert_nonempty _ _)
    rcases Finset.mem_insert.1 h with h | h
    · rw [hδdef, h]; norm_num
    · exact (Finset.mem_filter.1 h).2
  set B := ∑ x ∈ R, x
  have hjump : ∀ N, 0 < N → ‖jump p q N‖ ≤ B ∧ (jump p q N = 0 ∨ δ ≤ ‖jump p q N‖) := fun N hN => by
    obtain ⟨r, hr, he⟩ := exists_jump_eq hp hq hN
    have hmem : ‖jump p q N‖ ∈ R := Finset.mem_image.2 ⟨r, hr, by rw [he]⟩
    refine ⟨Finset.single_le_sum (f := fun x : ℝ => x) (fun x hx => ?_) hmem, ?_⟩
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
      exact norm_nonneg _
    rcases eq_or_ne (jump p q N) 0 with h | h
    · exact Or.inl h
    · exact Or.inr (Finset.min'_le _ _
        (Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨hmem, norm_pos_iff.2 h⟩)))
  have hj := (hlim.comp hεlim).norm
  simp only [Function.comp_def, norm_div, norm_real, Real.norm_eq_abs] at hj
  have hL' : 0 < ‖L‖ := norm_pos_iff.2 hL
  have hsmall : ∀ᶠ N : ℕ in atTop, width p q N ≤ 1 ∧
      4 * Real.pi * (width p q N * √(width p q N)) * (2 * ‖L‖) ≤ δ / 2 := by
    have h1 : Tendsto (fun ε : ℝ => 4 * Real.pi * (ε * √ε) * (2 * ‖L‖)) (𝓝[>] 0) (𝓝 0) := by
      have : Continuous fun ε : ℝ => 4 * Real.pi * (ε * √ε) * (2 * ‖L‖) := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    exact hεlim.eventually (((eventually_le_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds).and
      (h1.eventually_le_const (half_pos hδ)))
  refine ⟨min (Real.pi * ‖L‖) (δ / 4) / (4 * √Real.pi) / c,
    (B + δ) / (8 * √Real.pi) / c ^ 3, by positivity, ?_⟩
  filter_upwards [eventually_gt_atTop 0, hsmall,
    hj.eventually_const_le (half_lt_self hL'),
    hj.eventually_le_const (show ‖L‖ < 2 * ‖L‖ by linarith)] with N hN hs hlo hhi
  obtain ⟨hs1, hs2⟩ := hs
  set ε := width p q N with hε
  have hε0 : 0 < ε := width_pos hp hq0 hN
  set r := √ε with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 hε0
  rw [abs_of_pos (mul_pos hε0 hr0), le_div_iff₀ (mul_pos hε0 hr0)] at hlo
  rw [abs_of_pos (mul_pos hε0 hr0), div_le_iff₀ (mul_pos hε0 hr0)] at hhi
  set X := ‖jump p q N + 4 * Real.pi * I * omega * axisIntegral p q ε‖
  have key : 8 * √Real.pi * (ε ^ 2 * r) * ‖gaussSum p q N‖ = X := by
    have h := congrArg norm (four_mul_gaussSum hp hq hpq hN (h0 N hN))
    rw [← hε, norm_mul _ (jump p q N + _), show ‖exp (Real.pi * (p * q : ℕ) * N / 2 * I)‖ = 1 by
      rw [norm_exp]; simp, one_mul] at h
    simp only [norm_mul, norm_pow, norm_real, Real.norm_eq_abs, abs_of_pos hε0,
      abs_of_nonneg (Real.sqrt_nonneg _)] at h
    rw [show 4 * Real.pi * ε = 2 ^ 2 * (Real.pi * ε) by ring, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq two_pos.le, Real.sqrt_mul Real.pi_pos.le, ← hr] at h
    norm_num at h
    linarith
  have hax : ‖4 * (Real.pi : ℂ) * I * omega * axisIntegral p q ε‖ =
      4 * Real.pi * ‖axisIntegral p q ε‖ := by
    simp [norm_omega, abs_of_pos Real.pi_pos]
  have hax2 : 4 * Real.pi * ‖axisIntegral p q ε‖ ≤ δ / 2 := by
    refine le_trans ?_ hs2
    have := mul_le_mul_of_nonneg_left hhi (show (0 : ℝ) ≤ 4 * Real.pi by positivity)
    linarith
  have hcε : ε * N = c := by rw [hε, hw, div_mul_cancel₀ _ (Nat.cast_ne_zero.2 hN.ne')]
  have hr1 : r ≤ 1 := Real.sqrt_le_one.2 hs1
  obtain ⟨hB, hdich⟩ := hjump N hN
  have hXlo : 2 * min (Real.pi * ‖L‖) (δ / 4) * (ε * r) ≤ X := by
    have hm0 : (0 : ℝ) ≤ min (Real.pi * ‖L‖) (δ / 4) := by positivity
    rcases hdich with h | h
    · simp only [X, h, zero_add, hax]
      have := mul_le_mul_of_nonneg_left hlo (show (0 : ℝ) ≤ 4 * Real.pi by positivity)
      have := mul_le_mul_of_nonneg_right (min_le_left (Real.pi * ‖L‖) (δ / 4))
        (mul_pos hε0 hr0).le
      linarith
    · have h1 : δ - δ / 2 ≤ X := by
        refine le_trans ?_ (norm_sub_le_norm_add _ _)
        rw [hax]
        linarith
      have h2 : ε * r ≤ 1 := mul_le_one₀ hs1 hr0.le hr1
      have := min_le_right (Real.pi * ‖L‖) (δ / 4)
      nlinarith [mul_le_mul_of_nonneg_left h2 hm0]
  have hXhi : X ≤ B + δ := (norm_add_le _ _).trans (by rw [hax]; linarith)
  have hπ : (0 : ℝ) < √Real.pi := Real.sqrt_pos.2 Real.pi_pos
  rw [← key] at hXlo hXhi
  constructor
  · rw [div_mul_eq_mul_div, div_le_iff₀ hc, ← hcε, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    refine le_of_mul_le_mul_left ?_ (show 0 < 2 * (ε * r) by positivity)
    calc 2 * (ε * r) * (min (Real.pi * ‖L‖) (δ / 4) * (N : ℝ))
        = (2 * min (Real.pi * ‖L‖) (δ / 4) * (ε * r)) * N := by ring
      _ ≤ (8 * √Real.pi * (ε ^ 2 * r) * ‖gaussSum p q N‖) * N :=
          mul_le_mul_of_nonneg_right hXlo N.cast_nonneg
      _ = _ := by ring
  · rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), ← hcε,
      div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    have hrε : ε ≤ r := by nlinarith [Real.sq_sqrt hε0.le]
    calc ‖gaussSum p q N‖ * (ε * N) ^ 3 * (8 * √Real.pi)
        ≤ 8 * √Real.pi * (ε ^ 2 * r) * ‖gaussSum p q N‖ * (N : ℝ) ^ 3 := by
          have h3 : ε ^ 3 ≤ ε ^ 2 * r := by
            rw [pow_succ]; exact mul_le_mul_of_nonneg_left hrε (sq_nonneg ε)
          have := mul_le_mul_of_nonneg_right h3
            (show (0 : ℝ) ≤ 8 * √Real.pi * ‖gaussSum p q N‖ * (N : ℝ) ^ 3 by positivity)
          linarith
      _ ≤ (B + δ) * (N : ℝ) ^ 3 := mul_le_mul_of_nonneg_right hXhi (by positivity)

end Canon.TorusKnotAsymptotics

end
