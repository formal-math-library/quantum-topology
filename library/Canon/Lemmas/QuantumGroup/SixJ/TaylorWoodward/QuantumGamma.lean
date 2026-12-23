import Canon.Lemmas.QuantumGroup.SixJ.TaylorWoodward.SinLog
import Canon.Lemmas.QuantumGroup.SixJ.TaylorWoodward.Stirling

/-!
# The quantum factorial as an analytic function

For a level `r` the function `invGamma r` is analytic on `|re z| < r`, satisfies
`invGamma r z = sin (π z / r) invGamma r (z + 1)` and is `r / π` at `1`: it interpolates the
inverses of the products of sines.  It is the inverse of `Γ` times the product over `m ≥ 1` of
ratios of `Γ` at `m r ± z`, so Stirling's formula gives its asymptotics.
-/

noncomputable section

open Filter Topology Complex SixJ

namespace QuantumGroup.SixJAsymptotic

/-- The strip `|re z| < r`. -/
def levelStrip (r : ℕ) : Set ℂ := {z | |z.re| < r}

/-- The variation of Stirling's remainder between `(m + 1) r ± z`. -/
def remainderTerm (r : ℕ) (z : ℂ) (m : ℕ) : ℂ :=
  stirlingRem (((m : ℂ) + 1) * r + z) - stirlingRem (((m : ℂ) + 1) * r - z)

/-- The sum of the variations of Stirling's remainders. -/
def remainderSum (r : ℕ) (z : ℂ) : ℂ := ∑' m, remainderTerm r z m

/-- The logarithm of the product over `m ≥ 1` of the ratios of `Γ` at `m r ± z`. -/
def gammaCorr (r : ℕ) (z : ℂ) : ℂ :=
  r * sincPrim (z / r) - sincLog (z / r) / 2 + remainderSum r z

/-- The inverse of the quantum `Γ`-function at the level `r`. -/
def invGamma (r : ℕ) (z : ℂ) : ℂ :=
  (Gamma z)⁻¹ * exp (-(z * Real.log (Real.pi / r)) - gammaCorr r z)

variable {r : ℕ} {z : ℂ}

theorem isOpen_levelStrip (r : ℕ) : IsOpen (levelStrip r) :=
  isOpen_lt continuous_re.abs continuous_const

theorem pos_of_mem_levelStrip (hz : z ∈ levelStrip r) : 0 < r := by
  have : (0 : ℝ) < r := lt_of_le_of_lt (abs_nonneg _) hz
  exact_mod_cast this

theorem div_mem_unitStrip (hz : z ∈ levelStrip r) : z / r ∈ unitStrip := by
  show |(z / (r : ℂ)).re| < 1
  have hr : (0 : ℝ) < r := by exact_mod_cast pos_of_mem_levelStrip hz
  rw [show ((r : ℕ) : ℂ) = ((r : ℝ) : ℂ) by norm_cast, div_ofReal_re, abs_div, abs_of_pos hr,
    div_lt_one hr]
  exact hz

/-- The arguments `(m + 1) r ± z` lie in the right half-plane. -/
theorem re_shift_pos (hz : z ∈ levelStrip r) (m : ℕ) :
    0 < (((m : ℂ) + 1) * r + z).re ∧ 0 < (((m : ℂ) + 1) * r - z).re := by
  have h := abs_lt.1 (show |z.re| < (r : ℝ) from hz)
  have hm : (r : ℝ) ≤ ((m : ℝ) + 1) * r :=
    le_mul_of_one_le_left (Nat.cast_nonneg r) (by linarith [Nat.cast_nonneg (α := ℝ) m])
  simp only [add_re, sub_re, mul_re, natCast_re, natCast_im, one_re, add_im, one_im,
    mul_zero, sub_zero]
  exact ⟨by linarith, by linarith⟩

/-- The term of the sum for `(m + 1)` is small when `z` stays away from `± r`. -/
theorem exists_norm_remainderTerm_le :
    ∃ C, 0 < C ∧ ∀ (r : ℕ) (z : ℂ) (m : ℕ) (c : ℝ), 1 ≤ c → |z.re| + c ≤ r →
      ‖remainderTerm r z m‖ ≤ C * ‖z‖ / (c ^ 2 * ((m : ℝ) + 1) ^ 2) := by
  obtain ⟨C, hC, h⟩ := exists_norm_stirlingRem_sub_le
  refine ⟨2 * C, by linarith, fun r z m c hc hz => ?_⟩
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have ha := abs_le.1 (le_refl |z.re|)
  have key : c * ((m : ℝ) + 1) ≤ ((m : ℝ) + 1) * r - |z.re| := by nlinarith [abs_nonneg z.re]
  refine (h (c * ((m : ℝ) + 1)) (by nlinarith) _ _ ?_ ?_).trans ?_
  · simp only [add_re, mul_re, natCast_re, natCast_im, one_re, add_im, one_im, mul_zero, sub_zero]
    linarith
  · simp only [sub_re, add_re, mul_re, natCast_re, natCast_im, one_re, add_im, one_im, mul_zero,
      sub_zero]
    linarith
  · rw [show ((m : ℂ) + 1) * r + z - (((m : ℂ) + 1) * r - z) = 2 * z by ring, norm_mul,
      Complex.norm_ofNat, mul_pow, div_mul_eq_mul_div]
    exact le_of_eq (by ring)

theorem summable_one_div_succ_sq : Summable fun m : ℕ => 1 / ((m : ℝ) + 1) ^ 2 := by
  have := (Real.summable_one_div_nat_pow.2 one_lt_two).comp_injective (add_left_injective 1)
  simpa [Function.comp_def] using this

/-- The sum of the variations converges on the strip. -/
theorem summable_remainderTerm (hz : z ∈ levelStrip r) : Summable (remainderTerm r z) := by
  obtain ⟨C, hC, h⟩ := exists_norm_stirlingRem_sub_le
  have hr : (1 : ℝ) ≤ r := by exact_mod_cast pos_of_mem_levelStrip hz
  refine (summable_one_div_succ_sq.mul_left (8 * C * ‖z‖)).of_norm_bounded_eventually_nat ?_
  filter_upwards [eventually_ge_atTop ⌈2 * |z.re| + 2⌉₊] with m hm
  have hm' : 2 * |z.re| + 2 ≤ (m : ℝ) := Nat.ceil_le.1 hm
  have ha := abs_le.1 (le_refl |z.re|)
  have key : ((m : ℝ) + 1) / 2 ≤ ((m : ℝ) + 1) * r - |z.re| := by nlinarith
  refine (h (((m : ℝ) + 1) / 2) (by linarith [abs_nonneg z.re]) _ _ ?_ ?_).trans ?_
  · simp only [add_re, mul_re, natCast_re, natCast_im, one_re, add_im, one_im, mul_zero, sub_zero]
    linarith
  · simp only [sub_re, add_re, mul_re, natCast_re, natCast_im, one_re, add_im, one_im, mul_zero,
      sub_zero]
    linarith
  · rw [show ((m : ℂ) + 1) * r + z - (((m : ℂ) + 1) * r - z) = 2 * z by ring, norm_mul,
      Complex.norm_ofNat, div_pow, mul_one_div, div_div_eq_mul_div, div_mul_eq_mul_div]
    exact le_of_eq (by ring)

/-- The summand of `gammaCorr` for `(m + 1)`. -/
def corrTerm (r : ℕ) (z : ℂ) (m : ℕ) : ℂ :=
  r * sinPrimTerm m (z / r) - sinTerm m (z / r) / 2 + remainderTerm r z m

theorem hasSum_corrTerm (hz : z ∈ levelStrip r) : HasSum (corrTerm r z) (gammaCorr r z) :=
  (((summable_sinTerm (z / r)).2.hasSum.mul_left (r : ℂ)).sub
    ((summable_sinTerm (z / r)).1.hasSum.div_const 2)).add (summable_remainderTerm hz).hasSum

/-- A factor of the product is a ratio of values of `Γ`. -/
theorem exp_corrTerm (hz : z ∈ levelStrip r) (m : ℕ) :
    exp (corrTerm r z m) = Gamma (((m : ℂ) + 1) * r + z) /
      (Gamma (((m : ℂ) + 1) * r - z) * (((m : ℂ) + 1) * r - z)) *
        exp (-((2 * z - 1) * Real.log (((m : ℝ) + 1) * r))) := by
  obtain ⟨h1, h2⟩ := re_shift_pos hz m
  set M : ℂ := ((m : ℂ) + 1) * r with hM
  have hr : 0 < r := pos_of_mem_levelStrip hz
  have hr0 : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hr.ne'
  have hMr : (0 : ℝ) < ((m : ℝ) + 1) * r := by positivity
  have hMc : M = ((((m : ℝ) + 1) * r : ℝ) : ℂ) := by rw [hM]; push_cast; ring
  obtain ⟨q1, q2⟩ := re_factor_pos (div_mem_unitStrip hz) m
  have e1 : z / r / ((m : ℂ) + 1) = z / M := by rw [hM, div_div, mul_comm (r : ℂ)]
  rw [e1] at q1 q2
  have hM0 : M ≠ 0 := by rw [hMc]; exact ofReal_ne_zero.2 hMr.ne'
  have l1 : log (M + z) = (Real.log (((m : ℝ) + 1) * r) : ℂ) + log (1 + z / M) := by
    rw [← log_ofReal_mul hMr (fun h => by rw [h] at q1; simp at q1), ← hMc]
    congr 1; field_simp
  have l2 : log (M - z) = (Real.log (((m : ℝ) + 1) * r) : ℂ) + log (1 - z / M) := by
    rw [← log_ofReal_mul hMr (fun h => by rw [h] at q2; simp at q2), ← hMc]
    congr 1; field_simp
  have e : corrTerm r z m = stirlingLogGamma (M + z) - stirlingLogGamma (M - z) - log (M - z) -
      (2 * z - 1) * Real.log (((m : ℝ) + 1) * r) := by
    rw [corrTerm, sinPrimTerm, sinTerm, e1, remainderTerm, stirlingLogGamma, stirlingLogGamma,
      l1, l2, ← hM]
    have p1 : (r : ℂ) * ((m : ℂ) + 1 + z / r) = M + z := by rw [hM]; field_simp
    have p2 : (r : ℂ) * ((m : ℂ) + 1 - z / r) = M - z := by rw [hM]; field_simp
    have p3 : (r : ℂ) * (z / r) = z := mul_div_cancel₀ _ hr0
    linear_combination log (1 + z / M) * p1 - log (1 - z / M) * p2 - 2 * p3
  rw [e, exp_sub, exp_sub, exp_sub, exp_log (fun h => by rw [h] at h2; simp at h2),
    exp_stirlingLogGamma (mem_slitPlane_of_re_pos h1),
    exp_stirlingLogGamma (mem_slitPlane_of_re_pos h2), exp_neg]
  simp only [div_eq_mul_inv, mul_inv]
  ring

/-- The functional equation. -/
theorem invGamma_eq_sin_mul (hz : z ∈ levelStrip r) (hz1 : z + 1 ∈ levelStrip r) :
    invGamma r z = sin (Real.pi * z / r) * invGamma r (z + 1) := by
  have hr : 0 < r := pos_of_mem_levelStrip hz
  have hr0 : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hr.ne'
  have hfac : ∀ m : ℕ, exp (corrTerm r (z + 1) m) =
      exp (corrTerm r z m) * (1 - (z / r) ^ 2 / ((m : ℂ) + 1) ^ 2) := by
    intro m
    obtain ⟨a1, a2⟩ := re_shift_pos hz m
    obtain ⟨b1, b2⟩ := re_shift_pos hz1 m
    rw [exp_corrTerm hz m, exp_corrTerm hz1 m]
    set M : ℂ := ((m : ℂ) + 1) * r with hM
    have ne : ∀ w : ℂ, 0 < w.re → w ≠ 0 := fun w hw h => by rw [h] at hw; simp at hw
    have g1 : Gamma (M + (z + 1)) = (M + z) * Gamma (M + z) := by
      rw [← add_assoc, Gamma_add_one _ (ne _ a1)]
    have g2 : Gamma (M - z) = (M - (z + 1)) * Gamma (M - (z + 1)) := by
      rw [show M - z = M - (z + 1) + 1 by ring, Gamma_add_one _ (ne _ b2)]
    have hMr : (0 : ℝ) < ((m : ℝ) + 1) * r := by positivity
    have hexp : exp (-((2 * (z + 1) - 1) * (Real.log (((m : ℝ) + 1) * r) : ℂ))) =
        exp (-((2 * z - 1) * (Real.log (((m : ℝ) + 1) * r) : ℂ))) / M ^ 2 := by
      have : exp (2 * (Real.log (((m : ℝ) + 1) * r) : ℂ)) = M ^ 2 := by
        rw [two_mul, exp_add, ← ofReal_exp, Real.exp_log hMr, hM]; push_cast; ring
      rw [← this, ← exp_sub]; ring_nf
    rw [g1, g2, hexp]
    have n1 := Gamma_ne_zero_of_re_pos b2
    have n2 := ne _ b2
    have n3 := ne _ a2
    have n4 : M ≠ 0 := by rw [hM]; exact mul_ne_zero (Nat.cast_add_one_ne_zero m) hr0
    have e2 : (z / r) ^ 2 / ((m : ℂ) + 1) ^ 2 = z ^ 2 / M ^ 2 := by
      rw [hM, div_pow, div_div, mul_pow, mul_comm ((r : ℂ) ^ 2)]
    rw [e2]
    field_simp
    ring
  have hp : Tendsto (fun n : ℕ => ∏ m ∈ Finset.range n,
      (1 - (z / r) ^ 2 / ((m : ℂ) + 1) ^ 2)) atTop
      (𝓝 (exp (gammaCorr r (z + 1)) / exp (gammaCorr r z))) := by
    refine ((hasSum_corrTerm hz1).cexp.tendsto_prod_nat.div
      (hasSum_corrTerm hz).cexp.tendsto_prod_nat (exp_ne_zero _)).congr fun n => ?_
    simp only [Function.comp_apply, Pi.div_apply]
    rw [div_eq_iff (Finset.prod_ne_zero_iff.2 fun m _ => exp_ne_zero _), ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun m _ => by rw [hfac m, mul_comm]
  have hsin : sin (Real.pi * z / r) =
      Real.pi * (z / r) * (exp (gammaCorr r (z + 1)) / exp (gammaCorr r z)) := by
    rw [mul_div_assoc]
    exact tendsto_nhds_unique (Complex.tendsto_euler_sin_prod (z / r))
      (hp.const_mul ((Real.pi : ℂ) * (z / r)))
  rw [invGamma, invGamma, one_div_Gamma_eq_self_mul_one_div_Gamma_add_one z, hsin,
    exp_sub (-(z * (Real.log (Real.pi / r) : ℂ))), exp_sub (-((z + 1) * (Real.log (Real.pi / r) : ℂ))),
    show -((z + 1) * (Real.log (Real.pi / r) : ℂ)) =
      -(z * (Real.log (Real.pi / r) : ℂ)) - (Real.log (Real.pi / r) : ℂ) by ring, exp_sub,
    ← ofReal_exp, Real.exp_log (by positivity : 0 < Real.pi / r)]
  push_cast
  have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have := exp_ne_zero (gammaCorr r (z + 1))
  have := exp_ne_zero (gammaCorr r z)
  field_simp

/-- The value at `1`. -/
theorem invGamma_one (hr : 2 ≤ r) : invGamma r 1 = r / Real.pi := by
  have hz : (1 : ℂ) ∈ levelStrip r := by
    show |(1 : ℂ).re| < (r : ℝ)
    rw [one_re, abs_one]
    exact_mod_cast hr
  have hfac : ∀ m, exp (corrTerm r 1 m) = 1 := fun m => by
    obtain ⟨a1, a2⟩ := re_shift_pos hz m
    have ne : ∀ w : ℂ, 0 < w.re → w ≠ 0 := fun w hw h => by rw [h] at hw; simp at hw
    rw [exp_corrTerm hz m]
    set M : ℂ := ((m : ℂ) + 1) * r with hM
    have hMr : (0 : ℝ) < ((m : ℝ) + 1) * r := by positivity
    have hM0 : M ≠ 0 := mul_ne_zero (Nat.cast_add_one_ne_zero m) (Nat.cast_ne_zero.2 (by omega))
    have g1 : Gamma (M + 1) = M * ((M - 1) * Gamma (M - 1)) := by
      rw [Gamma_add_one _ hM0, ← Gamma_add_one _ (ne _ a2), sub_add_cancel]
    have g3 : exp (-((2 * 1 - 1) * (Real.log (((m : ℝ) + 1) * r) : ℂ))) = M⁻¹ := by
      rw [show (2 : ℂ) * 1 - 1 = 1 by ring, one_mul, exp_neg, ← ofReal_exp, Real.exp_log hMr, hM]
      push_cast; ring
    rw [g1, g3]
    have := Gamma_ne_zero_of_re_pos a2
    have := ne _ a2
    field_simp
  have h1 : exp (gammaCorr r 1) = 1 := by
    refine tendsto_nhds_unique (hasSum_corrTerm hz).cexp.tendsto_prod_nat ?_
    simp [Function.comp_apply, hfac]
  rw [invGamma, Gamma_one, inv_one, one_mul, exp_sub, h1, div_one, one_mul, exp_neg, ← ofReal_exp,
    Real.exp_log (by positivity : 0 < Real.pi / r)]
  push_cast
  rw [inv_div]

/-- The reflection formula. -/
theorem invGamma_mul_invGamma_one_sub (hz : z ∈ levelStrip r) (hz1 : 1 - z ∈ levelStrip r) :
    invGamma r z * invGamma r (1 - z) = r * sin (Real.pi * z) / Real.pi ^ 2 := by
  have hr : 0 < r := pos_of_mem_levelStrip hz
  have hfac : ∀ m, exp (corrTerm r z m) * exp (corrTerm r (1 - z) m) = 1 := fun m => by
    obtain ⟨a1, a2⟩ := re_shift_pos hz m
    obtain ⟨b1, b2⟩ := re_shift_pos hz1 m
    have ne : ∀ w : ℂ, 0 < w.re → w ≠ 0 := fun w hw h => by rw [h] at hw; simp at hw
    rw [exp_corrTerm hz m, exp_corrTerm hz1 m]
    set M : ℂ := ((m : ℂ) + 1) * r with hM
    have g1 : Gamma (M + (1 - z)) = (M - z) * Gamma (M - z) := by
      rw [← Gamma_add_one _ (ne _ a2)]; ring_nf
    have g2 : Gamma (M + z) = (M - (1 - z)) * Gamma (M - (1 - z)) := by
      rw [← Gamma_add_one _ (ne _ b2)]; ring_nf
    have g3 : exp (-((2 * (1 - z) - 1) * (Real.log (((m : ℝ) + 1) * r) : ℂ))) =
        (exp (-((2 * z - 1) * (Real.log (((m : ℝ) + 1) * r) : ℂ))))⁻¹ := by
      rw [← exp_neg]; ring_nf
    rw [g1, g2, g3]
    have := Gamma_ne_zero_of_re_pos a2
    have := Gamma_ne_zero_of_re_pos b2
    have := ne _ a2
    have := ne _ b2
    have := exp_ne_zero (-((2 * z - 1) * (Real.log (((m : ℝ) + 1) * r) : ℂ)))
    field_simp
  have h1 : exp (gammaCorr r z) * exp (gammaCorr r (1 - z)) = 1 := by
    refine tendsto_nhds_unique ((hasSum_corrTerm hz).cexp.tendsto_prod_nat.mul
      (hasSum_corrTerm hz1).cexp.tendsto_prod_nat) ?_
    simp [← Finset.prod_mul_distrib, hfac]
  rw [invGamma, invGamma, mul_mul_mul_comm, ← mul_inv, Gamma_mul_Gamma_one_sub, inv_div, ← exp_add,
    show -(z * (Real.log (Real.pi / r) : ℂ)) - gammaCorr r z +
      (-((1 - z) * (Real.log (Real.pi / r) : ℂ)) - gammaCorr r (1 - z)) =
      -(Real.log (Real.pi / r) : ℂ) - (gammaCorr r z + gammaCorr r (1 - z)) by ring,
    exp_sub, exp_add, h1, div_one, exp_neg, ← ofReal_exp, Real.exp_log (by positivity : 0 < Real.pi / r)]
  push_cast
  rw [inv_div]
  ring

/-- The interpolation is analytic on the strip. -/
theorem differentiableAt_invGamma (hz : z ∈ levelStrip r) :
    DifferentiableAt ℂ (invGamma r) z := by
  obtain ⟨C, hC, h⟩ := exists_norm_stirlingRem_sub_le
  have hr : 0 < r := pos_of_mem_levelStrip hz
  set R : ℝ := ‖z‖ + 1
  obtain ⟨N, hN⟩ := exists_nat_ge (2 * R + 2)
  set U : Set ℂ := levelStrip r ∩ Metric.ball 0 R
  have hU : IsOpen U := (isOpen_levelStrip r).inter Metric.isOpen_ball
  have hzU : z ∈ U := ⟨hz, by simp [R]⟩
  have hd : ∀ w ∈ levelStrip r, ∀ m, DifferentiableAt ℂ (fun v => remainderTerm r v m) w := by
    intro w hw m
    obtain ⟨a1, a2⟩ := re_shift_pos hw m
    exact ((differentiableAt_stirlingRem a1).comp w (differentiableAt_id.const_add _)).sub
      ((differentiableAt_stirlingRem a2).comp w (differentiableAt_id.const_sub _))
  have hb : ∀ w ∈ U, ∀ m : ℕ, ‖remainderTerm r w (m + N)‖ ≤
      8 * C * R * (1 / ((m : ℝ) + 1) ^ 2) := by
    intro w hw m
    have hwR : ‖w‖ ≤ R := (mem_ball_zero_iff.1 hw.2).le
    have ha := abs_le.1 ((abs_re_le_norm w).trans hwR)
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
    have hR0 : 0 ≤ R := by positivity
    have key : ((m : ℝ) + 1) / 2 + R + 1 / 2 ≤ (((m + N : ℕ) : ℝ) + 1) * r := by
      push_cast
      nlinarith [Nat.cast_nonneg (α := ℝ) N]
    refine (h (((m : ℝ) + 1) / 2 + 1 / 2) (by linarith) _ _ ?_ ?_).trans ?_
    · simp only [add_re, mul_re, natCast_re, natCast_im, one_re, add_im, one_im, mul_zero, sub_zero]
      linarith
    · simp only [sub_re, add_re, mul_re, natCast_re, natCast_im, one_re, add_im, one_im, mul_zero,
        sub_zero]
      linarith
    · rw [show (((m + N : ℕ) : ℂ) + 1) * r + w - ((((m + N : ℕ) : ℂ) + 1) * r - w) = 2 * w by ring,
        norm_mul, Complex.norm_ofNat]
      calc C / (((m : ℝ) + 1) / 2 + 1 / 2) ^ 2 * (2 * ‖w‖)
          ≤ C / (((m : ℝ) + 1) / 2) ^ 2 * (2 * R) := by gcongr; linarith
        _ = 8 * C * R * (1 / ((m : ℝ) + 1) ^ 2) := by field_simp; ring
  have hrem : DifferentiableAt ℂ (remainderSum r) z := by
    have h1 : DifferentiableAt ℂ (fun w => ∑ m ∈ Finset.range N, remainderTerm r w m +
        ∑' m, remainderTerm r w (m + N)) z :=
      (DifferentiableAt.fun_sum fun m _ => hd z hz m).add
        ((differentiableOn_tsum_of_summable_norm (summable_one_div_succ_sq.mul_left _)
          (fun m w hw => (hd w hw.1 _).differentiableWithinAt) hU
          fun m w hw => hb w hw m).differentiableAt (hU.mem_nhds hzU))
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_levelStrip r).mem_nhds hz] with w hw
    exact ((summable_remainderTerm hw).sum_add_tsum_nat_add N).symm
  obtain ⟨k1, k2⟩ := hasDerivAt_sincPrim (div_mem_unitStrip hz)
  exact (differentiable_one_div_Gamma z).mul (((differentiableAt_id.mul_const _).neg.sub
    ((((k1.differentiableAt.comp z (f := fun w : ℂ => w / (r : ℂ)) (by fun_prop)).const_mul _).sub
      ((k2.comp z (f := fun w : ℂ => w / (r : ℂ)) (by fun_prop)).div_const _)).add hrem)).cexp)

end QuantumGroup.SixJAsymptotic
