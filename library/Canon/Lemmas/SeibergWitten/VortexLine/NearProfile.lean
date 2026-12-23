/-
Sections near a radial vortex.
-/
import Canon.Lemmas.SeibergWitten.VortexLine.Profile
import Mathlib.Analysis.Complex.BorelCaratheodory

/-!
# Sections with nearly the norm of a radial vortex

A section that is nearly holomorphic for the connection of a vortex `z ^ k exp g` and has nearly the
norm of the vortex is near the vortex, up to a constant phase.

## Main result

* `SeibergWitten.VortexLine.exists_forall_norm_sub_pow_mul_exp_le`
-/

open Complex Set Metric SeibergWitten.PlaneVortex StableMappingClass.Moduli
open scoped ContDiff

noncomputable section

namespace SeibergWitten.VortexLine

/-- A holomorphic function is nearly a multiple of `z ^ k` if its norm is at most that of `z ^ k`,
up to a small error, and nearly one at `1`. -/
private theorem exists_forall_norm_sub_pow_mul_le_of_holomorphic {R : ℝ} (hR : 0 ≤ R) (k : ℕ)
    {δ : ℝ} (hδ : 0 < δ) : ∃ ε, 0 < ε ∧ ∀ f : ℂ → ℂ, DifferentiableOn ℂ f (ball 0 (2 * R + 3)) →
      (∀ z, ‖z‖ < 2 * R + 3 → ‖f z‖ ≤ ‖z‖ ^ k + ε) → 1 - ε ≤ ‖f 1‖ →
        ∀ z, ‖z‖ ≤ R → ‖f z - z ^ k * f 1‖ ≤ δ := by
  induction k generalizing δ with
  | zero =>
    refine ⟨min (1 / 4) (δ / 8), by positivity, fun f hf h h1 z hz => ?_⟩
    set ε : ℝ := min (1 / 4) (δ / 8) with hε
    have hε0 : 0 < ε := by positivity
    have hε1 : ε ≤ 1 / 4 := min_le_left _ _
    have h0 : f 1 ≠ 0 := norm_pos_iff.1 (by linarith)
    -- the quotient `f z / f 1 - 1` is small
    have h2 : ‖f (1 + (z - 1)) / f 1 - 1‖ ≤ 2 * (3 * ε) * ‖z - 1‖ / (2 * R + 2 - ‖z - 1‖) := by
      have h3 {w : ℂ} (hw : w ∈ ball (0 : ℂ) (2 * R + 2)) : ‖1 + w‖ < 2 * R + 3 := by
        have := mem_ball_zero_iff.1 hw
        exact (norm_add_le _ _).trans_lt (by rw [norm_one]; linarith)
      refine borelCaratheodory_zero (f := fun w => f (1 + w) / f 1 - 1) (by positivity) ?_
        (fun w hw => ?_) (by linarith) ?_ (by simp [h0])
      · exact ((hf.comp (differentiableOn_id.const_add 1) fun w hw =>
          mem_ball_zero_iff.2 (h3 hw)).div_const _).sub_const _
      · have h4 : ‖f (1 + w) / f 1‖ ≤ 1 + 3 * ε := by
          rw [norm_div, div_le_iff₀ (norm_pos_iff.2 h0)]
          refine (h _ (h3 hw)).trans ?_
          rw [pow_zero]
          nlinarith
        have h5 := (re_le_norm _).trans h4
        exact (sub_re _ _).trans_le (by rw [one_re]; linarith)
      · rw [mem_ball_zero_iff]
        exact (norm_sub_le _ _).trans_lt (by rw [norm_one]; linarith)
    have h3 : ‖z - 1‖ ≤ R + 1 := (norm_sub_le _ _).trans (by rw [norm_one]; linarith)
    have h4 : 2 * (3 * ε) * ‖z - 1‖ / (2 * R + 2 - ‖z - 1‖) ≤ 6 * ε := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    have h5 := h 1 (by rw [norm_one]; linarith)
    rw [add_sub_cancel, div_sub_one h0, norm_div, div_le_iff₀ (norm_pos_iff.2 h0)] at h2
    rw [pow_zero, one_mul]
    rw [norm_one, one_pow] at h5
    refine h2.trans ((mul_le_mul h4 h5 (norm_nonneg _) (by positivity)).trans ?_)
    nlinarith [min_le_right (1 / 4) (δ / 8)]
  | succ k ih =>
    obtain ⟨ε, hε, ih⟩ := ih (δ := δ / (2 * (R + 1))) (by positivity)
    set r : ℝ := min 1 (ε / 2) with hr
    have hr0 : 0 < r := by positivity
    have hr1 : r ≤ 1 := min_le_left _ _
    refine ⟨min (ε / 4 * r) (δ / (2 * (1 + R ^ (k + 1)))), by positivity, fun f hf h h1 z hz => ?_⟩
    set ε' : ℝ := min (ε / 4 * r) (δ / (2 * (1 + R ^ (k + 1)))) with hε'
    have hε'0 : 0 < ε' := by positivity
    have hε'1 : ε' ≤ ε / 4 * r := min_le_left _ _
    have hε'2 : ε' ≤ ε / 4 := hε'1.trans (mul_le_of_le_one_right (by positivity) hr1)
    have h0 : ‖f 0‖ ≤ ε' := by simpa using h 0 (by rw [norm_zero]; positivity)
    set F : ℂ → ℂ := dslope f 0 with hF
    have hF1 (w : ℂ) : f w - f 0 = w * F w := by
      have := sub_smul_dslope f 0 w
      rw [sub_zero, smul_eq_mul] at this
      exact this.symm
    have h2 : ‖F z - z ^ k * F 1‖ ≤ δ / (2 * (R + 1)) := by
      refine ih F ((differentiableOn_dslope (ball_mem_nhds _ (by linarith))).2 hf) (fun w hw => ?_)
        ?_ z hz
      · rcases lt_or_ge ‖w‖ r with hwr | hwr
        · have h3 : ‖F w‖ ≤ (r ^ (k + 1) + 2 * ε') / r := by
            refine norm_dslope_le_div_of_mapsTo_ball (hf.mono (ball_subset_ball (by linarith)))
              (fun v hv => mem_closedBall_iff_norm.2 ?_) (mem_ball_zero_iff.2 hwr)
            have h4 := mem_ball_zero_iff.1 hv
            have h5 := pow_le_pow_left₀ (norm_nonneg _) h4.le (k + 1)
            exact (norm_sub_le _ _).trans (by linarith [h v (by linarith)])
          have h4 : r ^ k ≤ ‖w‖ ^ k + r := by
            rcases eq_or_ne k 0 with rfl | hk
            · simpa using hr0.le
            · exact (pow_le_of_le_one hr0.le hr1 hk).trans (le_add_of_nonneg_left (by positivity))
          refine h3.trans ((div_le_iff₀ hr0).2 ?_)
          have h5 : r ≤ ε / 2 := min_le_right _ _
          rw [pow_succ]
          nlinarith
        · have h3 := congrArg norm (hF1 w)
          rw [norm_mul] at h3
          have h4 : ‖w‖ * ‖F w‖ ≤ ‖w‖ * (‖w‖ ^ k + ε) := by
            rw [← h3, mul_add, ← pow_succ']
            refine (norm_sub_le _ _).trans ?_
            nlinarith [h w hw]
          exact le_of_mul_le_mul_left h4 (hr0.trans_le hwr)
      · have h3 := hF1 1
        rw [one_mul] at h3
        rw [← h3]
        linarith [norm_sub_norm_le (f 1) (f 0)]
    have h3 : f z - z ^ (k + 1) * f 1 = f 0 * (1 - z ^ (k + 1)) + z * (F z - z ^ k * F 1) := by
      have h4 := hF1 1
      rw [one_mul] at h4
      linear_combination hF1 z - z ^ (k + 1) * h4
    have h4 : ‖1 - z ^ (k + 1)‖ ≤ 1 + R ^ (k + 1) := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_one, norm_pow]
      gcongr
    have h5 : ε' * (1 + R ^ (k + 1)) ≤ δ / 2 :=
      (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans_eq (by field_simp)
    have h6 : R * (δ / (2 * (R + 1))) ≤ δ / 2 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) two_pos]
      nlinarith
    rw [h3]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    linarith [mul_le_mul h0 h4 (norm_nonneg _) hε'0.le, mul_le_mul hz h2 (norm_nonneg _) hR]

/-- A function with nearly the norm of `z ^ k` and small `∂̄` is near a multiple of `z ^ k`. -/
private theorem exists_forall_norm_sub_pow_mul_le (k : ℕ) {R : ℝ} (hR : 0 ≤ R) {δ : ℝ}
    (hδ : 0 < δ) : ∃ ε, 0 < ε ∧ ∀ h : ℂ → ℂ, ContDiffOn ℝ ∞ h (ball 0 (2 * R + 5)) →
      (∀ z, ‖z‖ < 2 * R + 5 → ‖wirtingerBar h z‖ ≤ ε ∧ |‖h z‖ - ‖z‖ ^ k| ≤ ε) →
        ∀ z, ‖z‖ ≤ R → ‖h z - z ^ k * h 1‖ ≤ δ := by
  obtain ⟨ε₁, hε₁, h₁⟩ := exists_forall_norm_sub_pow_mul_le_of_holomorphic hR k (half_pos hδ)
  set C : ℝ := ∫ w in closedBall (0 : ℂ) (4 * R + 8), ‖w⁻¹‖ with hC
  have hC0 : 0 ≤ C := MeasureTheory.integral_nonneg fun w => norm_nonneg _
  refine ⟨min (ε₁ / (C + 1)) (δ / (2 * (C + 1) * (1 + R ^ k))), by positivity,
    fun h hh hhε z hz => ?_⟩
  set ε : ℝ := min (ε₁ / (C + 1)) (δ / (2 * (C + 1) * (1 + R ^ k))) with hε
  have hε0 : 0 < ε := by positivity
  have hdb := (contDiffOn_wirtinger isOpen_ball hh).2
  -- the part of `h` with this `∂̄`
  let χ : ContDiffBump (0 : ℂ) := ⟨2 * R + 3, 2 * R + 4, by positivity, by linarith⟩
  have hσ : ContDiff ℝ ∞ fun z => (χ z : ℂ) * wirtingerBar h z := by
    refine contDiff_iff_contDiffAt.2 fun z => ?_
    rcases lt_or_ge ‖z‖ (2 * R + 5) with hz | hz
    · exact (ofRealCLM.contDiff.comp χ.contDiff).contDiffAt.mul
        (hdb.contDiffAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hz)))
    · refine (contDiffAt_const (c := 0)).congr_of_eventuallyEq ?_
      filter_upwards [continuous_norm.continuousAt.eventually_const_lt
        (show 2 * R + 4 < ‖z‖ by linarith)] with w hw
      rw [χ.zero_of_le_dist (by rw [dist_zero_right]; exact hw.le), ofReal_zero, zero_mul]
  obtain ⟨u, hu, hu1, hu2⟩ := exists_wirtingerBar_eq hσ
    (χ.hasCompactSupport.comp_left (g := ((↑) : ℝ → ℂ)) ofReal_zero).mul_right
  have hub {z : ℂ} (hz : ‖z‖ < 2 * R + 4) : ‖u z‖ ≤ C * ε := by
    have h1 : MeasureTheory.Integrable ((closedBall (0 : ℂ) (4 * R + 8)).indicator
        fun w => ‖w⁻¹‖ * ε) := by
      refine MeasureTheory.IntegrableOn.integrable_indicator ?_ measurableSet_closedBall
      exact (locallyIntegrable_inv.integrableOn_isCompact
        (isCompact_closedBall _ _)).norm.mul_const ε
    have h2 := MeasureTheory.norm_integral_le_of_norm_le h1 (f := fun w =>
        (χ (z - w) : ℂ) * wirtingerBar h (z - w) / w) (.of_forall fun w => ?_)
    · rw [hu2, norm_mul, hC, ← MeasureTheory.integral_mul_const,
        ← MeasureTheory.integral_indicator measurableSet_closedBall]
      refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans h2
      rw [norm_inv, norm_real, Real.norm_of_nonneg Real.pi_pos.le]
      exact inv_le_one_of_one_le₀ (by linarith [Real.two_le_pi])
    · rcases lt_or_ge ‖z - w‖ (2 * R + 4) with h3 | h3
      · have h4 : ‖w‖ ≤ 4 * R + 8 := by
          have := norm_sub_norm_le w z
          rw [norm_sub_rev] at this
          linarith
        rw [indicator_of_mem (mem_closedBall_zero_iff.2 h4), div_eq_mul_inv, norm_mul, norm_mul,
          norm_real, Real.norm_of_nonneg χ.nonneg, mul_comm ‖w⁻¹‖]
        exact mul_le_mul_of_nonneg_right ((mul_le_of_le_one_left (norm_nonneg _) χ.le_one).trans
          (hhε _ (by linarith)).1) (norm_nonneg _)
      · rw [χ.zero_of_le_dist (by rw [dist_zero_right]; exact h3), ofReal_zero, zero_mul, zero_div,
          norm_zero]
        exact indicator_nonneg (fun _ _ => by positivity) w
  let f (z : ℂ) : ℂ := h z + -1 * u z
  have hf : DifferentiableOn ℂ f (ball 0 (2 * R + 3)) := fun z hz => by
    have hz' := mem_ball_zero_iff.1 hz
    have h1 : DifferentiableAt ℝ h z := (hh.contDiffAt (isOpen_ball.mem_nhds
      (mem_ball_zero_iff.2 (by linarith)))).differentiableAt (by simp)
    have h2 : DifferentiableAt ℝ u z := hu.differentiable (by simp) z
    refine (differentiableAt_of_wirtingerBar_eq_zero (f := f) (h1.add (h2.const_mul (-1)))
      ((wirtinger_add h1 (h2.const_mul (-1))).2.trans ?_)).differentiableWithinAt
    rw [(wirtinger_const_mul (-1) h2).2, hu1,
      χ.one_of_mem_closedBall (mem_closedBall_zero_iff.2 hz'.le), ofReal_one]
    ring
  have hε1 : (C + 1) * ε ≤ ε₁ :=
    (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)).trans_eq (by field_simp)
  have hε2 : (1 + R ^ k) * ((C + 1) * ε) ≤ δ / 2 := by
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans_eq (by field_simp)
  have hf1 {z : ℂ} (hz : ‖z‖ < 2 * R + 3) : |‖f z‖ - ‖z‖ ^ k| ≤ ε₁ := by
    have h1 : |‖f z‖ - ‖h z‖| ≤ C * ε := by
      refine (abs_norm_sub_norm_le _ _).trans ?_
      simpa [f] using hub (by linarith)
    linarith [(hhε z (by linarith)).2, abs_sub_le ‖f z‖ ‖h z‖ (‖z‖ ^ k)]
  have h1 := h₁ f hf (fun w hw => by linarith [(abs_le.1 (hf1 hw)).2]) (by
    have h1 := (abs_le.1 (hf1 (z := 1) (by rw [norm_one]; linarith))).1
    rw [norm_one, one_pow] at h1
    linarith) z hz
  have h2 : h z - z ^ k * h 1 = (f z - z ^ k * f 1) + (u z - z ^ k * u 1) := by
    simp only [f]
    ring
  have h3 : ‖u z - z ^ k * u 1‖ ≤ (1 + R ^ k) * ((C + 1) * ε) := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_pow, add_mul, one_mul]
    refine add_le_add ((hub (by linarith)).trans (by linarith)) (mul_le_mul
      (pow_le_pow_left₀ (norm_nonneg _) hz k) ((hub (by rw [norm_one]; linarith)).trans
        (by linarith)) (norm_nonneg _) (by positivity))
  rw [h2]
  exact (norm_add_le _ _).trans (by linarith)

/-- **A section with nearly the norm of a radial vortex** which is nearly holomorphic for its
connection is near the vortex, up to a constant phase. -/
theorem exists_forall_norm_sub_pow_mul_exp_le {g : ℂ → ℝ} (hg : ContDiff ℝ ∞ g) (k : ℕ) {R : ℝ}
    (hR : 0 ≤ R) {δ : ℝ} (hδ : 0 < δ) : ∃ ε, 0 < ε ∧ ∀ α : ℂ → ℂ,
      ContDiffOn ℝ ∞ α (ball 0 (2 * R + 5)) →
        (∀ z, ‖z‖ < 2 * R + 5 → ‖dbar (realConnection g) α z‖ ≤ ε ∧
          |‖α z‖ - ‖z‖ ^ k * Real.exp (g z)| ≤ ε) → α 1 = ‖α 1‖ →
            ∀ z, ‖z‖ ≤ R → ‖α z - z ^ k * Real.exp (g z)‖ ≤ δ := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) (2 * R + 5)).exists_bound_of_continuousOn
    (f := fun z => (Real.exp (g z), Real.exp (-g z)))
    (hg.continuous.rexp.prodMk hg.continuous.neg.rexp).continuousOn
  replace hM {z : ℂ} (hz : ‖z‖ ≤ 2 * R + 5) : Real.exp (g z) ≤ M ∧ Real.exp (-g z) ≤ M := by
    have h1 := norm_prod_le_iff.1 (hM z (mem_closedBall_zero_iff.2 hz))
    exact ⟨(le_abs_self _).trans h1.1, (le_abs_self _).trans h1.2⟩
  have hM0 : 0 < M := (Real.exp_pos _).trans_le (hM (z := 0) (by rw [norm_zero]; positivity)).1
  obtain ⟨ε, hε, h⟩ := exists_forall_norm_sub_pow_mul_le k hR (δ := δ / (2 * M)) (by positivity)
  refine ⟨min (ε / M) (δ / (2 * M * M * (R ^ k + 1))), by positivity, fun α hα h1 h2 z hz => ?_⟩
  set ε' := min (ε / M) (δ / (2 * M * M * (R ^ k + 1))) with hε'
  have h3 : M * ε' ≤ ε := (mul_le_mul_of_nonneg_left (min_le_left _ _) hM0.le).trans_eq
    (mul_div_cancel₀ _ hM0.ne')
  have hE (w : ℂ) : Real.exp (-g w) * Real.exp (g w) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hn (w : ℂ) (hw : ‖w‖ < 2 * R + 5) : |‖Real.exp (-g w) * α w‖ - ‖w‖ ^ k| ≤ M * ε' := by
    have h4 : ‖Real.exp (-g w) * α w‖ - ‖w‖ ^ k =
        Real.exp (-g w) * (‖α w‖ - ‖w‖ ^ k * Real.exp (g w)) := by
      rw [norm_mul, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      linear_combination ‖w‖ ^ k * hE w
    rw [h4, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul (hM hw.le).2 (h1 w hw).2 (abs_nonneg _) hM0.le
  have h4 := h (fun w => Real.exp (-g w) * α w)
    ((ofRealCLM.contDiff.comp hg.neg.exp).contDiffOn.mul hα) (fun w hw =>
      ⟨?_, (hn w hw).trans h3⟩) z hz
  · have h5 : α z - z ^ k * Real.exp (g z) = Real.exp (g z) * (Real.exp (-g z) * α z -
        z ^ k * (Real.exp (-g 1) * α 1) + z ^ k * (Real.exp (-g 1) * α 1 - 1)) := by
      have h6 : (Real.exp (-g z) : ℂ) * Real.exp (g z) = 1 := by
        rw [← ofReal_mul, hE, ofReal_one]
      linear_combination (-α z) * h6
    have h6 : ‖(Real.exp (-g 1) : ℂ) * α 1 - 1‖ ≤ M * ε' := by
      have h7 := hn 1 (by rw [norm_one]; linarith)
      rw [norm_one, one_pow, norm_mul, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le] at h7
      rw [h2, ← ofReal_mul, ← ofReal_one, ← ofReal_sub, norm_real]
      exact h7
    have h7 : R ^ k * (M * ε') ≤ δ / (2 * M) := by
      refine (mul_le_mul (le_add_of_nonneg_right zero_le_one) (mul_le_mul_of_nonneg_left
        (min_le_right _ _) hM0.le) (by positivity) (by positivity)).trans_eq ?_
      field_simp
    rw [h5, norm_mul, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    refine (mul_le_mul (hM (by linarith)).1 ((norm_add_le _ _).trans (add_le_add h4
      ((norm_mul_le _ _).trans (mul_le_mul ?_ h6 (norm_nonneg _) (by positivity)))))
        (norm_nonneg _) hM0.le).trans ((mul_le_mul_of_nonneg_left (add_le_add_right h7 _)
          hM0.le).trans_eq ?_)
    · rw [norm_pow]
      gcongr
    · field_simp
      ring
  · have h5 : DifferentiableAt ℝ α w := (hα.contDiffAt (isOpen_ball.mem_nhds
      (mem_ball_zero_iff.2 hw))).differentiableAt (by simp)
    have h6 : DifferentiableAt ℝ (fun w => (g w : ℂ)) w :=
      ofRealCLM.differentiableAt.comp w (hg.differentiable (by simp) w)
    have h7 : wirtingerBar (fun w => (Real.exp (-g w) : ℂ) * α w) w =
        Real.exp (-g w) * (dbar (realConnection g) α w / 2) := by
      have h8 := wirtinger_exp (h6.const_mul (-1))
      have h9 : (fun w => (Real.exp (-g w) : ℂ)) = fun w => exp (-1 * (g w : ℂ)) :=
        funext fun w => by push_cast; ring_nf
      rw [(wirtinger_mul (f := fun w => (Real.exp (-g w) : ℂ))
        (h9 ▸ (h6.const_mul (-1)).cexp) h5).2, h9, h8.2, (wirtinger_const_mul (-1) h6).2,
          congrFun h9 w, dbar, realConnection]
      linear_combination (-exp (-1 * (g w : ℂ)) * wirtingerBar (fun w => (g w : ℂ)) w * α w) *
        I_mul_I
    rw [h7, norm_mul, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, norm_div, norm_ofNat]
    refine (mul_le_mul (hM hw.le).2 ((half_le_self (norm_nonneg _)).trans (h1 w hw).1)
      (by positivity) hM0.le).trans h3

end SeibergWitten.VortexLine
