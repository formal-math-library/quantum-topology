import Canon.Lemmas.SixJ.Laplace
import Canon.Lemmas.QuantumGroup.SixJ.TaylorWoodward.SummandLimit

/-!
# Laplace's method on the window about the moving saddle
-/

noncomputable section

open Complex Filter Topology Set SixJ

namespace QuantumGroup.SixJAsymptotic

variable {a : Fin 6 → ℝ}

/-- **Laplace's method at the saddle.**  On a short horizontal segment the rate is strictly
largest at the saddle, and the integral of the integrand, rescaled, converges. -/
theorem IsShape.exists_window (ha : IsShape a) {b : ℕ → Fin 6 → ℝ}
    (hb : Tendsto b atTop (𝓝 a)) :
    ∃ w₀ > 0, ∀ w, 0 < w → w ≤ w₀ →
      (shapePhase a (saddlePoint a + (w : ℝ))).re < (shapePhase a (saddlePoint a)).re ∧
      (shapePhase a (saddlePoint a + (-w : ℝ))).re < (shapePhase a (saddlePoint a)).re ∧
      Tendsto (fun r : ℕ => (√r : ℂ) * ∫ t in -w..w, integrand r (b r) (saddlePoint (b r) + t) *
          (exp (-(r * shapePhase (b r) (saddlePoint (b r)))) *
            (((2 * Real.pi ^ 2 / r) ^ 4 : ℝ) : ℂ))) atTop
        (𝓝 (-(2 * Real.pi * I) * exp (-kappaLog a / 2) *
          (2 * Real.pi / saddleCurvature a) ^ (1 / 2 : ℂ))) := by
  set β := saddleCurvature a
  set v₀ := saddlePoint a
  set Λ := -(2 * Real.pi * I) * exp (-kappaLog a / 2)
  have hΛ : Λ ≠ 0 := mul_ne_zero (neg_ne_zero.2 two_pi_I_ne_zero) (exp_ne_zero _)
  have hβ := ha.re_saddleCurvature_pos
  obtain ⟨ρ₁, hρ₁, hexp⟩ := ha.exists_phase_sub_le (show 0 < β.re / 4 by linarith)
  obtain ⟨ρ₂, hρ₂, hball⟩ := Metric.isOpen_iff.1
    ((ha.marks.isOpen_domain).inter (isOpen_lt continuous_const continuous_im)) v₀
      ⟨ha.saddlePoint_mem_domain, ha.saddlePoint_spec.im_pos⟩
  -- the bound of the rescaled integrand near the saddle
  have hjoint := ((ha.tendsto_integrand (r := Prod.fst) (q := Prod.snd)
    (tendsto_fst (f := (atTop : Filter ℕ))) tendsto_snd).norm).eventually_le_const
      (show ‖Λ‖ < 2 * ‖Λ‖ by linarith [norm_pos_iff.2 hΛ])
  rw [eventually_prod_iff] at hjoint
  obtain ⟨pr, hpr, pq, hpq, hpq'⟩ := hjoint
  obtain ⟨ρ₃, hρ₃, hpq⟩ := Metric.eventually_nhds_iff.1 hpq
  set ρ := min ρ₁ (min (ρ₂ / 3) (ρ₃ / 3))
  obtain ⟨r1, r2, r3⟩ : ρ ≤ ρ₁ ∧ ρ ≤ ρ₂ / 3 ∧ ρ ≤ ρ₃ / 3 := by
    simp only [ρ, min_le_iff, le_refl, true_or, or_true, and_self]
  have hρ : 0 < ρ := lt_min hρ₁ (lt_min (by linarith) (by linarith))
  refine ⟨ρ, hρ, fun w hw hwρ => ?_⟩
  have hre : ∀ b' : Fin 6 → ℝ, (∀ t : ℝ, |t| ≤ ρ₁ →
      ((∃ hb : IsShape b', saddlePoint b' + t ∈ hb.marks.domain) ∧ 0 < (saddlePoint b' + t).im) ∧
      ‖shapePhase b' (saddlePoint b' + t) - shapePhase b' (saddlePoint b') +
        β / 2 * (t : ℂ) ^ 2‖ ≤ β.re / 4 * t ^ 2) → ∀ t : ℝ, |t| ≤ ρ₁ →
      (shapePhase b' (saddlePoint b' + t)).re - (shapePhase b' (saddlePoint b')).re ≤
        -(β.re / 4 * t ^ 2) := fun b' h t ht => by
    have := (re_le_norm _).trans (h t ht).2
    simp only [add_re, sub_re, ← ofReal_pow, mul_re, div_ofNat_re, ofReal_re, ofReal_im, mul_zero,
      sub_zero] at this
    linarith
  have hside : ∀ t : ℝ, |t| = w →
      (shapePhase a (v₀ + t)).re < (shapePhase a v₀).re := fun t ht => by
    have := hre a hexp.self_of_nhds t (by linarith)
    have h2 : t ^ 2 = w ^ 2 := by rw [← sq_abs, ht]
    rw [h2] at this
    nlinarith [mul_pos hβ (sq_pos_of_pos hw)]
  refine ⟨hside w (abs_of_pos hw), hside (-w) (by rw [abs_neg, abs_of_pos hw]), ?_⟩
  set c : ℕ → ℂ := fun r => saddlePoint (b r)
  have hc : Tendsto c atTop (𝓝 v₀) := ha.continuousAt_saddlePoint.tendsto.comp hb
  set G : ℕ → ℝ → ℂ := fun r t => integrand r (b r) (c r + t) *
    (exp (-(r * shapePhase (b r) (c r))) * (((2 * Real.pi ^ 2 / r) ^ 4 : ℝ) : ℂ)) / Λ
  have hG : ∀ (r : ℕ) (t : ℝ), G r t = integrand r (b r) (c r + t) *
      exp (-(r * shapePhase (b r) (c r + t))) * (((2 * Real.pi ^ 2 / r) ^ 4 : ℝ) : ℂ) / Λ *
      exp (r * (shapePhase (b r) (c r + t) - shapePhase (b r) (c r))) := fun r t => by
    simp only [G]
    rw [show exp ((r : ℂ) * (shapePhase (b r) (c r + t) - shapePhase (b r) (c r))) =
      exp (r * shapePhase (b r) (c r + t)) * exp (-(r * shapePhase (b r) (c r))) by
        rw [← exp_add]; ring_nf, exp_neg, exp_neg]
    have := exp_ne_zero ((r : ℂ) * shapePhase (b r) (c r + t))
    field_simp
  have hnear : ∀ᶠ r in atTop, ∀ t : ℝ, |t| ≤ ρ →
      dist (b r) a < ρ₃ / 3 ∧ dist (c r + t) v₀ ≤ 2 * ρ₂ / 3 ∧ dist (c r + t) v₀ < ρ₃ := by
    filter_upwards [(Metric.tendsto_nhds.1 hb) (ρ₃ / 3) (by linarith),
      (Metric.tendsto_nhds.1 hc) ρ hρ] with r h1 h2 t ht
    have : dist (c r + t) v₀ ≤ |t| + dist (c r) v₀ := by
      calc dist (c r + t) v₀ ≤ dist (c r + (t : ℂ)) (c r) + dist (c r) v₀ := dist_triangle _ _ _
        _ = _ := by rw [dist_eq, add_sub_cancel_left, norm_real, Real.norm_eq_abs]
    exact ⟨h1, by linarith, by linarith⟩
  have hlevel : ∀ᶠ r in atTop, ∀ v ∈ Metric.closedBall v₀ (2 * ρ₂ / 3), v ∈ levelDomain r (b r) := by
    have := eventually_norm_integrand_le ha (isCompact_closedBall v₀ (2 * ρ₂ / 3))
      (fun v hv => (hball (Metric.closedBall_subset_ball (by linarith) hv)).1) one_pos
    exact ((tendsto_id.prodMk hb).eventually this).mono fun r hr v hv => (hr v hv).1
  have habs : ∀ {t : ℝ}, t ∈ Icc (-w) w → |t| ≤ ρ := fun ht =>
    abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hlap := tendsto_laplace (G := G) (β := β) hβ hw (C := 2) (c := β.re / 4) zero_le_two
    (by linarith) ?_ ?_ ?_
  · have := hlap.const_mul Λ
    refine this.congr fun r => ?_
    simp only [G, intervalIntegral.integral_div]
    rw [mul_left_comm, mul_div_cancel₀ _ hΛ]
  · filter_upwards [hnear, hlevel] with r hn hl t ht
    obtain ⟨-, h2, -⟩ := hn t (habs ht)
    have him : 0 < (c r + t).im :=
      (hball (Metric.closedBall_subset_ball (by linarith) (Metric.mem_closedBall.2 h2))).2
    refine ContinuousAt.continuousWithinAt ?_
    rcases r.eq_zero_or_pos with rfl | hr
    · refine (continuousAt_const (y := (0 : ℂ))).congr (Eventually.of_forall fun u => ?_)
      simp [G, integrand]
    have hd := differentiableAt_integrand (hl _ (Metric.mem_closedBall.2 h2))
      (sin_pi_mul_ne_zero_of_im_ne_zero (by simp [hr.ne']; simpa using him.ne'))
    exact ((hd.continuousAt.comp (f := fun u : ℝ => c r + u) (by fun_prop)).mul_const _).div_const _
  · filter_upwards [hnear, hpr, hb.eventually hexp] with r hn hr he t ht
    obtain ⟨h1, -, h3⟩ := hn t (habs ht)
    rw [hG, norm_mul, norm_exp, norm_div]
    have hF := hpq' hr (hpq (y := (b r, c r + t)) (by
      rw [Prod.dist_eq]; exact max_lt (by linarith) h3))
    have hq := hre (b r) he t ((habs ht).trans r1)
    have hmul := mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg (α := ℝ) r)
    refine mul_le_mul ?_ (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le zero_le_two
    · rw [div_le_iff₀ (norm_pos_iff.2 hΛ)]
      exact hF
    · simp only [mul_re, natCast_re, natCast_im, zero_mul, sub_zero, sub_re]
      linarith
  · intro s
    have ht : Tendsto (fun r : ℕ => s / √(r : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    have hv : Tendsto (fun r : ℕ => c r + ((s / √(r : ℝ) : ℝ) : ℂ)) atTop (𝓝 v₀) := by
      simpa using hc.add ((continuous_ofReal.tendsto 0).comp ht)
    have h1 := ((ha.tendsto_integrand (r := fun r : ℕ => r)
      (q := fun r : ℕ => (b r, c r + ((s / √(r : ℝ) : ℝ) : ℂ))) tendsto_id
      (hb.prodMk_nhds hv)).div_const Λ)
    rw [div_self hΛ] at h1
    have h2 : Tendsto (fun r : ℕ => (r : ℂ) * (shapePhase (b r) (c r + ((s / √(r : ℝ) : ℝ) : ℂ)) -
        shapePhase (b r) (c r))) atTop (𝓝 (-(β / 2) * (s : ℂ) ^ 2)) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      set ε' := ε / (2 * (s ^ 2 + 1))
      obtain ⟨ρ', hρ', he⟩ := ha.exists_phase_sub_le (show 0 < ε' by positivity)
      filter_upwards [hb.eventually he, (Metric.tendsto_nhds.1 ht) ρ' hρ', eventually_gt_atTop 0]
        with r hr hs hr0
      rw [dist_zero_right, Real.norm_eq_abs] at hs
      have hrp : (0 : ℝ) < r := by exact_mod_cast hr0
      have hsq : (r : ℝ) * (s / √(r : ℝ)) ^ 2 = s ^ 2 := by
        rw [div_pow, Real.sq_sqrt hrp.le]; field_simp
      have hsqc : (r : ℂ) * ((s / √(r : ℝ) : ℝ) : ℂ) ^ 2 = (s : ℂ) ^ 2 := by
        exact_mod_cast congrArg (fun x : ℝ => (x : ℂ)) hsq
      rw [dist_eq]
      calc ‖(r : ℂ) * (shapePhase (b r) (c r + ((s / √(r : ℝ) : ℝ) : ℂ)) - shapePhase (b r) (c r)) -
            -(β / 2) * (s : ℂ) ^ 2‖
          = (r : ℝ) * ‖shapePhase (b r) (c r + ((s / √(r : ℝ) : ℝ) : ℂ)) - shapePhase (b r) (c r) +
            β / 2 * ((s / √(r : ℝ) : ℝ) : ℂ) ^ 2‖ := by
            rw [show ∀ X : ℂ, (r : ℝ) * ‖X‖ = ‖(r : ℂ) * X‖ from fun X => by simp]
            congr 1
            linear_combination (-(β / 2)) * hsqc
        _ ≤ (r : ℝ) * (ε' * (s / √(r : ℝ)) ^ 2) := by gcongr; exact (hr _ hs.le).2
        _ = ε' * s ^ 2 := by rw [mul_left_comm, hsq]
        _ < ε := by
            simp only [ε']
            rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
            nlinarith
    have := h1.mul ((continuous_exp.tendsto _).comp h2)
    rw [one_mul] at this
    exact this.congr fun r => (hG r _).symm

end QuantumGroup.SixJAsymptotic
