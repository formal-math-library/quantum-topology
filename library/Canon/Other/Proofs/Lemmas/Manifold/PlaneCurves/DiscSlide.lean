import Canon.Other.Proofs.Lemmas.Manifold.PlaneCurves.AxisTurn
import Canon.Other.Proofs.Lemmas.Manifold.PlaneCurves.DiscUnion

/-!
# A disc slid over a small one

A disc with centre on the first axis at distance `L` from the origin is enlarged by a disc about
the origin which it overlaps a little. The union has a smooth star-shaped edge which agrees with
the two circles outside a small ball about their common part, and stays outside a smaller disc
about the origin.

## Main results

* `exists_radius_discSlide`
-/

noncomputable section

open Set Function Metric Filter Topology
open scoped ContDiff RealInnerProductSpace

namespace Canon

/-- The origin in polar coordinates. -/
theorem turnPolar_zero_right (t : ℝ) : turnPolar (t, 0) = 0 := by
  rw [turnPolar_smul, zero_smul]

/-- The edge of the union of the discs: outside the ball of radius `κ` it is one of the circles,
the two being apart there, and it is beyond the small disc on every ray. -/
theorem exists_radius_discSlide {R L η ρ τ : ℝ} (hR : 0 < R) (hRL : R < L) (hη : 0 < η)
    (hηL : R + η ≤ L) (hηR : 2 * L ^ 2 * η < R ^ 3) (hρ : L - (R + η) < ρ) (hρ' : ρ < L - R)
    (hτ : τ = (L - ρ + (R + η)) / 2) :
    R < τ ∧ τ < R + η ∧ L - τ < ρ ∧ η < √((R + η) ^ 2 - R ^ 2) ∧
      closedBall (turnPolar (0, L)) ρ ∩ closedBall 0 (R + η) ⊆
        ball (turnPolar (0, τ)) √((R + η) ^ 2 - R ^ 2) ∧
      ∃ r : ℝ → ℝ, ContDiff ℝ ∞ r ∧ Periodic r 1 ∧
        (∀ t, rayRadius (turnPolar (0, L)) (turnPolar (0, τ)) ρ t ≤ r t ∧
          r t ≤ max (rayRadius (turnPolar (0, 0)) (turnPolar (0, τ)) (R + η) t)
            (rayRadius (turnPolar (0, L)) (turnPolar (0, τ)) ρ t)) ∧
        (∀ t, √((R + η) ^ 2 - R ^ 2) < r t →
          rayRadius (turnPolar (0, 0)) (turnPolar (0, τ)) (R + η) t ≠
            rayRadius (turnPolar (0, L)) (turnPolar (0, τ)) ρ t) ∧
        (∀ t, √((R + η) ^ 2 - R ^ 2) ≤
            max (rayRadius (turnPolar (0, 0)) (turnPolar (0, τ)) (R + η) t)
              (rayRadius (turnPolar (0, L)) (turnPolar (0, τ)) ρ t) →
          r t = max (rayRadius (turnPolar (0, 0)) (turnPolar (0, τ)) (R + η) t)
            (rayRadius (turnPolar (0, L)) (turnPolar (0, τ)) ρ t)) ∧
        ∀ t s, 0 ≤ s → ‖turnPolar (0, τ) + turnPolar (t, s)‖ ≤ R → s < r t := by
  set κ := √((R + η) ^ 2 - R ^ 2) with hκdef
  set z := turnPolar (0, τ) with hzdef
  set o := turnPolar (0, L) with hodef
  have hτR : R < τ := by rw [hτ]; linarith
  have hτR' : τ < R + η := by rw [hτ]; linarith
  have hτρ : L - τ < ρ := by rw [hτ]; linarith
  have hκ2 : κ ^ 2 = (R + η) ^ 2 - R ^ 2 := Real.sq_sqrt (by nlinarith)
  have hκ0 : 0 ≤ κ := Real.sqrt_nonneg _
  have hL : 0 < L := hR.trans hRL
  have hτL : τ < L := hτR'.trans_le hηL
  -- the margin
  have hmargin : η < κ * (R / (2 * L)) := by
    rw [← div_lt_iff₀ (by positivity : (0 : ℝ) < R / (2 * L)), div_div_eq_mul_div]
    refine lt_of_pow_lt_pow_left₀ 2 hκ0 ?_
    rw [hκ2, div_pow, div_lt_iff₀ (by positivity)]
    nlinarith [sq_nonneg η, mul_pos hR hη]
  have hfrac : R / (2 * L) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  have hηκ : η < κ := hmargin.trans_le (mul_le_of_le_one_right hκ0 hfrac)
  have hzo : ‖o - z‖ < ρ := by
    rwa [hzdef, hodef, turnPolar_sub_turnPolar, norm_turnPolar, abs_of_pos (sub_pos.2 hτL)]
  have hz0 : ‖turnPolar (0, 0) - z‖ < R + η := by
    rwa [hzdef, turnPolar_sub_turnPolar, norm_turnPolar, zero_sub, abs_neg,
      abs_of_pos (hR.trans hτR)]
  have hlens : closedBall o ρ ∩ closedBall 0 (R + η) ⊆ ball z κ := by
    rintro x ⟨hx₁, hx₂⟩
    rw [mem_closedBall_iff_norm, hodef] at hx₁
    rw [mem_closedBall_zero_iff] at hx₂
    have hv : ‖turnPolar ((0 : ℝ), (1 : ℝ))‖ = 1 := by simp [norm_turnPolar]
    have h := norm_sub_sq_le_of_mem_lens (q := 0) hv hR.le hRL.le hL (R' := R + η) hρ'.le
      (x := x) (by rwa [zero_add, ← turnPolar_smul]) (by rwa [sub_zero])
    rw [zero_add, ← turnPolar_smul, ← hκ2] at h
    have hb : ‖x - turnPolar (0, R)‖ ≤ κ * (1 - R / (2 * L)) := by
      refine pow_le_pow_iff_left₀ (norm_nonneg _) (by nlinarith) two_ne_zero |>.1 (h.trans ?_)
      have : 1 - R / L ≤ (1 - R / (2 * L)) ^ 2 := by
        rw [show R / L = 2 * (R / (2 * L)) by field_simp]
        nlinarith [sq_nonneg (R / (2 * L))]
      rw [mul_pow, mul_comm (κ ^ 2)]
      exact mul_le_mul_of_nonneg_right this (sq_nonneg κ)
    have hpz : ‖turnPolar (0, R) - z‖ < η := by
      rw [hzdef, turnPolar_sub_turnPolar, norm_turnPolar, abs_sub_comm,
        abs_of_pos (sub_pos.2 hτR)]
      linarith
    rw [mem_ball_iff_norm]
    calc ‖x - z‖ ≤ ‖x - turnPolar (0, R)‖ + ‖turnPolar (0, R) - z‖ :=
          norm_sub_le_norm_sub_add_norm_sub ..
      _ < κ := by nlinarith
  refine ⟨hτR, hτR', hτρ, hηκ, hlens, ?_⟩
  obtain ⟨r, hr, hrp, hr₁, hr₂⟩ := exists_radius_discUnion (κ := κ) hz0 hzo
    (by rw [turnPolar_zero_right, inter_comm]; exact hlens)
  refine ⟨r, hr, hrp, hr₁, fun t ht heq => ?_, hr₂, fun t s hs hsR => ?_⟩
  · have hmem := hlens (a := starPoint z (rayRadius o z ρ) t)
      ⟨mem_closedBall_iff_norm.2 (norm_starPoint_rayRadius_sub hzo t).le, by
        rw [mem_closedBall_iff_norm, ← turnPolar_zero_right 0, starPoint, ← heq]
        exact (norm_starPoint_rayRadius_sub hz0 t).le⟩
    rw [mem_ball_iff_norm, starPoint, add_sub_cancel_left, norm_turnPolar,
      abs_of_pos (rayRadius_pos hzo t)] at hmem
    have := (hr₁ t).2
    rw [heq, max_self] at this
    linarith
  · set r₁ := rayRadius (turnPolar (0, 0)) z (R + η) t with hr1
    set a := ⟪turnPolar (0, 0) - z, turnPolar (t, 1)⟫ with ha
    have hsq : ‖z + turnPolar (t, s)‖ ^ 2 = s ^ 2 - 2 * a * s + τ ^ 2 := by
      rw [ha, turnPolar_zero_right, zero_sub, inner_neg_left, norm_add_sq_real, turnPolar_smul t s,
        real_inner_smul_right, norm_smul, norm_turnPolar, hzdef, norm_turnPolar, sq_abs, abs_one,
        mul_one, Real.norm_eq_abs, sq_abs]
      ring
    have hle : ‖z + turnPolar (t, s)‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hsR 2
    have ha2 : τ ^ 2 - R ^ 2 ≤ a ^ 2 := by nlinarith [sq_nonneg (s - a)]
    have ha0 : 0 < a := by
      by_contra h
      nlinarith [mul_nonneg hs (neg_nonneg.2 (not_lt.1 h)), sq_nonneg s]
    have hκr : κ < r₁ := by
      have hnorm : ‖turnPolar (0, 0) - z‖ ^ 2 = τ ^ 2 := by
        rw [hzdef, turnPolar_sub_turnPolar, norm_turnPolar, sq_abs, zero_sub, neg_sq]
      rw [hr1, rayRadius, ← ha, hnorm, hκdef]
      exact (Real.sqrt_le_sqrt (by linarith)).trans_lt (lt_add_of_pos_left _ ha0)
    have hs₁ : s < r₁ := (norm_add_turnPolar_sub_lt_iff hz0 hs).1 (by
      rw [turnPolar_zero_right, sub_zero]; linarith)
    rw [hr₂ t (hκr.le.trans (le_max_left _ _))]
    exact hs₁.trans_le (le_max_left _ _)

end Canon

end
