import Canon.Other.Proofs.Lemmas.Manifold.PlaneCurves.StarCurve

/-!
# A smooth curve round the union of two discs with a small lens

Two round discs meet in a lens inside a small ball about a point `z` of the lens. Their union is
star-shaped about `z`; outside the ball its edge is the edge of one of the discs, and inside it the
two corners are rounded.

## Main results

* `exists_radius_discUnion`: the radius function of the rounded edge;
* `norm_sub_sq_le_of_mem_lens`: the lens of two nearly touching discs is small.
-/

noncomputable section

open Set Function Metric
open scoped ContDiff RealInnerProductSpace

namespace Canon

variable {c₁ c₂ z : EuclideanSpace ℝ (Fin 2)} {ρ₁ ρ₂ κ : ℝ}

/-- When the lens of two discs lies in the ball of radius `κ` about a common interior point, there
is a radius function about the point between that of the second disc and the larger of the two,
equal to the latter wherever this is at least `κ`. -/
theorem exists_radius_discUnion (h₁ : ‖c₁ - z‖ < ρ₁) (h₂ : ‖c₂ - z‖ < ρ₂)
    (hlens : closedBall c₁ ρ₁ ∩ closedBall c₂ ρ₂ ⊆ ball z κ) :
    ∃ r : ℝ → ℝ, ContDiff ℝ ∞ r ∧ Periodic r 1 ∧
      (∀ t, rayRadius c₂ z ρ₂ t ≤ r t ∧ r t ≤ max (rayRadius c₁ z ρ₁ t) (rayRadius c₂ z ρ₂ t)) ∧
      ∀ t, κ ≤ max (rayRadius c₁ z ρ₁ t) (rayRadius c₂ z ρ₂ t) →
        r t = max (rayRadius c₁ z ρ₁ t) (rayRadius c₂ z ρ₂ t) := by
  set r₁ := rayRadius c₁ z ρ₁ with hr₁
  set r₂ := rayRadius c₂ z ρ₂ with hr₂
  have hs₁ : ContDiff ℝ ∞ r₁ := contDiff_rayRadius h₁
  have hs₂ : ContDiff ℝ ∞ r₂ := contDiff_rayRadius h₂
  -- the two functions agree only below `κ`
  have heq : ∀ t, r₁ t = r₂ t → r₁ t < κ := fun t ht => by
    have hmem : z + turnPolar (t, r₁ t) ∈ closedBall c₁ ρ₁ ∩ closedBall c₂ ρ₂ :=
      ⟨mem_closedBall_iff_norm.2 (norm_starPoint_rayRadius_sub h₁ t).le,
        mem_closedBall_iff_norm.2 (ht ▸ (norm_starPoint_rayRadius_sub h₂ t).le)⟩
    have := mem_ball_iff_norm.1 (hlens hmem)
    rwa [add_sub_cancel_left, norm_turnPolar, abs_of_pos (rayRadius_pos h₁ t)] at this
  obtain ⟨ε, hε, hεd⟩ : ∃ ε > 0, ∀ t, κ ≤ max (r₁ t) (r₂ t) → ε ≤ |r₁ t - r₂ t| := by
    set K := Icc (0 : ℝ) 1 ∩ {t | κ ≤ max (r₁ t) (r₂ t)}
    have hK : IsCompact K := isCompact_Icc.inter_right
      (isClosed_le continuous_const (hs₁.continuous.max hs₂.continuous))
    have hper : ∀ t, r₁ (Int.fract t) = r₁ t ∧ r₂ (Int.fract t) = r₂ t := fun t => by
      have h : ∀ c ρ, rayRadius c z ρ (t - ⌊t⌋) = rayRadius c z ρ t := fun c ρ => by
        simpa using Periodic.sub_int_mul_eq (periodic_rayRadius (c := c) (z := z) (ρ := ρ))
          (x := t) ⌊t⌋
      exact ⟨h c₁ ρ₁, h c₂ ρ₂⟩
    rcases K.eq_empty_or_nonempty with hK0 | hKne
    · refine ⟨1, one_pos, fun t ht => absurd (show Int.fract t ∈ K from ?_) (hK0 ▸ notMem_empty _)⟩
      exact ⟨⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩,
        by simpa [(hper t).1, (hper t).2] using ht⟩
    obtain ⟨t₀, ht₀, hmin⟩ := hK.exists_isMinOn hKne
      (f := fun t => |r₁ t - r₂ t|) (hs₁.continuous.sub hs₂.continuous).abs.continuousOn
    refine ⟨|r₁ t₀ - r₂ t₀|, abs_pos.2 (sub_ne_zero.2 fun h => ?_), fun t ht => ?_⟩
    · have := heq t₀ h
      have h' := ht₀.2
      rw [Set.mem_ofPred_eq, ← h, max_self] at h'
      linarith
    · have := hmin (a := Int.fract t) ⟨⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩,
        by simpa [(hper t).1, (hper t).2] using ht⟩
      simpa [(hper t).1, (hper t).2] using this
  refine ⟨fun t => r₂ t + (r₁ t - r₂ t) * Real.smoothTransition ((r₁ t - r₂ t) / ε),
    hs₂.add ((hs₁.sub hs₂).mul (Real.smoothTransition.contDiff.comp ((hs₁.sub hs₂).div_const ε))),
    fun t => by simp [hr₁, hr₂, periodic_rayRadius (c := c₁) (z := z) t,
      periodic_rayRadius (c := c₂) (z := z) t], fun t => ?_, fun t ht => ?_⟩
  · dsimp only
    have h01 := Real.smoothTransition.nonneg ((r₁ t - r₂ t) / ε)
    have h11 := Real.smoothTransition.le_one ((r₁ t - r₂ t) / ε)
    rcases le_total (r₁ t) (r₂ t) with h | h
    · rw [Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 h) hε.le), mul_zero, add_zero]
      exact ⟨le_rfl, le_max_right _ _⟩
    · rw [max_eq_left h]
      exact ⟨by nlinarith, by nlinarith⟩
  · dsimp only
    rcases le_total (r₁ t) (r₂ t) with h | h
    · rw [Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 h) hε.le), mul_zero, add_zero,
        max_eq_right h]
    · have h' := hεd t ht
      rw [abs_of_nonneg (sub_nonneg.2 h)] at h'
      rw [Real.smoothTransition.one_of_one_le ((one_le_div hε).2 h'), mul_one, max_eq_left h]
      ring

/-- Of two discs whose centres are `L` apart, the first of radius less than `L - R`, the lens
lies close to the point at distance `R` from the second centre towards the first. -/
theorem norm_sub_sq_le_of_mem_lens {q v x : EuclideanSpace ℝ (Fin 2)} (hv : ‖v‖ = 1)
    {L R R' ρ : ℝ} (hR : 0 ≤ R) (hRL : R ≤ L) (hL : 0 < L) (hρ : ρ ≤ L - R)
    (hx₁ : ‖x - (q + L • v)‖ ≤ ρ) (hx₂ : ‖x - q‖ ≤ R') :
    ‖x - (q + R • v)‖ ^ 2 ≤ (1 - R / L) * (R' ^ 2 - R ^ 2) := by
  have hmem : ∀ s : ℝ, ‖x - (q + s • v)‖ ^ 2 = ‖x - q‖ ^ 2 - 2 * s * ⟪x - q, v⟫ + s ^ 2 :=
    fun s => by
      rw [← sub_sub, norm_sub_sq_real, real_inner_smul_right, norm_smul, hv, Real.norm_eq_abs,
        mul_one, sq_abs]
      ring
  have h1 : ‖x - (q + L • v)‖ ^ 2 ≤ (L - R) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (hx₁.trans hρ) 2
  rw [hmem] at h1
  have h2 : ‖x - q‖ ^ 2 ≤ R' ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hx₂ 2
  have hq : 0 ≤ R / L := div_nonneg hR hL.le
  have hk : 0 ≤ 1 - R / L := by rw [sub_nonneg, div_le_one hL]; exact hRL
  have h3 : R / L * (‖x - q‖ ^ 2 + L ^ 2 - (L - R) ^ 2) ≤ R / L * (2 * L * ⟪x - q, v⟫) :=
    mul_le_mul_of_nonneg_left (by linarith) hq
  have h4 : R / L * (2 * L * ⟪x - q, v⟫) = 2 * R * ⟪x - q, v⟫ := by field_simp
  have h5 : R / L * (L ^ 2 - (L - R) ^ 2) = R * (2 * R) - R / L * R ^ 2 := by field_simp; ring
  rw [hmem]
  nlinarith [mul_le_mul_of_nonneg_left h2 hk]

end Canon

end
