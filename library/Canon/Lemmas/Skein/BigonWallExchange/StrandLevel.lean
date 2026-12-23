/-
The level of a strand of the collar of a strand parametrisation, near the wall.
-/
import Canon.Lemmas.Skein.BigonWallExchange.ChartEstimates
import Canon.Lemmas.Skein.BigonCollarProfile

/-!
# The level of a strand of a collar near the wall

A chart `ψ` of the strip at a wall and a line `x₁ = b` of it.

## Main results

* `Skein.Bigon.contDiff_chart_comp_halfPlanePt`: the two coordinates of the chart along a smooth
  curve of the closed half-plane are smooth.
* `Skein.Bigon.exists_depth_forall_deriv_strandLevel`: the level of a strand of a collar moves
  away from the wall at a nonzero rate, as long as the strand is near the wall.
* `Skein.Bigon.exists_depth_forall_chartLevel_le`: near the wall the level moves away from the
  wall with the depth.
* `Skein.Bigon.exists_depth_forall_level_lt`: the far points of a line of the chart are farther
  from the wall than its points near the wall.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein.Bigon

variable {ψ : EuclideanHalfSpace 2 → Icc (0 : ℝ) 1 × ℝ}

/-- The coordinates of a chart of the strip at a wall along a smooth curve `τ ↦ (κ τ, b)` of the
closed half-plane are smooth functions of `τ`. -/
theorem contDiff_chart_comp_halfPlanePt (hψ : IsOrientedHalfDisc orientation ψ) {κ : ℝ → ℝ}
    (hκ : ContDiff ℝ ∞ κ) (hκ0 : ∀ τ, 0 ≤ κ τ) (b : ℝ) :
    ContDiff ℝ ∞ (fun τ => ((ψ (halfPlanePt (κ τ) b)).1 : ℝ)) ∧
      ContDiff ℝ ∞ (fun τ => (ψ (halfPlanePt (κ τ) b)).2) := by
  have hc : ContDiff ℝ ∞ fun τ => ((κ τ, b) : ℝ × ℝ) := hκ.prodMk contDiff_const
  exact ⟨(contDiffOn_chartLevel_halfPlane hψ.1).comp_contDiff hc hκ0,
    (contDiffOn_chartSecond_halfPlane hψ.1).comp_contDiff hc hκ0⟩

/-- The level of a strand of a collar is strictly monotone near the wall: there is a depth `ρ₁`
such that, for every width `δ` and speed `μ`, the level of the collar of the line `x₁ = b` of
the chart, at the distance `τ ≤ 3/4` from the end, moves away from the wall at a nonzero rate as
long as the depth `μ * collarParam δ 1 τ` is at most `ρ₁`. -/
theorem exists_depth_forall_deriv_strandLevel (hψ : IsOrientedHalfDisc orientation ψ) {b : ℝ}
    (hb : |b| ≤ 1) :
    ∃ ρ₁ : ℝ, 0 < ρ₁ ∧ ρ₁ ≤ 1 / 2 ∧ ∀ δ ∈ Ioc (0 : ℝ) 1, ∀ μ : ℝ, 0 < μ →
      ∀ τ ∈ Icc (0 : ℝ) (3 / 4), μ * collarParam δ 1 τ ≤ ρ₁ →
        0 < (1 - 2 * ((ψ 0).1 : ℝ)) * deriv (fun τ =>
          (((ψ (halfPlanePt (μ * collarParam δ 1 τ) b)).1 : ℝ) -
            (1 - 2 * ((ψ 0).1 : ℝ)) * collarShift τ + 1) / 3) τ := by
  obtain ⟨ρ₀, hρ₀, hρ₀', -, -, h3⟩ := exists_chart_estimates hψ
  refine ⟨ρ₀, hρ₀, hρ₀', fun δ hδ μ hμ τ hτ hdepth => ?_⟩
  have hw : (1 - 2 * ((ψ 0).1 : ℝ)) * (1 - 2 * ((ψ 0).1 : ℝ)) = 1 := by
    have h0 : ψ 0 ∈ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ) := (hψ.2.2.2 0).2 rfl
    rcases (mem_boundary_strip_iff _).1 h0 with h | h <;> rw [h] <;> norm_num
  set w : ℝ := 1 - 2 * ((ψ 0).1 : ℝ) with hwdef
  have hp : ∀ t, collarParam δ 1 t = δ * collarStep t + (1 - δ) * collarCore t := fun t => by
    rw [collarParam_of_half_le δ (by norm_num),
      Real.smoothTransition.one_of_one_le (by norm_num)]
    ring
  have hp0 : ∀ t, 0 ≤ μ * collarParam δ 1 t := fun t => by
    rw [hp]
    exact mul_nonneg hμ.le (add_nonneg (mul_nonneg hδ.1.le (collarStep_mem t).1)
      (mul_nonneg (sub_nonneg.2 hδ.2) (collarCore_mem t).1))
  have hpc : ContDiff ℝ ∞ (fun t => μ * collarParam δ 1 t) :=
    contDiff_const.mul (contDiff_collarParam.comp
      (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id)))
  set F : ℝ → ℝ := fun t => ((ψ (halfPlanePt (μ * collarParam δ 1 t) b)).1 : ℝ) with hF
  have hFd : DifferentiableAt ℝ F τ :=
    ((contDiff_chart_comp_halfPlanePt hψ hpc hp0 b).1.differentiable (by simp)) τ
  have hSd : HasDerivAt collarShift (deriv collarShift τ) τ :=
    (hasDerivAt_collarShift τ).differentiableAt.hasDerivAt
  have hL : HasDerivAt (fun t => (F t - w * collarShift t + 1) / 3)
      ((deriv F τ - w * deriv collarShift τ) / 3) τ :=
    ((hFd.hasDerivAt.sub (hSd.const_mul w)).add_const 1).div_const 3
  rw [hL.deriv]
  have key : w * ((deriv F τ - w * deriv collarShift τ) / 3) =
      (w * deriv F τ - deriv collarShift τ) / 3 := by
    have : w * (w * deriv collarShift τ) = deriv collarShift τ := by
      rw [← mul_assoc, hw, one_mul]
    linear_combination (-1 / 3 : ℝ) * this
  rw [key]
  rcases le_or_gt τ (1 / 8) with h8 | h8
  · have hF0 : deriv F τ = 0 := by
      have h1 : HasDerivWithinAt F (deriv F τ) (Iic τ) τ := hFd.hasDerivAt.hasDerivWithinAt
      have h2 : HasDerivWithinAt F 0 (Iic τ) τ := by
        refine (hasDerivWithinAt_const τ (Iic τ) (F τ)).congr (fun s hs => ?_) rfl
        simp only [hF]
        rw [collarParam_time_one_of_le δ (le_trans hs h8), collarParam_time_one_of_le δ h8]
      exact (uniqueDiffOn_Iic τ τ self_mem_Iic).eq_deriv _ h1 h2
    rw [hF0, mul_zero, zero_sub]
    have := deriv_collarShift_neg (show τ < 1 / 4 by linarith)
    linarith
  · have hS : deriv collarShift τ ≤ 0 := by
      rcases lt_or_ge τ (1 / 4) with h | h
      · exact (deriv_collarShift_neg h).le
      · exact (deriv_collarShift_of_ge h).le
    have hτ' : τ ∈ Ioo (1 / 8 : ℝ) (7 / 8) := ⟨h8, by linarith [hτ.2]⟩
    have hpτ : 0 < collarParam δ 1 τ := by
      rw [hp]
      have hs : 0 < collarStep τ := Real.smoothTransition.pos_of_pos (by linarith)
      exact add_pos_of_pos_of_nonneg (mul_pos hδ.1 hs)
        (mul_nonneg (sub_nonneg.2 hδ.2) (collarCore_mem τ).1)
    have hξ : ((μ * collarParam δ 1 τ, b) : ℝ × ℝ) ∈ Ioc (0 : ℝ) ρ₀ ×ˢ Icc (-1 : ℝ) 1 :=
      ⟨⟨mul_pos hμ hpτ, hdepth⟩, abs_le.1 hb⟩
    have hpos := h3 _ hξ
    have hcl : DifferentiableAt ℝ (chartLevel ψ) (μ * collarParam δ 1 τ, b) :=
      ((contDiffOn_chartLevel hψ).differentiableOn (by simp)).differentiableAt
        ((isOpen_lt continuous_const continuous_fst).mem_nhds (mul_pos hμ hpτ))
    have hcurve : HasDerivAt (fun t => ((μ * collarParam δ 1 t, b) : ℝ × ℝ))
        (μ * deriv (collarParam δ 1) τ, 0) τ :=
      (((hasDerivAt_collarParam δ 1 τ).differentiableAt.hasDerivAt).const_mul μ).prodMk
        (hasDerivAt_const τ b)
    have hcomp : HasDerivAt F (fderiv ℝ (chartLevel ψ) (μ * collarParam δ 1 τ, b)
        (μ * deriv (collarParam δ 1) τ, 0)) τ := by
      have h := hcl.hasFDerivAt.comp_hasDerivAt τ hcurve
      exact h
    have hlin : fderiv ℝ (chartLevel ψ) (μ * collarParam δ 1 τ, b)
        (μ * deriv (collarParam δ 1) τ, 0) = (μ * deriv (collarParam δ 1) τ) *
          fderiv ℝ (chartLevel ψ) (μ * collarParam δ 1 τ, b) (1, 0) := by
      have : ((μ * deriv (collarParam δ 1) τ, 0) : ℝ × ℝ) =
          (μ * deriv (collarParam δ 1) τ) • ((1, 0) : ℝ × ℝ) := by simp
      rw [this, map_smul, smul_eq_mul]
    rw [hcomp.deriv, hlin]
    have hp' := deriv_collarParam_pos_of_mem hδ 1 hτ'
    have := mul_pos (mul_pos hμ hp') hpos
    have e : w * (μ * deriv (collarParam δ 1) τ *
        fderiv ℝ (chartLevel ψ) (μ * collarParam δ 1 τ, b) (1, 0)) =
        μ * deriv (collarParam δ 1) τ *
          (w * fderiv ℝ (chartLevel ψ) (μ * collarParam δ 1 τ, b) (1, 0)) := by ring
    rw [e]
    linarith

/-- Near the wall the level of a chart of the strip moves away from the wall with the depth on
every line `x₁ = b`, `|b| ≤ 1`: there is a depth `ρ₀` up to which the level does not increase
with the depth at the right wall, and does not decrease at the left wall. -/
theorem exists_depth_forall_chartLevel_le (hψ : IsOrientedHalfDisc orientation ψ) :
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ρ₀ ≤ 1 / 2 ∧ ∀ b ∈ Icc (-1 : ℝ) 1, ∀ d ∈ Icc (0 : ℝ) ρ₀,
      ∀ d' ∈ Icc (0 : ℝ) ρ₀, d ≤ d' →
        (1 - 2 * ((ψ 0).1 : ℝ)) * ((ψ (halfPlanePt d b)).1 : ℝ) ≤
          (1 - 2 * ((ψ 0).1 : ℝ)) * ((ψ (halfPlanePt d' b)).1 : ℝ) := by
  obtain ⟨ρ₀, hρ₀, hρ₀', -, -, h3⟩ := exists_chart_estimates hψ
  refine ⟨ρ₀, hρ₀, hρ₀', fun b hb d hd d' hd' hdd' => ?_⟩
  have hder : ∀ x ∈ Ioo (0 : ℝ) ρ₀, HasDerivAt
      (fun x => (1 - 2 * ((ψ 0).1 : ℝ)) * ((ψ (halfPlanePt x b)).1 : ℝ))
      ((1 - 2 * ((ψ 0).1 : ℝ)) * fderiv ℝ (chartLevel ψ) (x, b) (1, 0)) x := by
    intro x hx
    have hcl : DifferentiableAt ℝ (chartLevel ψ) (x, b) :=
      ((contDiffOn_chartLevel hψ).differentiableOn (by simp)).differentiableAt
        ((isOpen_lt continuous_const continuous_fst).mem_nhds hx.1)
    have hcurve : HasDerivAt (fun t : ℝ => ((t, b) : ℝ × ℝ)) (1, 0) x :=
      (hasDerivAt_id' x).prodMk (hasDerivAt_const x b)
    have h := hcl.hasFDerivAt.comp_hasDerivAt x hcurve
    exact h.const_mul _
  have hcont : ContinuousOn
      (fun x => (1 - 2 * ((ψ 0).1 : ℝ)) * ((ψ (halfPlanePt x b)).1 : ℝ)) (Icc 0 ρ₀) := by
    have h1 : Continuous fun x : ℝ => halfPlanePt x b :=
      continuous_halfPlanePt.comp (continuous_id.prodMk continuous_const)
    exact (continuous_const.mul (continuous_subtype_val.comp
      (continuous_fst.comp (hψ.1.continuous.comp h1)))).continuousOn
  have hmono := monotoneOn_of_deriv_nonneg (convex_Icc 0 ρ₀) hcont
    (fun x hx =>
      (hder x (interior_Icc (a := (0 : ℝ)) ▸ hx)).differentiableAt.differentiableWithinAt)
    (fun x hx => by
      rw [interior_Icc] at hx
      rw [(hder x hx).deriv]
      exact (h3 (x, b) ⟨⟨hx.1, hx.2.le⟩, hb⟩).le)
  exact hmono hd hd' hdd'

/-- The far points of a line of a chart of the strip at a wall are far from the wall: for every
depth `ρ₁ > 0` there is a depth `ρ₂ ≤ ρ₁` such that the points of the line `x₁ = b` up to the
depth `ρ₂` are nearer to the wall than all its points of the depths of `[ρ₁, 5/2]`. -/
theorem exists_depth_forall_level_lt (hψ : IsOrientedHalfDisc orientation ψ) {b : ℝ}
    (_hb : |b| ≤ 1) {ρ₁ : ℝ} (hρ₁ : 0 < ρ₁) :
    ∃ ρ₂ : ℝ, 0 < ρ₂ ∧ ρ₂ ≤ ρ₁ ∧ ∀ x₀ ∈ Icc (0 : ℝ) ρ₂, ∀ x₀' ∈ Icc ρ₁ (5 / 2),
      |((ψ (halfPlanePt x₀ b)).1 : ℝ) - ((ψ 0).1 : ℝ)| <
        |((ψ (halfPlanePt x₀' b)).1 : ℝ) - ((ψ 0).1 : ℝ)| := by
  set g : ℝ → ℝ := fun x => |((ψ (halfPlanePt x b)).1 : ℝ) - ((ψ 0).1 : ℝ)| with hg
  have hgc : Continuous g := by
    have h1 : Continuous fun x : ℝ => halfPlanePt x b :=
      continuous_halfPlanePt.comp (continuous_id.prodMk continuous_const)
    exact ((continuous_subtype_val.comp
      (continuous_fst.comp (hψ.1.continuous.comp h1))).sub continuous_const).abs
  have hg0 : g 0 = 0 := by
    simp only [hg]
    rw [fst_halfPlanePt_eq hψ b, sub_self, abs_zero]
  have hgpos : ∀ x, 0 < x → 0 < g x := by
    intro x hx
    have h0 : ψ 0 ∈ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ) := (hψ.2.2.2 0).2 rfl
    have hx' : ψ (halfPlanePt x b) ∉ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ) := by
      rw [hψ.2.2.2, halfPlanePt_val_zero, max_eq_left hx.le]
      exact hx.ne'
    rw [mem_boundary_strip_iff] at h0 hx'
    rw [not_or] at hx'
    refine abs_pos.2 (sub_ne_zero.2 ?_)
    rcases h0 with h | h <;> rw [h]
    · exact hx'.1
    · exact hx'.2
  rcases lt_or_ge (5 / 2) ρ₁ with h52 | h52
  · exact ⟨ρ₁, hρ₁, le_rfl, fun x₀ _ x₀' hx₀' => absurd (hx₀'.1.trans hx₀'.2) (not_le.2 h52)⟩
  · obtain ⟨x', hx', hmin⟩ :=
      isCompact_Icc.exists_isMinOn (nonempty_Icc.2 h52) hgc.continuousOn
    have hm : 0 < g x' := hgpos x' (hρ₁.trans_le hx'.1)
    have hopen : IsOpen {x | g x < g x'} := isOpen_lt hgc continuous_const
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen 0 (show g 0 < g x' by rw [hg0]; exact hm)
    refine ⟨min (ε / 2) ρ₁, lt_min (half_pos hε) hρ₁, min_le_right _ _,
      fun x₀ hx₀ x₀' hx₀' => ?_⟩
    have h1 : g x₀ < g x' := hball (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hx₀.1]
      exact (hx₀.2.trans (min_le_left _ _)).trans_lt (half_lt_self hε))
    exact h1.trans_le (hmin hx₀')

end Skein.Bigon
