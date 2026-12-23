/-
The two bands of the `∞`-smoothing are strands with a good plan of the cells of the curl.
-/
import Canon.Lemmas.Skein.ChebyshevFrobenius.ArcQuadrant
import Canon.Lemmas.Skein.ChebyshevFrobenius.CellPlan
import Canon.Lemmas.Skein.ChebyshevFrobenius.CurlArcSets
import Canon.Lemmas.Skein.ChebyshevFrobenius.CurlPlan
import Canon.Lemmas.Skein.ChebyshevFrobenius.PlanDet

/-!
# The two bands of the `∞`-smoothing are strands of the cells of the curl

Inside the cube the `∞`-smoothing of the standard crossing consists of two bands around
rounded corners: with the clock of the cells of the curl of the corner model
(`Canon.Lemmas.Skein.ChebyshevFrobenius.CurlModel`) they are the strips `Skein.KCF.curlArcOne`
(south-west) and `Skein.KCF.curlArcTwo` (north-east).  The file
`Canon.Lemmas.Skein.ChebyshevFrobenius.CurlArcSets` describes them as sets.  This file shows that
each of them is a strand with a good plan of its cell, in the sense of
`Skein.KCF.IsPlanStrand`: along the core of a band the velocity is `a v + b v'` with
`a ≤ 0 ≤ b` and `a < b`, where `v` and `v'` are the directions of the two arms of its corner, so
the core never runs backwards along the levels of the cell, which are rounded corners around
the same corner.

## Main results

* `Skein.KCF.isPlanStrand_curlArcOne`, `Skein.KCF.isPlanStrand_curlArcTwo`: the two bands are
  strands with a good plan of the two cells.
-/

open scoped Manifold ContDiff Topology
open Set SmoothReparam

noncomputable section

namespace Skein.KCF

open Skein.KauffmanSphere

/-! ### The strip of a smoothing with a clock -/

/-- The clock of the two arcs runs forward. -/
theorem deriv_arcClock_pos (t : ℝ) : 0 < deriv (cornerClock (1 / 20) (11 / 4)) t :=
  lt_of_lt_of_le (by norm_num) (le_deriv_cornerClock (by norm_num) t)

/-- The velocity of the core of the strip of a smoothing, run through with a clock of positive
speed, is `a v + b v'` with `a ≤ 0 ≤ b` and `a < b`. -/
theorem smoothingStrip_clock_vel_quadrant (v v' : ℝ × ℝ) {c : ℝ → ℝ} {t : ℝ}
    (hc : DifferentiableAt ℝ c t) (hpos : 0 < deriv c t) :
    ∃ a b : ℝ, a ≤ 0 ∧ 0 ≤ b ∧ a < b ∧
      deriv (fun τ => smoothingStrip v v' (c τ, 0) 0) t = a * v.1 + b * v'.1 ∧
      deriv (fun τ => smoothingStrip v v' (c τ, 0) 1) t = a * v.2 + b * v'.2 := by
  obtain ⟨a, b, ha, hb, hab, h0, h1⟩ := smoothingStrip_vel_quadrant v v' (c t)
  have hQ : DifferentiableAt ℝ (smoothingStrip v v') (c t, 0) :=
    (contDiff_smoothingStrip v v').differentiable (by simp) _
  refine ⟨deriv c t * a, deriv c t * b, mul_nonpos_of_nonneg_of_nonpos hpos.le ha,
    mul_nonneg hpos.le hb, mul_lt_mul_of_pos_left hab hpos, ?_, ?_⟩
  · rw [deriv_core_comp_clock hQ hc 0, h0]
    ring
  · rw [deriv_core_comp_clock hQ hc 1, h1]
    ring

/-- Along the core of the strip of a smoothing, run through with a clock of positive speed, the
plan of the transverse derivative is on the left of the velocity. -/
theorem smoothingStrip_clock_left {d d' : Fin 4} (h : d' = d + 1 ∨ d' = d + 3) {c : ℝ → ℝ}
    {t : ℝ} (hc : DifferentiableAt ℝ c t) (hpos : 0 < deriv c t) :
    0 < deriv (fun τ => smoothingStrip (axis d) (axis d') (c τ, 0) 0) t *
        fderiv ℝ (fun q : ℝ × ℝ => smoothingStrip (axis d) (axis d') (c q.1, q.2)) (t, 0)
          (0, 1) 1 -
      deriv (fun τ => smoothingStrip (axis d) (axis d') (c τ, 0) 1) t *
        fderiv ℝ (fun q : ℝ × ℝ => smoothingStrip (axis d) (axis d') (c q.1, q.2)) (t, 0)
          (0, 1) 0 := by
  have hQ : DifferentiableAt ℝ (smoothingStrip (axis d) (axis d')) (c t, 0) :=
    (contDiff_smoothingStrip _ _).differentiable (by simp) _
  rw [deriv_core_comp_clock hQ hc 0, deriv_core_comp_clock hQ hc 1,
    fderiv_transverse_comp_clock hQ hc]
  have h1 := smoothingStrip_plan_det_pos h (c t)
  have h2 := mul_pos hpos h1
  linarith

/-! ### The two arcs -/

/-- The first arc is smooth. -/
theorem contDiff_curlArcOne : ContDiff ℝ ∞ curlArcOne :=
  (contDiff_smoothingStrip _ _).comp
    (((contDiff_cornerClock _ _).comp contDiff_fst).prodMk contDiff_snd)

/-- The second arc is smooth. -/
theorem contDiff_curlArcTwo : ContDiff ℝ ∞ curlArcTwo :=
  (contDiff_smoothingStrip _ _).comp
    (((contDiff_cornerClock _ _).comp contDiff_fst).prodMk contDiff_snd)

/-- The south-western band of the `∞`-smoothing is a strand with a good plan in the first
cell. -/
theorem isPlanStrand_curlArcOne : IsPlanStrand curlPlanOne curlHeight curlArcOne (1 / 25) where
  pos := by norm_num
  contDiff := contDiff_curlArcOne
  flat t s h2 _ hs := by
    rcases le_abs.1 h2 with h | h
    · rw [curlArcOne_of_ge h (by linarith), curlCellOne_of_ge h (by linarith)]
    · have h' : t ≤ -2 := by linarith
      rw [curlArcOne_of_le h' (by linarith), curlCellOne_of_le h' (by linarith)]
  mem t ht s hs := curlArcOne_mem ht hs
  inj t _ t' _ s hs s' hs' he := by
    obtain ⟨h1, h2⟩ := smoothingStrip_inj (d := 2) (d' := 3) (Or.inl rfl) (abs_le.2 hs)
      (abs_le.2 hs') he
    exact ⟨(strictMono_cornerClock (by norm_num) (by norm_num)).injective h1, h2⟩
  injective_fderiv t _ s hs :=
    injective_fderiv_clock ((contDiff_smoothingStrip _ _).differentiable (by simp) _)
      ((contDiff_cornerClock _ _).differentiable (by simp) _) (deriv_arcClock_pos t).ne'
      (injective_fderiv_smoothingStrip (d := 2) (d' := 3) (Or.inl rfl) (abs_le.2 hs))
  vel t ht q hq := by
    have hmem := curlArcOne_mem (t := t) (s := 0) ⟨by linarith [ht.1], by linarith [ht.2]⟩
      ⟨by norm_num, by norm_num⟩
    obtain ⟨μ, ν, σ, τ, hμ, hν, hσ, hτ, -, -, -, -, hX, hY⟩ :=
      curlPlanOne_fderiv (abs_snd_le_of_curlPlanOne_eq hmem hq).2
    obtain ⟨a, b, ha, hb, hab, h0, h1⟩ := smoothingStrip_clock_vel_quadrant (axis 2) (axis 3)
      ((contDiff_cornerClock (1 / 20) (11 / 4)).differentiable (by simp) t)
      (deriv_arcClock_pos t)
    have e0 : deriv (fun τ => curlArcOne (τ, 0) 0) t = -a := by
      rw [show (fun τ => curlArcOne (τ, 0) 0) = fun τ => smoothingStrip (axis 2) (axis 3)
        (cornerClock (1 / 20) (11 / 4) τ, 0) 0 from rfl, h0]
      simp [axis]
    have e1 : deriv (fun τ => curlArcOne (τ, 0) 1) t = -b := by
      rw [show (fun τ => curlArcOne (τ, 0) 1) = fun τ => smoothingStrip (axis 2) (axis 3)
        (cornerClock (1 / 20) (11 / 4) τ, 0) 1 from rfl, h1]
      simp [axis]
    rw [e0, e1, hX, hY]
    obtain ⟨hσ1, hσ2⟩ := abs_le.1 hσ
    obtain ⟨hτ1, hτ2⟩ := abs_le.1 hτ
    have hα : 0 ≤ 2 - (1 + σ) * τ := by nlinarith
    have hβ : 0 ≤ 2 + (1 - σ) * τ := by nlinarith
    by_cases hU : 0 < -a * (ν * (2 - (1 + σ) * τ)) - -b * (ν * (2 + (1 - σ) * τ))
    · exact Or.inl hU
    · right
      have h3 : 0 ≤ -a * (2 - (1 + σ) * τ) := mul_nonneg (by linarith) hα
      have h4 : 0 ≤ b * (2 + (1 - σ) * τ) := mul_nonneg hb hβ
      have h5 : -a * (ν * (2 - (1 + σ) * τ)) - -b * (ν * (2 + (1 - σ) * τ)) =
          ν * (-a * (2 - (1 + σ) * τ) + b * (2 + (1 - σ) * τ)) := by ring
      rw [h5] at hU
      have h6 : -a * (2 - (1 + σ) * τ) + b * (2 + (1 - σ) * τ) ≤ 0 := by
        by_contra hcon
        exact hU (mul_pos hν (not_le.1 hcon))
      have h7 : -a * (2 - (1 + σ) * τ) = 0 := by linarith
      have h8 : b * (2 + (1 - σ) * τ) = 0 := by linarith
      show μ * (1 - σ) * -b - -(μ * (1 + σ)) * -a ≠ 0
      rcases lt_or_eq_of_le ha with ha' | ha'
      · -- `a < 0`: the level turns with the arm
        have h9 : 2 - (1 + σ) * τ = 0 := by
          rcases mul_eq_zero.1 h7 with h | h
          · linarith
          · exact h
        have hσe : σ = 1 := by nlinarith
        have hτe : τ = 1 := by nlinarith
        rw [hσe]
        have : μ * (1 - 1) * -b - -(μ * (1 + 1)) * -a = -(2 * μ * a) := by ring
        rw [this]
        have h10 : 2 * μ * a < 0 := mul_neg_of_pos_of_neg (by linarith) ha'
        linarith
      · have hb' : 0 < b := by linarith
        have h9 : 2 + (1 - σ) * τ = 0 := by
          rcases mul_eq_zero.1 h8 with h | h
          · linarith
          · exact h
        have hσe : σ = -1 := by nlinarith
        rw [hσe, ha']
        have : μ * (1 - -1) * -b - -(μ * (1 + -1)) * -0 = -(2 * μ * b) := by ring
        rw [this]
        have h10 : 0 < 2 * μ * b := by positivity
        linarith
  left t _ :=
    smoothingStrip_clock_left (d := 2) (d' := 3) (Or.inl rfl)
      ((contDiff_cornerClock (1 / 20) (11 / 4)).differentiable (by simp) t)
      (deriv_arcClock_pos t)
  plan_inj t₁ _ t₂ _ h0 h1 :=
    (strictMono_cornerClock (by norm_num) (by norm_num)).injective
      (smoothingStrip_core_plan_inj (d := 2) (d' := 3) (Or.inl rfl) h0 h1)

/-- The north-eastern band of the `∞`-smoothing is a strand with a good plan in the second
cell. -/
theorem isPlanStrand_curlArcTwo : IsPlanStrand curlPlanTwo curlHeight curlArcTwo (1 / 25) where
  pos := by norm_num
  contDiff := contDiff_curlArcTwo
  flat t s h2 _ hs := by
    rcases le_abs.1 h2 with h | h
    · rw [curlArcTwo_of_ge h (by linarith), curlCellTwo_of_ge h (by linarith)]
    · have h' : t ≤ -2 := by linarith
      rw [curlArcTwo_of_le h' (by linarith), curlCellTwo_of_le h' (by linarith)]
  mem t ht s hs := curlArcTwo_mem ht hs
  inj t _ t' _ s hs s' hs' he := by
    obtain ⟨h1, h2⟩ := smoothingStrip_inj (d := 0) (d' := 1) (Or.inl rfl) (abs_le.2 hs)
      (abs_le.2 hs') he
    exact ⟨(strictMono_cornerClock (by norm_num) (by norm_num)).injective h1, h2⟩
  injective_fderiv t _ s hs :=
    injective_fderiv_clock ((contDiff_smoothingStrip _ _).differentiable (by simp) _)
      ((contDiff_cornerClock _ _).differentiable (by simp) _) (deriv_arcClock_pos t).ne'
      (injective_fderiv_smoothingStrip (d := 0) (d' := 1) (Or.inl rfl) (abs_le.2 hs))
  vel t ht q hq := by
    have hmem := curlArcTwo_mem (t := t) (s := 0) ⟨by linarith [ht.1], by linarith [ht.2]⟩
      ⟨by norm_num, by norm_num⟩
    obtain ⟨μ, ν, σ, τ, hμ, hν, hσ, hτ, -, -, -, -, hX, hY⟩ :=
      curlPlanTwo_fderiv (abs_snd_le_of_curlPlanTwo_eq hmem hq).2
    obtain ⟨a, b, ha, hb, hab, h0, h1⟩ := smoothingStrip_clock_vel_quadrant (axis 0) (axis 1)
      ((contDiff_cornerClock (1 / 20) (11 / 4)).differentiable (by simp) t)
      (deriv_arcClock_pos t)
    have e0 : deriv (fun τ => curlArcTwo (τ, 0) 0) t = a := by
      rw [show (fun τ => curlArcTwo (τ, 0) 0) = fun τ => smoothingStrip (axis 0) (axis 1)
        (cornerClock (1 / 20) (11 / 4) τ, 0) 0 from rfl, h0]
      simp [axis]
    have e1 : deriv (fun τ => curlArcTwo (τ, 0) 1) t = b := by
      rw [show (fun τ => curlArcTwo (τ, 0) 1) = fun τ => smoothingStrip (axis 0) (axis 1)
        (cornerClock (1 / 20) (11 / 4) τ, 0) 1 from rfl, h1]
      simp [axis]
    rw [e0, e1, hX, hY]
    obtain ⟨hσ1, hσ2⟩ := abs_le.1 hσ
    obtain ⟨hτ1, hτ2⟩ := abs_le.1 hτ
    have hα : 0 ≤ 2 - (1 + σ) * τ := by nlinarith
    have hβ : 0 ≤ 2 + (1 - σ) * τ := by nlinarith
    by_cases hU : 0 < a * -(ν * (2 - (1 + σ) * τ)) - b * -(ν * (2 + (1 - σ) * τ))
    · exact Or.inl hU
    · right
      have h3 : 0 ≤ -a * (2 - (1 + σ) * τ) := mul_nonneg (by linarith) hα
      have h4 : 0 ≤ b * (2 + (1 - σ) * τ) := mul_nonneg hb hβ
      have h5 : a * -(ν * (2 - (1 + σ) * τ)) - b * -(ν * (2 + (1 - σ) * τ)) =
          ν * (-a * (2 - (1 + σ) * τ) + b * (2 + (1 - σ) * τ)) := by ring
      rw [h5] at hU
      have h6 : -a * (2 - (1 + σ) * τ) + b * (2 + (1 - σ) * τ) ≤ 0 := by
        by_contra hcon
        exact hU (mul_pos hν (not_le.1 hcon))
      have h7 : -a * (2 - (1 + σ) * τ) = 0 := by linarith
      have h8 : b * (2 + (1 - σ) * τ) = 0 := by linarith
      show μ * (σ - 1) * b - μ * (σ + 1) * a ≠ 0
      rcases lt_or_eq_of_le ha with ha' | ha'
      · have h9 : 2 - (1 + σ) * τ = 0 := by
          rcases mul_eq_zero.1 h7 with h | h
          · linarith
          · exact h
        have hσe : σ = 1 := by nlinarith
        rw [hσe]
        have : μ * (1 - 1) * b - μ * (1 + 1) * a = -(2 * μ * a) := by ring
        rw [this]
        have h10 : 2 * μ * a < 0 := mul_neg_of_pos_of_neg (by linarith) ha'
        linarith
      · have hb' : 0 < b := by linarith
        have h9 : 2 + (1 - σ) * τ = 0 := by
          rcases mul_eq_zero.1 h8 with h | h
          · linarith
          · exact h
        have hσe : σ = -1 := by nlinarith
        rw [hσe, ha']
        have : μ * (-1 - 1) * b - μ * (-1 + 1) * 0 = -(2 * μ * b) := by ring
        rw [this]
        have h10 : 0 < 2 * μ * b := by positivity
        linarith
  left t _ :=
    smoothingStrip_clock_left (d := 0) (d' := 1) (Or.inl rfl)
      ((contDiff_cornerClock (1 / 20) (11 / 4)).differentiable (by simp) t)
      (deriv_arcClock_pos t)
  plan_inj t₁ _ t₂ _ h0 h1 :=
    (strictMono_cornerClock (by norm_num) (by norm_num)).injective
      (smoothingStrip_core_plan_inj (d := 0) (d' := 1) (Or.inl rfl) h0 h1)

end Skein.KCF
