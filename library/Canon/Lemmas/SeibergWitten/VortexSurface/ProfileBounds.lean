/-
Bounds for the functions of the radius that make up a radial vortex.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.ProfileDecay

/-!
# Bounds for radial vortices

A radial vortex tends to the vacuum exponentially. We collect the bounds for its size and its
connection as functions of the radius.

## Main results

* `SeibergWitten.VortexLine.IsProfile.exists_radialBounds`: the bounds.
-/

open SeibergWitten.VortexLine

noncomputable section

namespace SeibergWitten.VortexSurface

/-- Bounds for the radial vortex `z exp g` at the distance `r` from its centre. -/
structure HasRadialBounds (g : ℂ → ℝ) (C δ : ℝ) : Prop where
  pos : 0 < δ
  one_le : 1 ≤ C
  mul_exp_le (r : ℝ) (hr : 0 ≤ r) : (1 + r) * Real.exp (g r) ≤ C
  exp_neg_le (r : ℝ) (hr : 0 ≤ r) : Real.exp (-g r) ≤ C * (1 + r)
  mul_slope_le (r : ℝ) (hr : 0 ≤ r) : (1 + r) ^ 2 * |slope g r| ≤ C
  mul_one_add_le (r : ℝ) (hr : 0 ≤ r) :
    (1 + r) ^ 4 * |1 + r ^ 2 * slope g r| ≤ C * Real.exp (-(δ * r))
  one_sub_nonneg (r : ℝ) (hr : 0 ≤ r) : 0 ≤ 1 - (r * Real.exp (g r)) ^ 2
  mul_one_sub_le (r : ℝ) (hr : 0 ≤ r) :
    (1 + r) ^ 4 * (1 - (r * Real.exp (g r)) ^ 2) ≤ C * Real.exp (-(δ * r))

namespace HasRadialBounds

variable {g : ℂ → ℝ} {C δ r : ℝ} (hC : HasRadialBounds g C δ)
include hC

theorem nonneg : 0 ≤ C := zero_le_one.trans hC.one_le

variable (hr : 0 ≤ r)
include hr

theorem exp_neg_le_one : Real.exp (-(δ * r)) ≤ 1 :=
  Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hC.pos.le hr))

theorem exp_le : Real.exp (g r) ≤ C :=
  (le_mul_of_one_le_left (Real.exp_pos _).le (by linarith)).trans (hC.mul_exp_le r hr)

theorem radius_mul_exp_le : r * Real.exp (g r) ≤ C :=
  (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le).trans (hC.mul_exp_le r hr)

theorem radius_mul_slope_le : r * |slope g r| ≤ C :=
  (mul_le_mul_of_nonneg_right (by nlinarith) (abs_nonneg _)).trans (hC.mul_slope_le r hr)

theorem sq_mul_slope_le : r ^ 2 * |slope g r| ≤ C :=
  (mul_le_mul_of_nonneg_right (by nlinarith) (abs_nonneg _)).trans (hC.mul_slope_le r hr)

theorem abs_one_add_le : |1 + r ^ 2 * slope g r| ≤ C * Real.exp (-(δ * r)) :=
  (le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ (by linarith))).trans (hC.mul_one_add_le r hr)

theorem abs_one_add_le_const : |1 + r ^ 2 * slope g r| ≤ C :=
  (hC.abs_one_add_le hr).trans (mul_le_of_le_one_right hC.nonneg (hC.exp_neg_le_one hr))

theorem radius_mul_exp_neg_mul_slope_le : r * Real.exp (-g r) * |slope g r| ≤ C ^ 2 := by
  have hC0 := hC.nonneg
  have hL := abs_nonneg (slope g r)
  calc r * Real.exp (-g r) * |slope g r|
    _ ≤ r * (C * (1 + r)) * |slope g r| := by gcongr; exact hC.exp_neg_le r hr
    _ ≤ C * ((1 + r) ^ 2 * |slope g r|) := by nlinarith [mul_nonneg hC0 hL, mul_nonneg hr hL]
    _ ≤ C * C := mul_le_mul_of_nonneg_left (hC.mul_slope_le r hr) hC0
    _ = C ^ 2 := (sq C).symm

theorem one_sub_mul_exp_neg_nonneg : 0 ≤ (1 - (r * Real.exp (g r)) ^ 2) * Real.exp (-g r) :=
  mul_nonneg (hC.one_sub_nonneg r hr) (Real.exp_pos _).le

theorem one_sub_mul_exp_neg_le :
    (1 - (r * Real.exp (g r)) ^ 2) * Real.exp (-g r) ≤ C ^ 2 * Real.exp (-(δ * r)) := by
  have h6 := hC.one_sub_nonneg r hr
  have hC0 := hC.nonneg
  calc (1 - (r * Real.exp (g r)) ^ 2) * Real.exp (-g r)
    _ ≤ (1 - (r * Real.exp (g r)) ^ 2) * (C * (1 + r)) :=
      mul_le_mul_of_nonneg_left (hC.exp_neg_le r hr) h6
    _ = C * ((1 + r) * (1 - (r * Real.exp (g r)) ^ 2)) := by ring
    _ ≤ C * ((1 + r) ^ 4 * (1 - (r * Real.exp (g r)) ^ 2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (le_self_pow₀ (by linarith) four_ne_zero) h6) hC0
    _ ≤ C * (C * Real.exp (-(δ * r))) := mul_le_mul_of_nonneg_left (hC.mul_one_sub_le r hr) hC0
    _ = _ := by ring

theorem one_sub_mul_exp_neg_le_const :
    (1 - (r * Real.exp (g r)) ^ 2) * Real.exp (-g r) ≤ C ^ 2 :=
  (hC.one_sub_mul_exp_neg_le hr).trans
    (mul_le_of_le_one_right (sq_nonneg C) (hC.exp_neg_le_one hr))

end HasRadialBounds

/-- Exponential decay absorbs powers. -/
theorem exists_pow_mul_exp_le {c : ℝ} (hc : 0 < c) (n : ℕ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ r, 0 ≤ r →
    (1 + r) ^ n * Real.exp (-(c * r)) ≤ K * Real.exp (-(c / 2 * r)) := by
  refine ⟨n.factorial * (2 / c) ^ n * Real.exp (c / 2), by positivity, fun r hr => ?_⟩
  have h1 := Real.pow_div_factorial_le_exp (c / 2 * (1 + r)) (by positivity) n
  rw [div_le_iff₀ (by positivity), mul_pow] at h1
  have h2 : (1 + r) ^ n ≤ (2 / c) ^ n * (Real.exp (c / 2 * (1 + r)) * n.factorial) := by
    have h3 : (2 / c) ^ n * (c / 2) ^ n = 1 := by
      rw [← mul_pow, div_mul_div_cancel₀ hc.ne', div_self two_ne_zero, one_pow]
    calc (1 + r) ^ n = (2 / c) ^ n * ((c / 2) ^ n * (1 + r) ^ n) := by rw [← mul_assoc, h3, one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)
  refine (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le).trans_eq ?_
  have h3 : Real.exp (c / 2 * (1 + r)) * Real.exp (-(c * r)) =
      Real.exp (c / 2) * Real.exp (-(c / 2 * r)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    ring_nf
  linear_combination (2 / c) ^ n * n.factorial * h3

/-- **Bounds for radial vortices.** -/
theorem _root_.SeibergWitten.VortexLine.IsProfile.exists_radialBounds {κ : ℝ} {g : ℂ → ℝ}
    (hg : IsProfile κ g) (hκ : 0 < κ) : ∃ C δ : ℝ, HasRadialBounds g C δ := by
  obtain ⟨c, hc, D, hD, h⟩ := hg.exists_decay hκ
  have hgc : Continuous fun r : ℝ => g r := hg.contDiff.continuous.comp Complex.continuous_ofReal
  obtain ⟨M, hM0, hM⟩ := exists_pow_mul_exp_le hc 4
  have h1 {r x : ℝ} (hr : 0 ≤ r) (hx : x ≤ D * Real.exp (-(c * r))) :
      (1 + r) ^ 4 * x ≤ D * M * Real.exp (-(c / 2 * r)) := by
    refine (mul_le_mul_of_nonneg_left hx (by positivity)).trans ?_
    linarith [mul_le_mul_of_nonneg_left (hM r hr) hD.le]
  obtain ⟨E, hE⟩ : ∃ E, ∀ r : ℝ, 0 ≤ r → (1 + r) * Real.exp (g r) ≤ E := by
    obtain ⟨E, hE⟩ := (isCompact_Icc (a := 0) (b := 1)).exists_bound_of_continuousOn
      hgc.rexp.continuousOn
    refine ⟨max 2 (2 * E), fun r hr => ?_⟩
    rcases le_total 1 r with h5 | h5
    · have h6 := (sq_le_one_iff₀ (by positivity)).1 (sub_nonneg.1 (h r hr).1)
      nlinarith [le_max_left 2 (2 * E), Real.exp_pos (g r)]
    · have h6 := hE r ⟨hr, h5⟩
      rw [Real.norm_of_nonneg (Real.exp_pos _).le] at h6
      nlinarith [le_max_right 2 (2 * E), Real.exp_pos (g r)]
  obtain ⟨F, hF⟩ : ∃ F, ∀ r : ℝ, 0 ≤ r → (1 + r) ^ 2 * |slope g r| ≤ F := by
    obtain ⟨L, hL⟩ := ((hg.contDiff.fderiv_right (m := 1)
      (by norm_cast)).locallyLipschitz.locallyLipschitzOn).exists_lipschitzOnWith_of_compact
        (isCompact_closedBall (0 : ℂ) 1)
    refine ⟨max (4 * L) (4 * (1 + D)), fun r hr => ?_⟩
    rcases le_total 1 r with h7 | h7
    · have h8 : r ^ 2 * |slope g r| ≤ 1 + D := by
        rw [← abs_of_nonneg (sq_nonneg r), ← abs_mul, ← add_sub_cancel_left 1 (r ^ 2 * slope g r)]
        refine (abs_sub _ _).trans ?_
        rw [abs_one, add_comm]
        refine add_le_add_right ((h r hr).2.2.1.trans (mul_le_of_le_one_right hD.le ?_)) _
        exact Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hc.le hr))
      refine le_trans ?_ (le_max_right _ _)
      refine le_trans ?_ (mul_le_mul_of_nonneg_left h8 zero_le_four)
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by nlinarith) (abs_nonneg _)
    · have h8 : |slope g r| ≤ L := by
        rcases hr.eq_or_lt with rfl | hr
        · simp [slope]
        · have h9 := hL.dist_le_mul r (by simpa [abs_of_pos hr] using h7) 0 (by simp)
          have h10 := ((fderiv ℝ g r - fderiv ℝ g 0).le_opNorm 1).trans
            (mul_le_mul_of_nonneg_right (dist_eq_norm (fderiv ℝ g r) _ ▸ h9) (norm_nonneg _))
          rw [sub_apply, hg.fderiv_eq, hg.fderiv_eq, inner_zero_left, mul_zero, sub_zero] at h10
          simp [abs_of_pos hr] at h10
          exact le_of_mul_le_mul_right h10 hr
      refine le_trans ?_ (le_max_left _ _)
      exact mul_le_mul (by nlinarith) h8 (abs_nonneg _) zero_le_four
  obtain ⟨C, hC⟩ : ∃ C, ∀ x ∈ ({1, D, E, F, D * M} : Finset ℝ), x ≤ C := Finset.exists_le _
  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq] at hC
  obtain ⟨hC1, hC2, hC3, hC4, hC5⟩ := hC
  exact ⟨C, c / 2, half_pos hc, hC1, fun r hr => (hE r hr).trans hC3,
    fun r hr => (h r hr).2.2.2.trans (mul_le_mul_of_nonneg_right hC2 (by linarith)),
    fun r hr => (hF r hr).trans hC4,
    fun r hr => (h1 hr (h r hr).2.2.1).trans (mul_le_mul_of_nonneg_right hC5 (Real.exp_pos _).le),
    fun r hr => (h r hr).1,
    fun r hr => (h1 hr (h r hr).2.1).trans (mul_le_mul_of_nonneg_right hC5 (Real.exp_pos _).le)⟩

end SeibergWitten.VortexSurface
