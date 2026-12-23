import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

/-!
# Thinning a normed space near the origin

The map `w ↦ c w / √(1 + d ‖w‖²)` agrees near the origin with a homeomorphism that is the identity
from the radius one on.

## Main results

* `Manifold3.AxisGerm.exists_homeomorph_eq_thin`
-/

noncomputable section

open Topology Filter

namespace Manifold3.AxisGerm

variable {c d r : ℝ}

/-- The factor of the thinning, brought to one at the radius one. -/
private def factor (c d r : ℝ) : ℝ := min 1 (max (c / √(1 + d * r ^ 2)) r)

/-- The same factor seen from the image. -/
private def factorInv (c d r : ℝ) : ℝ := min 1 (max √(c ^ 2 - d * r ^ 2) √r)

private theorem factor_pos (hc : 0 < c) (hd : 0 ≤ d) : 0 < factor c d r :=
  lt_min one_pos (lt_max_of_lt_left (by positivity))

private theorem factorInv_pos (hc : 0 < c) (hr : 0 ≤ r) : 0 < factorInv c d r := by
  refine lt_min one_pos ?_
  rcases hr.eq_or_lt with rfl | h
  · exact lt_max_of_lt_left (Real.sqrt_pos.2 (by simpa using pow_pos hc 2))
  · exact lt_max_of_lt_right (Real.sqrt_pos.2 h)

private theorem factorInv_factor (hc : 0 < c) (hc1 : c ≤ 1) (hd : 0 ≤ d) (hr : 0 ≤ r) :
    factorInv c d (factor c d r * r) = factor c d r := by
  unfold factor factorInv
  have hs : 0 < 1 + d * r ^ 2 := by positivity
  set A := c / √(1 + d * r ^ 2)
  have hA : 0 < A := by positivity
  have hA2 : A ^ 2 * (1 + d * r ^ 2) = c ^ 2 := by
    rw [div_pow, Real.sq_sqrt hs.le, div_mul_cancel₀ _ hs.ne']
  have hA1 : A ≤ 1 := (sq_le_one_iff₀ hA.le).1 (by nlinarith [mul_nonneg hd (sq_nonneg r)])
  rcases le_total r A with h | h
  · have e : c ^ 2 - d * (A * r) ^ 2 = A ^ 2 := by linarith [hA2]
    rw [max_eq_left h, min_eq_right hA1, e, Real.sqrt_sq hA.le, max_eq_left, min_eq_right hA1]
    exact Real.sqrt_le_iff.2 ⟨hA.le, by nlinarith⟩
  rw [max_eq_right h]
  rcases le_total r 1 with h1 | h1
  · rw [min_eq_right h1, Real.sqrt_mul_self hr, max_eq_right, min_eq_right h1]
    refine Real.sqrt_le_iff.2 ⟨hr, ?_⟩
    nlinarith [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hA.le h 2) hs.le]
  · rw [min_eq_left h1, one_mul, min_eq_left (le_max_of_le_right (Real.one_le_sqrt.2 h1))]

private theorem factor_factorInv (hc : 0 < c) (hc1 : c ≤ 1) (hd : 0 ≤ d) (hr : 0 ≤ r) :
    factor c d ((factorInv c d r)⁻¹ * r) = factorInv c d r := by
  have hpos := factorInv_pos (d := d) hc hr
  unfold factor
  unfold factorInv at hpos ⊢
  set S := √(c ^ 2 - d * r ^ 2)
  have hQ := Real.sq_sqrt hr
  rcases le_total √r S with h | h
  · have hS1 : S ≤ 1 := Real.sqrt_le_one.2 (by nlinarith [mul_nonneg hd (sq_nonneg r)])
    rw [max_eq_left h, min_eq_right hS1] at hpos ⊢
    have hS2 : S ^ 2 = c ^ 2 - d * r ^ 2 := Real.sq_sqrt (Real.sqrt_pos.1 hpos).le
    have e : c / √(1 + d * (S⁻¹ * r) ^ 2) = S := by
      have : 1 + d * (S⁻¹ * r) ^ 2 = (c / S) ^ 2 := by
        field_simp
        linarith
      rw [this, Real.sqrt_sq (by positivity), div_div_cancel₀ hc.ne']
    rw [e, max_eq_left, min_eq_right hS1]
    rw [inv_mul_le_iff₀ hpos]
    nlinarith [Real.sqrt_nonneg r]
  rw [max_eq_right h] at hpos ⊢
  rcases le_total √r 1 with h1 | h1
  · rw [min_eq_right h1] at hpos ⊢
    have e : (√r)⁻¹ * r = √r := by
      rw [inv_mul_eq_iff_eq_mul₀ hpos.ne', ← sq, hQ]
    rw [e, max_eq_right, min_eq_right h1]
    rw [div_le_iff₀ (by positivity), ← Real.sqrt_mul hr]
    refine Real.le_sqrt_of_sq_le ?_
    have := (Real.sqrt_le_iff.1 h).2
    rw [hQ] at this ⊢
    linarith
  · rw [min_eq_left h1, inv_one, one_mul, min_eq_left (le_max_of_le_right (Real.one_le_sqrt.1 h1))]

/-- A thinning agrees near the origin with a homeomorphism that is the identity from the radius one
on. -/
theorem exists_homeomorph_eq_thin (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    (hc : 0 < c) (hc1 : c ≤ 1) (hd : 0 ≤ d) :
    ∃ K : V ≃ₜ V, (∀ w, 1 ≤ ‖w‖ → K w = w) ∧
      ∀ᶠ w in 𝓝 0, K w = (c / √(1 + d * ‖w‖ ^ 2)) • w := by
  have hs : ∀ w : V, √(1 + d * ‖w‖ ^ 2) ≠ 0 := fun w => by positivity
  have hcont : Continuous fun w : V => c / √(1 + d * ‖w‖ ^ 2) :=
    continuous_const.div (by fun_prop) hs
  let K : V ≃ₜ V :=
    { toFun := fun w => factor c d ‖w‖ • w
      invFun := fun w => (factorInv c d ‖w‖)⁻¹ • w
      left_inv := fun w => by
        have h := factor_pos (r := ‖w‖) hc hd
        dsimp only
        rw [norm_smul, Real.norm_of_nonneg h.le, factorInv_factor hc hc1 hd (norm_nonneg w),
          inv_smul_smul₀ h.ne']
      right_inv := fun w => by
        have h := factorInv_pos (d := d) hc (norm_nonneg w)
        dsimp only
        rw [norm_smul, Real.norm_of_nonneg (inv_pos.2 h).le,
          factor_factorInv hc hc1 hd (norm_nonneg w), smul_inv_smul₀ h.ne']
      continuous_toFun :=
        (continuous_const.min (hcont.max continuous_norm)).smul continuous_id
      continuous_invFun := Continuous.smul (Continuous.inv₀ (by unfold factorInv; fun_prop)
        fun w => (factorInv_pos hc (norm_nonneg w)).ne') continuous_id }
  refine ⟨K, fun w hw => ?_, ?_⟩
  · show min 1 (max _ ‖w‖) • w = w
    rw [min_eq_left (le_max_of_le_right hw), one_smul]
  · filter_upwards [continuous_norm.continuousAt.eventually_lt hcont.continuousAt
      (x₀ := (0 : V)) (by simpa using hc)] with w hw
    show min 1 (max _ ‖w‖) • w = _
    rw [max_eq_left hw.le, min_eq_right]
    exact (div_le_self hc.le (Real.one_le_sqrt.2 (by
      nlinarith [mul_nonneg hd (sq_nonneg ‖w‖)]))).trans hc1

/-- The diffeomorphism of a normed space onto a ball about the origin. -/
theorem univBall_zero_apply {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (hc : 0 < c)
    (w : V) : OpenPartialHomeomorph.univBall (0 : V) c w = (c / √(1 + ‖w‖ ^ 2)) • w := by
  rw [OpenPartialHomeomorph.univBall, dif_pos hc, div_eq_mul_inv, ← smul_smul]
  exact add_zero _

end Manifold3.AxisGerm

end
