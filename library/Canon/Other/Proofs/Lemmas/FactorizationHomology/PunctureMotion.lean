import Canon.Other.Proofs.Lemmas.FactorizationHomology.RadialPush
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Orientation

/-!
# Discs west of the origin of the plane

Discs on the circle of radius `1/4`, and the two halves of such a disc west of the origin: pushed
radially away from the origin, the outer half stays off the inner one.
-/

open Set Metric Topology

noncomputable section

namespace Canon

/-- The centre `-ζ/4` at distance `1/4` from the origin keeps the disc of radius `1/8` round it in
the annulus of radii `1/8` and `3/8`. -/
theorem norm_orbitPoint_bounds {ζ : ℂ} (hζ : ‖ζ‖ = 1) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    1 / 8 < ‖-(1 / 4 * ζ) + 1 / 8 * z‖ ∧ ‖-(1 / 4 * ζ) + 1 / 8 * z‖ < 3 / 8 := by
  have := mem_ball_zero_iff.1 hz
  have h1 := norm_add_le (-(1 / 4 * ζ)) (1 / 8 * z)
  have h2 := norm_le_norm_add_norm_sub' (-(1 / 4 * ζ)) (-(1 / 4 * ζ) + 1 / 8 * z)
  simp only [sub_add_cancel_left, norm_neg, norm_mul, hζ] at h1 h2
  norm_num at h1 h2
  constructor <;> linarith

theorem orbitPoint_mem {ζ : ℂ} (hζ : ‖ζ‖ = 1) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    -(1 / 4 * ζ) + 1 / 8 * z ∈ ball (0 : ℂ) 1 ∧ -(1 / 4 * ζ) + 1 / 8 * z ≠ 0 := by
  have h := norm_orbitPoint_bounds hζ hz
  exact ⟨mem_ball_zero_iff.2 (by linarith [h.2]), fun e => by
    have := h.1; rw [e, norm_zero] at this; linarith⟩

/-- The outer half of the disc of centre `-1/4` and radius `1/8`, pushed radially, stays off the
inner half. -/
theorem radialPush_half_ne {t : ℝ} (ht : 0 ≤ t) {z w : ℂ} (hz : z ∈ ball (0 : ℂ) 1)
    (hw : w ∈ ball (0 : ℂ) 1) :
    radialPush t (-(5 / 16) + 1 / 16 * z) ≠ -(3 / 16) + 1 / 16 * w := fun h => by
  have hz' := mem_ball_zero_iff.1 hz
  have hw' := mem_ball_zero_iff.1 hw
  have h1 := norm_sub_norm_le (-(5 / 16) : ℂ) (-(1 / 16 * z))
  have h2 := norm_add_le (-(3 / 16) : ℂ) (1 / 16 * w)
  rw [sub_neg_eq_add, norm_neg, norm_neg] at h1
  rw [norm_neg] at h2
  norm_num at h1 h2
  have hne : (-(5 / 16) + 1 / 16 * z : ℂ) ≠ 0 := fun e => by
    rw [e, norm_zero] at h1; linarith
  have h3 := (norm_radialPush ht hne).symm.trans (congrArg norm h)
  have h4 : ‖(-(5 / 16) + 1 / 16 * z : ℂ)‖ ≤ pushRadius t ‖(-(5 / 16) + 1 / 16 * z : ℂ)‖ :=
    le_add_of_nonneg_right (mul_nonneg ht (le_max_left _ _))
  linarith

end Canon

end
