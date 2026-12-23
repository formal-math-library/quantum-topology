/-
The two circles of the genus one diagram of the trefoil meet in three points.
-/
import Canon.Lemmas.Manifold3.TrefoilDiagram.Profile

/-!
# The three crossing points of the trefoil diagram

The lower and the upper circle of the trefoil diagram meet exactly in the three points of the
Clifford torus with the angles `(π, π)`, `(π / 2, 3 π / 2)` and `(3 π / 2, π / 2)`.
-/

open Real Metric Set

namespace Manifold3

namespace TrefoilDiagram

/-- The shear angle over `0` is zero. -/
theorem shearAngle_zero : shearAngle 0 = 0 := by
  have h := profile_sin_eq_mul (θ := 0) (by rw [abs_zero]; positivity)
  rw [sin_zero, mul_zero] at h
  rw [shearAngle, h, mul_zero]

/-- The shear angle over `1` is a quarter turn. -/
theorem shearAngle_one : shearAngle 1 = π / 2 := by
  have h := profile_sin_eq_one (θ := π / 2) (by linarith [pi_pos]) (by linarith [pi_pos])
  rw [sin_pi_div_two] at h
  rw [shearAngle, h, mul_one]

/-- The shear angle over `-1` is a quarter turn backwards. -/
theorem shearAngle_neg_one : shearAngle (-1) = -(π / 2) := by
  have h := shearAngle_one
  rw [shearAngle] at h ⊢
  rw [profile_neg, mul_neg, h]

/-- The cosine of three quarters of a turn. -/
private theorem cos_three_pi_div_two : cos (3 * π / 2) = 0 := by
  rw [show 3 * π / 2 = π + π / 2 by ring, cos_add_pi_div_two, sin_pi, neg_zero]

/-- The sine of three quarters of a turn. -/
private theorem sin_three_pi_div_two : sin (3 * π / 2) = -1 := by
  rw [show 3 * π / 2 = π + π / 2 by ring, sin_add_pi_div_two, cos_pi]

/-- The point of the lower circle over the point `(cos θ, sin θ)` of the unit circle, in the
angles of the Clifford torus. -/
theorem lowerCircle_eq_of_re_im {u : Circle} {θ : ℝ} (hre : (u : ℂ).re = cos θ)
    (him : (u : ℂ).im = sin θ) :
    lowerCircle u = cliffordAngles θ (π + shearAngle (sin θ)) := by
  have hu : u = Circle.exp θ := Circle.ext (Complex.ext
    (by rw [hre, Circle.coe_exp, Complex.exp_ofReal_mul_I_re])
    (by rw [him, Circle.coe_exp, Complex.exp_ofReal_mul_I_im]))
  rw [hu, lowerCircle_exp]

/-- **The circles of the trefoil diagram meet in three points**: the points of the Clifford
torus with the angles `(π, π)`, `(π / 2, 3 π / 2)` and `(3 π / 2, π / 2)`. -/
theorem range_lowerCircle_inter_range_upperCircle :
    range lowerCircle ∩ range upperCircle =
      {cliffordAngles π π, cliffordAngles (π / 2) (3 * π / 2),
        cliffordAngles (3 * π / 2) (π / 2)} := by
  ext x
  simp only [mem_inter_iff, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨⟨u, rfl⟩, v, hv⟩
    -- the four coordinates of the common point
    have h := Subtype.ext_iff.1 hv
    rw [Knot.euclidean_four_ext_iff] at h
    change -cos (shearAngle (v : ℂ).im) / √2 = (u : ℂ).re / √2 ∧
      -sin (shearAngle (v : ℂ).im) / √2 = (u : ℂ).im / √2 ∧
      (v : ℂ).re / √2 = -cos (shearAngle (u : ℂ).im) / √2 ∧
      (v : ℂ).im / √2 = -sin (shearAngle (u : ℂ).im) / √2 at h
    obtain ⟨h0, h1, -, h3⟩ := h
    have h2 : (√2 : ℝ) ≠ 0 := by positivity
    have hre : (u : ℂ).re = -cos (shearAngle (v : ℂ).im) := ((div_left_inj' h2).1 h0).symm
    have hs : (u : ℂ).im = -sin (shearAngle (v : ℂ).im) := ((div_left_inj' h2).1 h1).symm
    have hr : (v : ℂ).im = -sin (shearAngle (u : ℂ).im) := (div_left_inj' h2).1 h3
    rcases crossing_eq hs hr with ⟨hs0, hr0⟩ | ⟨hs1, hr1⟩ | ⟨hs1, hr1⟩
    · left
      rw [hr0, shearAngle_zero, cos_zero, ← cos_pi] at hre
      rw [← sin_pi] at hs0
      rw [lowerCircle_eq_of_re_im hre hs0, sin_pi, shearAngle_zero, add_zero]
    · right; left
      rw [hr1, shearAngle_neg_one, cos_neg, cos_pi_div_two, neg_zero, ← cos_pi_div_two] at hre
      rw [← sin_pi_div_two] at hs1
      rw [lowerCircle_eq_of_re_im hre hs1, sin_pi_div_two, shearAngle_one]
      congr 1
      ring
    · right; right
      rw [hr1, shearAngle_one, cos_pi_div_two, neg_zero, ← cos_three_pi_div_two] at hre
      rw [← sin_three_pi_div_two] at hs1
      rw [lowerCircle_eq_of_re_im hre hs1, sin_three_pi_div_two, shearAngle_neg_one]
      congr 1
      ring
  · rintro (rfl | rfl | rfl)
    · refine ⟨cliffordAngles_mem_range_lowerCircle_iff.2 ⟨0, ?_⟩,
        cliffordAngles_mem_range_upperCircle_iff.2 ⟨0, ?_⟩⟩ <;>
      rw [sin_pi, shearAngle_zero] <;> simp
    · refine ⟨cliffordAngles_mem_range_lowerCircle_iff.2 ⟨0, ?_⟩,
        cliffordAngles_mem_range_upperCircle_iff.2 ⟨0, ?_⟩⟩
      · rw [sin_pi_div_two, shearAngle_one]
        push_cast
        ring
      · rw [sin_three_pi_div_two, shearAngle_neg_one]
        push_cast
        ring
    · refine ⟨cliffordAngles_mem_range_lowerCircle_iff.2 ⟨0, ?_⟩,
        cliffordAngles_mem_range_upperCircle_iff.2 ⟨0, ?_⟩⟩
      · rw [sin_three_pi_div_two, shearAngle_neg_one]
        push_cast
        ring
      · rw [sin_pi_div_two, shearAngle_one]
        push_cast
        ring

/-- The circles of the trefoil diagram have exactly three common points. -/
theorem ncard_range_lowerCircle_inter_range_upperCircle :
    (range lowerCircle ∩ range upperCircle).ncard = 3 := by
  rw [range_lowerCircle_inter_range_upperCircle]
  refine Set.ncard_eq_three.2 ⟨_, _, _, ?_, ?_, ?_, rfl⟩
  · rw [Ne, cliffordAngles_eq_iff]
    rintro ⟨⟨k, hk⟩, -⟩
    have h4 : (4 * k : ℝ) = 1 := by nlinarith [pi_pos]
    have h4' : (4 * k : ℤ) = 1 := by exact_mod_cast h4
    omega
  · rw [Ne, cliffordAngles_eq_iff]
    rintro ⟨⟨k, hk⟩, -⟩
    have h4 : (4 * k : ℝ) = -1 := by nlinarith [pi_pos]
    have h4' : (4 * k : ℤ) = -1 := by exact_mod_cast h4
    omega
  · rw [Ne, cliffordAngles_eq_iff]
    rintro ⟨⟨k, hk⟩, -⟩
    have h2 : (2 * k : ℝ) = -1 := by nlinarith [pi_pos]
    have h2' : (2 * k : ℤ) = -1 := by exact_mod_cast h2
    omega

end TrefoilDiagram

end Manifold3
