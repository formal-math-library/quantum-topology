/-
The half-planes around a great circle of the 3-sphere in stereographic coordinates.
-/
import Canon.Lemmas.Braid.ClosedBraid.TorusKnot

/-!
# The half-planes around a great circle in stereographic coordinates

The point `(cos θ, sin θ, X, Y)`, scaled to the 3-sphere, has the stereographic image at the angle
`θ` around the vertical axis, at the distance `pageRadius (X, Y)` and at the height
`pageHeight (X, Y)`.

## Main results

* `Links5.stereoInv_page`: this statement.
* `Links5.page_injective`: the point `(X, Y)` is determined by distance and height.
* `Links5.page_flatVector`: the path in the plane that goes to a chord of the track.
-/

open Set Real Braid Braid.ClosedBraid
open scoped ContDiff

namespace Links5

/-- The length of the vector before scaling. -/
noncomputable def pageNorm (W : ℝ × ℝ) : ℝ := √(W.1 ^ 2 + W.2 ^ 2 + 1)

/-- The distance from the axis. -/
noncomputable def pageRadius (W : ℝ × ℝ) : ℝ := 1 / (pageNorm W - W.2)

/-- The height. -/
noncomputable def pageHeight (W : ℝ × ℝ) : ℝ := W.1 / (pageNorm W - W.2)

/-- The square of the length. -/
theorem pageNorm_sq (W : ℝ × ℝ) : pageNorm W ^ 2 = W.1 ^ 2 + W.2 ^ 2 + 1 :=
  Real.sq_sqrt (by positivity)

/-- The length is positive. -/
theorem pageNorm_pos (W : ℝ × ℝ) : 0 < pageNorm W := Real.sqrt_pos.2 (by positivity)

/-- The length is larger than the second coordinate. -/
theorem pageNorm_sub_pos (W : ℝ × ℝ) : 0 < pageNorm W - W.2 := by
  have h1 := pageNorm_sq W
  have h2 := pageNorm_pos W
  by_contra h
  nlinarith [sq_nonneg W.1]

/-- The point is off the axis. -/
theorem pageRadius_pos (W : ℝ × ℝ) : 0 < pageRadius W := one_div_pos.2 (pageNorm_sub_pos W)

/-- Distance and height depend smoothly on the point of the plane. -/
theorem contDiff_page : ContDiff ℝ ∞ pageRadius ∧ ContDiff ℝ ∞ pageHeight := by
  have h : ContDiff ℝ ∞ pageNorm := ContDiff.sqrt (by fun_prop) fun W => by positivity
  exact ⟨contDiff_const.div (h.sub contDiff_snd) fun W => (pageNorm_sub_pos W).ne',
    contDiff_fst.div (h.sub contDiff_snd) fun W => (pageNorm_sub_pos W).ne'⟩

/-- The point of the plane is determined by distance and height. -/
theorem page_injective {W W' : ℝ × ℝ} (h : pageRadius W = pageRadius W')
    (h' : pageHeight W = pageHeight W') : W = W' := by
  have hp := pageNorm_sub_pos W
  have hp' := pageNorm_sub_pos W'
  have e : pageNorm W - W.2 = pageNorm W' - W'.2 := by
    rw [pageRadius, pageRadius, one_div, one_div] at h
    exact inv_injective h
  have e₁ : W.1 = W'.1 := by
    rw [pageHeight, pageHeight, e] at h'
    exact (div_left_inj' hp'.ne').1 h'
  refine Prod.ext e₁ ?_
  have h1 := pageNorm_sq W
  have h2 := pageNorm_sq W'
  have h3 : 2 * (pageNorm W' - W'.2) * (W.2 - W'.2) = 0 := by
    have h4 : pageNorm W = pageNorm W' - W'.2 + W.2 := by linarith
    rw [h4, e₁] at h1
    linear_combination h1 - h2
  rcases mul_eq_zero.1 h3 with h4 | h4
  · linarith
  · linarith

/-- The stereographic coordinates. -/
theorem stereoInv_page (W : ℝ × ℝ) (θ : ℝ) :
    (Knot.stereoInv (cyl (pageRadius W, pageHeight W) θ) : EuclideanSpace ℝ (Fin 4)) =
      (pageNorm W)⁻¹ • !₂[cos θ, sin θ, W.1, W.2] := by
  have hD := (pageNorm_sub_pos W).ne'
  have hN := (pageNorm_pos W).ne'
  have h1 := pageNorm_sq W
  have hn : ‖cyl (pageRadius W, pageHeight W) θ‖ ^ 2 =
      2 * pageNorm W / (pageNorm W - W.2) - 1 := by
    rw [Knot.norm_sq_eq_sum_three]
    simp only [cyl, pageRadius, pageHeight]
    simp
    field_simp
    linear_combination cos_sq_add_sin_sq θ - h1
  rw [Knot.stereoInv_apply, hn]
  ext i
  fin_cases i <;> simp [cyl, pageRadius, pageHeight] <;> field_simp
  ring

/-! ### Chords of the track -/

/-- The point of the plane that goes to the point at the part `t` of the chord between the places
`π / 2 - α` and `π / 2 + α` of the track. -/
noncomputable def flatVector (α t : ℝ) : ℝ × ℝ :=
  ((1 - 2 * t) * sin α,
    (((1 - 2 * t) * sin α) ^ 2 + 1 - (√2 - cos α) ^ 2) / (2 * (√2 - cos α)))

/-- The cosine is less than `√2`. -/
theorem sqrt_two_sub_cos_pos (α : ℝ) : 0 < √2 - cos α := by
  have h1 : (1 : ℝ) < √2 := by
    rw [show (1 : ℝ) = √1 by simp]
    exact sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith [cos_le_one α]

/-- The ends of the chord are on the unit circle. -/
theorem flatVector_zero (α : ℝ) : flatVector α 0 = (sin α, cos α) := by
  have hk := (sqrt_two_sub_cos_pos α).ne'
  have h2 := Real.sq_sqrt (zero_le_two (α := ℝ))
  refine Prod.ext (by simp [flatVector]) ?_
  show (((1 - 2 * 0) * sin α) ^ 2 + 1 - (√2 - cos α) ^ 2) / (2 * (√2 - cos α)) = cos α
  rw [div_eq_iff (mul_ne_zero two_ne_zero hk)]
  linear_combination sin_sq_add_cos_sq α - h2

/-- **The point goes to the chord.** -/
theorem page_flatVector (α t : ℝ) :
    pageRadius (flatVector α t) =
        (1 - t) * trackRadius 0 (π / 2 - α) + t * trackRadius 0 (π / 2 + α) ∧
      pageHeight (flatVector α t) =
        (1 - t) * trackHeight 0 (π / 2 - α) + t * trackHeight 0 (π / 2 + α) := by
  have hk := sqrt_two_sub_cos_pos α
  set X := (1 - 2 * t) * sin α with hX
  set k := √2 - cos α with hkd
  have hN : pageNorm (flatVector α t) = k + (flatVector α t).2 := by
    have hpos : 0 ≤ k + (X ^ 2 + 1 - k ^ 2) / (2 * k) := by
      rw [show k + (X ^ 2 + 1 - k ^ 2) / (2 * k) = (X ^ 2 + 1 + k ^ 2) / (2 * k) by
        field_simp; ring]
      positivity
    show √(X ^ 2 + ((X ^ 2 + 1 - k ^ 2) / (2 * k)) ^ 2 + 1) = k + (X ^ 2 + 1 - k ^ 2) / (2 * k)
    rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) hpos]
    field_simp
    ring
  have hs : sin (π / 2 + α) = cos α := by rw [add_comm, sin_add_pi_div_two]
  have hc : cos (π / 2 + α) = -sin α := by rw [add_comm, cos_add_pi_div_two]
  rw [pageRadius, pageHeight, hN, add_sub_cancel_right]
  simp only [trackRadius, trackHeight, trackU_zero, trackV_zero, sin_pi_div_two_sub,
    cos_pi_div_two_sub, hs, hc, ← hkd]
  constructor
  · ring
  · show X / k = _
    rw [hX]
    ring

/-- The point of the plane depends continuously on angle and part. -/
theorem continuous_flatVector : Continuous fun p : ℝ × ℝ => flatVector p.1 p.2 := by
  unfold flatVector
  refine Continuous.prodMk (by fun_prop) (Continuous.div (by fun_prop) (by fun_prop) fun p => ?_)
  exact mul_ne_zero two_ne_zero (sqrt_two_sub_cos_pos _).ne'

end Links5
