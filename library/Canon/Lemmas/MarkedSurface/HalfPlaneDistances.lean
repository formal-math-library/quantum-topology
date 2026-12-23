/-
Distances between points of the model curves of the closed half-plane.
-/
import Canon.Lemmas.MarkedSurface.HalfPlaneTangentArc

/-!
# Distances on the model curves of the closed half-plane

Distances between points of the half circle from `south` to `north` and of the round circle run
twice, in the closed half-plane, for tests about discs around points of these curves.

## Main results

* `Manifold.HalfPlane.dist_semicircle_south_le_one_iff`: the points of the half circle within
  distance `1` of `south` are those of its first third.
* `Manifold.HalfPlane.dist_doubleCircle_one`: the distance from the point `z² + a` of the
  doubled circle to the point `1 + a` is `‖z² - 1‖`.
* `Manifold.HalfPlane.doubleCircle_eq_iff`: the doubled circle passes through the point `1 + a`
  exactly at `1` and `-1`.
-/

open Set
open scoped Manifold ContDiff Real

namespace Manifold.HalfPlane

/-- The square of the distance of two points of the plane, in coordinates. -/
theorem dist_sq_eq (u v : EuclideanSpace ℝ (Fin 2)) :
    dist u v ^ 2 = (u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _),
    Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]

/-- The square of the distance from a point of the half circle to `south`. -/
theorem dist_semicircle_south_sq (t : Icc (0 : ℝ) 1) :
    dist (semicircle t).val south.val ^ 2 = 2 - 2 * Real.cos (π * t) := by
  rw [dist_sq_eq]
  change (semicirclePath t 0 - south.val 0) ^ 2 + (semicirclePath t 1 - south.val 1) ^ 2 = _
  rw [semicirclePath_apply_zero, semicirclePath_apply_one]
  simp only [south, PiLp.neg_apply, PiLp.single_apply]
  norm_num
  nlinarith [Real.sin_sq_add_cos_sq (π * t)]

/-- Every point of the half circle is within distance `2` of `south`. -/
theorem dist_semicircle_south_le (t : Icc (0 : ℝ) 1) :
    dist (semicircle t).val south.val ≤ 2 := by
  have h := dist_semicircle_south_sq t
  have hc := Real.neg_one_le_cos (π * t)
  nlinarith [dist_nonneg (x := (semicircle t).val) (y := south.val)]

/-- The points of the half circle within distance `1` of `south` are those with parameter at
most `1 / 3`. -/
theorem dist_semicircle_south_le_one_iff (t : Icc (0 : ℝ) 1) :
    dist (semicircle t).val south.val ≤ 1 ↔ (t : ℝ) ≤ 1 / 3 := by
  have h := dist_semicircle_south_sq t
  have hd := dist_nonneg (x := (semicircle t).val) (y := south.val)
  have hpi := Real.pi_pos
  have ht : π * (t : ℝ) ∈ Icc 0 π := ⟨mul_nonneg hpi.le t.2.1, by nlinarith [t.2.2]⟩
  have h3 : π / 3 ∈ Icc 0 π := ⟨by positivity, by linarith⟩
  have hcos : (1 / 2 ≤ Real.cos (π * t)) ↔ π * (t : ℝ) ≤ π / 3 := by
    rw [← Real.cos_pi_div_three]
    exact Real.strictAntiOn_cos.le_iff_ge h3 ht
  have hle : dist (semicircle t).val south.val ≤ 1 ↔ 1 / 2 ≤ Real.cos (π * t) := by
    constructor
    · intro h1
      nlinarith
    · intro h1
      nlinarith
  rw [hle, hcos]
  constructor
  · intro h1
    nlinarith
  · intro h1
    nlinarith

/-- No point of the half circle is the origin. -/
theorem semicircle_ne_origin (t : Icc (0 : ℝ) 1) : semicircle t ≠ origin := by
  intro h
  have h0 := congrArg (fun p : EuclideanHalfSpace 2 => p.val 0) h
  have h1 := congrArg (fun p : EuclideanHalfSpace 2 => p.val 1) h
  change semicirclePath t 0 = origin.val 0 at h0
  change semicirclePath t 1 = origin.val 1 at h1
  rw [semicirclePath_apply_zero] at h0
  rw [semicirclePath_apply_one] at h1
  simp only [origin, PiLp.zero_apply] at h0 h1
  nlinarith [Real.sin_sq_add_cos_sq (π * t)]

/-- The distance of two points of the round circle about `(a, 0)` is the distance of the points
of the unit circle which give them. -/
theorem dist_roundCircle (a : ℝ) (ha : 1 ≤ a) (z w : Circle) :
    dist (roundCircle a ha z).val (roundCircle a ha w).val = dist (z : ℂ) (w : ℂ) := by
  have hd := dist_nonneg (x := (roundCircle a ha z).val) (y := (roundCircle a ha w).val)
  have hd' := dist_nonneg (x := (z : ℂ)) (y := (w : ℂ))
  have h1 := dist_sq_eq (roundCircle a ha z).val (roundCircle a ha w).val
  rw [val_roundCircle, val_roundCircle, shift_apply_zero, shift_apply_zero, shift_apply_one,
    shift_apply_one] at h1
  have h2 : dist (z : ℂ) (w : ℂ) ^ 2 = ((z : ℂ).re - (w : ℂ).re) ^ 2 +
      ((z : ℂ).im - (w : ℂ).im) ^ 2 := by
    rw [Complex.dist_eq, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
    ring
  have h3 : dist (roundCircle a ha z).val (roundCircle a ha w).val ^ 2 =
      dist (z : ℂ) (w : ℂ) ^ 2 := by
    rw [val_roundCircle, val_roundCircle, h1, h2]
    ring
  exact (sq_eq_sq₀ hd hd').1 h3

/-- The distance from the point `z² + a` of the doubled circle to its point `1 + a`. -/
theorem dist_doubleCircle_one (a : ℝ) (ha : 1 ≤ a) (z : Circle) :
    dist (doubleCircle a ha z).val (doubleCircle a ha 1).val = ‖(z : ℂ) ^ 2 - 1‖ := by
  rw [doubleCircle, doubleCircle, dist_roundCircle, Complex.dist_eq]
  simp [sq]

/-- Every point of the doubled circle is within distance `2` of its point `1 + a`. -/
theorem dist_doubleCircle_one_le (a : ℝ) (ha : 1 ≤ a) (z : Circle) :
    dist (doubleCircle a ha z).val (doubleCircle a ha 1).val ≤ 2 := by
  rw [dist_doubleCircle_one]
  calc ‖(z : ℂ) ^ 2 - 1‖ ≤ ‖(z : ℂ) ^ 2‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
    _ = 2 := by rw [norm_pow, Circle.norm_coe]; norm_num

/-- A point `z` of the unit circle with real part zero has `‖z² - 1‖ = 2`. -/
theorem norm_sq_sub_one_of_re_eq_zero (z : Circle) (hz : (z : ℂ).re = 0) :
    ‖(z : ℂ) ^ 2 - 1‖ = 2 := by
  have hn : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
    have := Circle.normSq_coe z
    rw [Complex.normSq_apply] at this
    nlinarith
  have h2 : (z : ℂ) ^ 2 = -1 := by
    apply Complex.ext
    · simp only [sq, Complex.mul_re, Complex.neg_re, Complex.one_re]
      nlinarith
    · simp only [sq, Complex.mul_im, Complex.neg_im, Complex.one_im, hz]
      ring
  rw [h2]
  norm_num

/-- The doubled circle passes through its point `1 + a` exactly at `1` and `-1`. -/
theorem doubleCircle_eq_iff (a : ℝ) (ha : 1 ≤ a) (z : Circle) :
    doubleCircle a ha z = doubleCircle a ha 1 ↔ z = 1 ∨ z = -1 := by
  constructor
  · intro h
    have h1 : z * z = 1 * 1 := injective_roundCircle a ha h
    have h2 : (z - 1 : ℂ) * (z + 1) = 0 := by
      have := congrArg (fun w : Circle => (w : ℂ)) h1
      simp only [Circle.coe_mul, Circle.coe_one, mul_one] at this
      linear_combination this
    rcases mul_eq_zero.1 h2 with h3 | h3
    · exact Or.inl (Circle.ext (sub_eq_zero.1 h3))
    · exact Or.inr (Circle.ext (by simpa using eq_neg_of_add_eq_zero_left h3))
  · rintro (rfl | rfl)
    · rfl
    · simp [doubleCircle]

/-- The points `1` and `-1` of the unit circle are different. -/
theorem circle_one_ne_neg_one : (1 : Circle) ≠ -1 := by
  intro h
  have := congrArg (fun w : Circle => (w : ℂ).re) h
  simp at this
  linarith

end Manifold.HalfPlane
