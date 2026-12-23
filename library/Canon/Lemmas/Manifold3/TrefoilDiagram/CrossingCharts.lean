/-
The circles of the genus one diagram of the trefoil cross at their three common points.
-/
import Canon.Lemmas.Manifold3.TrefoilDiagram.CrossingChart
import Canon.Lemmas.Manifold3.TrefoilDiagram.Crossings
import Canon.Lemmas.Manifold3.TrefoilDiagram.Profile

/-!
# The crossing charts of the trefoil diagram

At each of their three common points the lower and the upper circle of the trefoil diagram
cross: near the point with the angles `(π, π)` they are the lines `θ₂ - π = -4 (θ₁ - π) / 3` and
`θ₁ - π = -4 (θ₂ - π) / 3`, and near the two other points they are a circle of constant `θ₂`
and a circle of constant `θ₁`.

## Main results

* `Manifold3.TrefoilDiagram.exists_isCrossingChart`: every common point of the two circles has
  a crossing chart.
-/

open Real Metric Set Topology

namespace Manifold3

namespace TrefoilDiagram

/-- A real number of absolute value less than `2 π` is an integer multiple of `2 π` only if it
is zero. -/
private theorem exists_eq_int_mul_two_pi_iff {x : ℝ} (hx : |x| < 2 * π) :
    (∃ k : ℤ, x = k * (2 * π)) ↔ x = 0 :=
  ⟨fun ⟨_, hk⟩ => HeegaardFloer.eq_zero_of_abs_lt_two_pi hx hk, fun h => ⟨0, by simp [h]⟩⟩

/-- A real linear map of the plane with nonzero determinant is a homeomorphism. -/
theorem exists_homeomorph_re_im (a b c d : ℝ) (h : a * d - b * c ≠ 0) :
    ∃ ψ : ℂ ≃ₜ ℂ, ∀ z : ℂ, (ψ z).re = a * z.re + b * z.im ∧ (ψ z).im = c * z.re + d * z.im := by
  have hre : ∀ x y : ℝ, ((x : ℂ) + (y : ℂ) * Complex.I).re = x := fun x y => by
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, mul_zero, mul_one, sub_zero, add_zero]
  have him : ∀ x y : ℝ, ((x : ℂ) + (y : ℂ) * Complex.I).im = y := fun x y => by
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, mul_zero, mul_one, zero_add, add_zero]
  refine ⟨{
    toFun := fun z => ((a * z.re + b * z.im : ℝ) : ℂ) + ((c * z.re + d * z.im : ℝ) : ℂ) * Complex.I
    invFun := fun w => (((d * w.re - b * w.im) / (a * d - b * c) : ℝ) : ℂ) +
      (((a * w.im - c * w.re) / (a * d - b * c) : ℝ) : ℂ) * Complex.I
    left_inv := fun z => by
      apply Complex.ext
      · rw [hre, hre, him, div_eq_iff h]
        ring
      · rw [him, hre, him, div_eq_iff h]
        ring
    right_inv := fun w => by
      apply Complex.ext
      · rw [hre, hre, him, mul_div_assoc', mul_div_assoc', ← add_div, div_eq_iff h]
        ring
      · rw [him, hre, him, mul_div_assoc', mul_div_assoc', ← add_div, div_eq_iff h]
        ring
    continuous_toFun := by fun_prop
    continuous_invFun := by fun_prop }, fun z => ⟨hre _ _, him _ _⟩⟩

/-- Near the angle `π` the shear angle of the sine is linear of slope `-4 / 3`. -/
theorem shearAngle_sin_pi_add {ξ : ℝ} (h : |ξ| ≤ 3 * π / 8) :
    shearAngle (sin (π + ξ)) = -(4 / 3 * ξ) := by
  rw [add_comm, sin_add_pi, shearAngle_neg, shearAngle, profile_sin_eq_mul h]
  field_simp
  ring

/-- Near the angle `π / 2` the shear angle of the sine is constant `π / 2`. -/
theorem shearAngle_sin_half_pi_add {ξ : ℝ} (h : |ξ| ≤ π / 8) :
    shearAngle (sin (π / 2 + ξ)) = π / 2 := by
  rw [abs_le] at h
  rw [shearAngle, profile_sin_eq_one (by linarith) (by linarith), mul_one]

/-- Near the angle `3 π / 2` the shear angle of the sine is constant `-π / 2`. -/
theorem shearAngle_sin_three_half_pi_add {ξ : ℝ} (h : |ξ| ≤ π / 8) :
    shearAngle (sin (3 * π / 2 + ξ)) = -(π / 2) := by
  rw [show 3 * π / 2 + ξ = π / 2 + ξ + π by ring, sin_add_pi, shearAngle_neg,
    shearAngle_sin_half_pi_add h]

/-- **A crossing chart from a linear change of the angles.**  Let the linear map
`(x, y) ↦ (a x + b y, a' x + b' y)` of the plane be invertible with
`(|a| + |b|)² + (|a'| + |b'|)² < 1`, so that it maps the unit square into the open unit disc.
If at the angles `θ₁ + a x + b y` and `θ₂ + a' x + b' y`, for `|x|, |y| < 1`, the equation of
the lower circle reads `l y = 0` modulo `2 π` and the equation of the upper circle reads
`m x = 0` modulo `2 π`, with `l` and `m` nonzero and at most `2 π` in absolute value, then the
point with the angles `θ₁`, `θ₂` has a crossing chart for the two circles. -/
theorem exists_isCrossingChart_of_linear (θ₁ θ₂ a b a' b' l m : ℝ) (hdet : a * b' - b * a' ≠ 0)
    (hbd : (|a| + |b|) ^ 2 + (|a'| + |b'|) ^ 2 < 1) (hl : l ≠ 0) (hl' : |l| ≤ 2 * π)
    (hm : m ≠ 0) (hm' : |m| ≤ 2 * π)
    (hlow : ∀ x y : ℝ, |x| < 1 → |y| < 1 →
      θ₂ + (a' * x + b' * y) - (π + shearAngle (sin (θ₁ + (a * x + b * y)))) = l * y)
    (hup : ∀ x y : ℝ, |x| < 1 → |y| < 1 →
      θ₁ + (a * x + b * y) - (π + shearAngle (sin (θ₂ + (a' * x + b' * y)))) = m * x) :
    ∃ c, IsCrossingChart
      ({x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
          (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2 ≤
            (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2} ∩
        {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
          (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2 ≤
            (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2})
      (range lowerCircle) (range upperCircle) (cliffordAngles θ₁ θ₂) c := by
  obtain ⟨ψ, hψ⟩ := exists_homeomorph_re_im a b a' b' hdet
  have hxy : ∀ z ∈ ball (0 : ℂ) 1, |z.re| < 1 ∧ |z.im| < 1 := fun z hz => by
    rw [mem_ball_zero_iff] at hz
    exact ⟨(Complex.abs_re_le_norm z).trans_lt hz, (Complex.abs_im_le_norm z).trans_lt hz⟩
  have hlin : ∀ p q x y : ℝ, |x| < 1 → |y| < 1 → |p * x + q * y| ≤ |p| + |q| :=
    fun p q x y hx hy => by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      nlinarith [abs_nonneg p, abs_nonneg q]
  have hsmall : ∀ k x : ℝ, k ≠ 0 → |k| ≤ 2 * π → |x| < 1 → |k * x| < 2 * π :=
    fun k x hk hk' hx => by
      rw [abs_mul]
      nlinarith [abs_pos.2 hk]
  refine exists_isCrossingChart_cliffordAngles θ₁ θ₂ ψ ?_ ?_ ?_ ?_
  · apply Complex.ext
    · rw [(hψ 0).1, Complex.zero_re, Complex.zero_im, mul_zero, mul_zero, add_zero]
    · rw [(hψ 0).2, Complex.zero_re, Complex.zero_im, mul_zero, mul_zero, add_zero]
  · intro z hz
    obtain ⟨hx, hy⟩ := hxy z hz
    have h1 := pow_le_pow_left₀ (abs_nonneg _) (hlin a b _ _ hx hy) 2
    have h2 := pow_le_pow_left₀ (abs_nonneg _) (hlin a' b' _ _ hx hy) 2
    rw [sq_abs] at h1 h2
    rw [mem_ball_zero_iff, ← sq_lt_one_iff₀ (norm_nonneg _), Complex.sq_norm,
      Complex.normSq_apply, (hψ z).1, (hψ z).2, ← sq, ← sq]
    linarith
  · intro z hz
    obtain ⟨hx, hy⟩ := hxy z hz
    rw [cliffordAngles_mem_range_lowerCircle_iff, (hψ z).1, (hψ z).2, hlow _ _ hx hy,
      exists_eq_int_mul_two_pi_iff (hsmall l _ hl hl' hy), mul_eq_zero, or_iff_right hl]
  · intro z hz
    obtain ⟨hx, hy⟩ := hxy z hz
    rw [cliffordAngles_mem_range_upperCircle_iff, (hψ z).1, (hψ z).2, hup _ _ hx hy,
      exists_eq_int_mul_two_pi_iff (hsmall m _ hm hm' hx), mul_eq_zero, or_iff_right hm]

/-- The crossing chart at the point with the angles `(π, π)`, where the circles are two lines of
slopes `-4 / 3` and `-3 / 4`. -/
theorem exists_isCrossingChart_pi_pi :
    ∃ c, IsCrossingChart
      ({x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
          (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2 ≤
            (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2} ∩
        {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
          (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2 ≤
            (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2})
      (range lowerCircle) (range upperCircle) (cliffordAngles π π) c := by
  have h3 := pi_gt_three
  refine exists_isCrossingChart_of_linear π π (1 / 5) (-4 / 15) (-4 / 15) (1 / 5) (-7 / 45)
    (-7 / 45) (by norm_num) ?_ (by norm_num) ?_ (by norm_num) ?_ ?_ ?_
  · rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 5), abs_of_neg (by norm_num : (-4 / 15 : ℝ) < 0)]
    norm_num
  · rw [abs_of_neg (by norm_num : (-7 / 45 : ℝ) < 0)]
    linarith
  · rw [abs_of_neg (by norm_num : (-7 / 45 : ℝ) < 0)]
    linarith
  · intro x y hx hy
    rw [abs_lt] at hx hy
    rw [shearAngle_sin_pi_add (abs_le.2 ⟨by linarith, by linarith⟩)]
    ring
  · intro x y hx hy
    rw [abs_lt] at hx hy
    rw [shearAngle_sin_pi_add (abs_le.2 ⟨by linarith, by linarith⟩)]
    ring

/-- The crossing chart at the point with the angles `(π / 2, 3 π / 2)`, where the lower circle
has constant `θ₂` and the upper circle constant `θ₁`. -/
theorem exists_isCrossingChart_half_pi :
    ∃ c, IsCrossingChart
      ({x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
          (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2 ≤
            (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2} ∩
        {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
          (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2 ≤
            (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2})
      (range lowerCircle) (range upperCircle) (cliffordAngles (π / 2) (3 * π / 2)) c := by
  have h3 := pi_gt_three
  have h13 : |(1 / 3 : ℝ)| = 1 / 3 := abs_of_pos (by norm_num)
  refine exists_isCrossingChart_of_linear (π / 2) (3 * π / 2) (1 / 3) 0 0 (1 / 3) (1 / 3)
    (1 / 3) (by norm_num) ?_ (by norm_num) ?_ (by norm_num) ?_ ?_ ?_
  · rw [h13, abs_zero]
    norm_num
  · rw [h13]
    linarith
  · rw [h13]
    linarith
  · intro x y hx hy
    rw [abs_lt] at hx hy
    rw [shearAngle_sin_half_pi_add (abs_le.2 ⟨by linarith, by linarith⟩)]
    ring
  · intro x y hx hy
    rw [abs_lt] at hx hy
    rw [shearAngle_sin_three_half_pi_add (abs_le.2 ⟨by linarith, by linarith⟩)]
    ring

/-- The crossing chart at the point with the angles `(3 π / 2, π / 2)`, where the lower circle
has constant `θ₂` and the upper circle constant `θ₁`. -/
theorem exists_isCrossingChart_three_half_pi :
    ∃ c, IsCrossingChart
      ({x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
          (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2 ≤
            (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2} ∩
        {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
          (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2 ≤
            (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2})
      (range lowerCircle) (range upperCircle) (cliffordAngles (3 * π / 2) (π / 2)) c := by
  have h3 := pi_gt_three
  have h13 : |(1 / 3 : ℝ)| = 1 / 3 := abs_of_pos (by norm_num)
  refine exists_isCrossingChart_of_linear (3 * π / 2) (π / 2) (1 / 3) 0 0 (1 / 3) (1 / 3)
    (1 / 3) (by norm_num) ?_ (by norm_num) ?_ (by norm_num) ?_ ?_ ?_
  · rw [h13, abs_zero]
    norm_num
  · rw [h13]
    linarith
  · rw [h13]
    linarith
  · intro x y hx hy
    rw [abs_lt] at hx hy
    rw [shearAngle_sin_three_half_pi_add (abs_le.2 ⟨by linarith, by linarith⟩)]
    ring
  · intro x y hx hy
    rw [abs_lt] at hx hy
    rw [shearAngle_sin_half_pi_add (abs_le.2 ⟨by linarith, by linarith⟩)]
    ring

/-- **The circles of the trefoil diagram cross transversally**: every common point of the lower
and the upper circle has a crossing chart. -/
theorem exists_isCrossingChart (p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hp : p ∈ range lowerCircle ∩ range upperCircle) :
    ∃ c, IsCrossingChart
      ({x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
          (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2 ≤
            (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2} ∩
        {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
          (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2 ≤
            (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2})
      (range lowerCircle) (range upperCircle) p c := by
  rw [range_lowerCircle_inter_range_upperCircle] at hp
  rcases hp with rfl | rfl | rfl
  · exact exists_isCrossingChart_pi_pi
  · exact exists_isCrossingChart_half_pi
  · exact exists_isCrossingChart_three_half_pi

end TrefoilDiagram

end Manifold3
