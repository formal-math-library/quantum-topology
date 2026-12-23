/-
The kinked outer loop squeezed radially into the collar of the twice-punctured disc.
-/
import Canon.Lemmas.Skein.CoverFrame
import Canon.Lemmas.Skein.TwicePuncturedDisc.Collar
import Canon.Lemmas.Skein.TwicePuncturedDisc.CurlPolar
import Canon.Lemmas.Skein.TwicePuncturedDisc.Loops
import Canon.Lemmas.Skein.TwicePuncturedDisc.PlaneCurveFamily

/-!
# Squeezing the kinked outer loop into the collar

The limaçon of the kinked outer loop is moved into the collar `7 / 2 < ρ < 4` of the
twice-punctured disc along the rays from the centre: the point of polar angle `φ` about the node
keeps its polar angle about the centre, and its distance to the centre goes linearly from
`curlRadius` to `collarRadius (sin φ)`.  Both are increasing functions of `sin φ`, so at every
moment two parameters give the same point only if they do on the limaçon, and the heights
`-cos φ` keep the two branches apart at the double point.  Hence threading a polynomial along
the kinked loop is threading it along the image of the band `Skein.TwicePuncturedDisc.curlBand`
under the collar covering.

## Main definitions and results

* `Skein.TwicePuncturedDisc.squeezeCurve`: the family of curves.
* `Skein.TwicePuncturedDisc.curlBand`: the band upstairs, in the coordinates of the collar
  covering, over the squeezed limaçon.
* `Skein.TwicePuncturedDisc.thread_curlLoop_eq_collar`: threading along the kinked loop is
  threading along the image of `curlBand`.
* `Skein.TwicePuncturedDisc.isBandFamilyMod_curlBand`: `curlBand` is a band modulo the lattice
  of the collar covering.
-/

open Real Set TopologicalSpace Polynomial
open scoped Manifold ContDiff

noncomputable section

namespace Skein.TwicePuncturedDisc

/-! ### The limaçon and the holes -/

/-- The coordinates of the limaçon in terms of its polar coordinates about the centre. -/
theorem curlRadius_mul_cos_sin (t : ℝ) :
    curlRadius t * cos (curlAngle t) = (12 / 5 + 3 * sin (angle t)) * cos (angle t) ∧
      curlRadius t * sin (curlAngle t) =
        -(3 / 2) + (12 / 5 + 3 * sin (angle t)) * sin (angle t) := by
  have h := curlCurve_eq_polar t
  unfold curlCurve at h
  obtain ⟨h0, h1⟩ := euclidean_two_eq_iff.1 h
  exact ⟨h0.symm, h1.symm⟩

/-- The limaçon stays outside the discs of radius `1` about `(±2, 0)` and `(±1, 0)`, in terms
of its polar coordinates `(ρ, Θ)` about the centre: `ρ² ± 4 ρ cos Θ + 3 > 0` and
`ρ ± 2 cos Θ > 0`. -/
theorem curl_holes (t : ℝ) :
    0 < curlRadius t ^ 2 + 4 * (curlRadius t * cos (curlAngle t)) + 3 ∧
      0 < curlRadius t ^ 2 - 4 * (curlRadius t * cos (curlAngle t)) + 3 ∧
      0 < curlRadius t + 2 * cos (curlAngle t) ∧ 0 < curlRadius t - 2 * cos (curlAngle t) := by
  have hρ := curlRadius_pos t
  have hsq := curlRadius_sq t
  obtain ⟨h0, -⟩ := curlRadius_mul_cos_sin t
  have hcs := sin_sq_add_cos_sq (angle t)
  have k1 : 0 < curlRadius t ^ 2 + 2 * (curlRadius t * cos (curlAngle t)) := by
    rw [hsq, h0]
    nlinarith [sq_nonneg (sin (angle t) + cos (angle t) + 1),
      sq_nonneg (sin (angle t) - cos (angle t) - 3 / 2)]
  have k2 : 0 < curlRadius t ^ 2 - 2 * (curlRadius t * cos (curlAngle t)) := by
    rw [hsq, h0]
    nlinarith [sq_nonneg (sin (angle t) - cos (angle t) + 1),
      sq_nonneg (sin (angle t) + cos (angle t) - 3 / 2)]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hsq, h0]
    nlinarith [sq_nonneg (sin (angle t) + cos (angle t) + 7 / 10),
      sq_nonneg (sin (angle t) - cos (angle t) - 3 / 2)]
  · rw [hsq, h0]
    nlinarith [sq_nonneg (sin (angle t) - cos (angle t) + 7 / 10),
      sq_nonneg (sin (angle t) + cos (angle t) - 3 / 2)]
  · by_contra hneg
    nlinarith
  · by_contra hneg
    nlinarith

/-! ### The family of curves -/

/-- The distance to the centre of the point of parameter `t` of the limaçon at the moment `u` of
the squeeze. -/
def squeezeRadius (u t : ℝ) : ℝ := (1 - u) * curlRadius t + u * collarRadius (sin (angle t))

/-- The limaçon at the moment `u` of the squeeze into the collar. -/
def squeezeCurve (q : ℝ × ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[squeezeRadius q.1 q.2 * cos (curlAngle q.2), squeezeRadius q.1 q.2 * sin (curlAngle q.2)]

/-- The squeeze starts at the limaçon. -/
theorem squeezeCurve_zero (t : ℝ) : squeezeCurve (0, t) = curlCurve t := by
  rw [curlCurve_eq_polar]
  simp [squeezeCurve, squeezeRadius]

/-- The squeeze ends in the collar. -/
theorem squeezeCurve_one (t : ℝ) :
    squeezeCurve (1, t) = !₂[collarRadius (sin (angle t)) * cos (curlAngle t),
      collarRadius (sin (angle t)) * sin (curlAngle t)] := by
  simp [squeezeCurve, squeezeRadius]

/-- The radius of the limaçon is less than `4`. -/
theorem curlRadius_lt (t : ℝ) : curlRadius t < 4 := by
  have h := curlRadius_sq t
  have hs := sin_le_one (angle t)
  nlinarith [curlRadius_pos t]

/-- The radius of the limaçon increases with `sin φ`. -/
theorem curlRadius_lt_of_sin_lt {t t' : ℝ} (h : sin (angle t) < sin (angle t')) :
    curlRadius t < curlRadius t' := by
  unfold curlRadius
  exact mul_lt_mul_of_pos_left
    (Real.sqrt_lt_sqrt (by linarith [nine_le_curl (angle t)]) (by linarith)) (by norm_num)

/-- The radius of the collar increases with the radial parameter. -/
theorem collarRadius_lt_of_lt {a b : ℝ} (h : a < b) : collarRadius a < collarRadius b := by
  have hpi := pi_pos
  unfold collarRadius
  have := Real.arctan_strictMono h
  have : arctan a / (2 * π) < arctan b / (2 * π) := div_lt_div_of_pos_right this (by positivity)
  linarith

/-- During the squeeze the radius stays positive. -/
theorem squeezeRadius_pos {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (t : ℝ) : 0 < squeezeRadius u t := by
  have h1 := curlRadius_pos t
  have h2 := collarRadius_pos (sin (angle t))
  unfold squeezeRadius
  rcases hu.1.eq_or_lt with h | h
  · rw [← h]
    simpa using h1
  · have := mul_pos h h2
    have := mul_nonneg (sub_nonneg.2 hu.2) h1.le
    linarith

/-- During the squeeze the radius stays below `4`. -/
theorem squeezeRadius_lt {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (t : ℝ) : squeezeRadius u t < 4 := by
  have h1 := curlRadius_lt t
  have h2 := collarRadius_lt (sin (angle t))
  unfold squeezeRadius
  rcases hu.1.eq_or_lt with h | h
  · rw [← h]
    simpa using h1
  · nlinarith [mul_pos h (sub_pos.2 h2), mul_nonneg (sub_nonneg.2 hu.2) (sub_pos.2 h1).le]

/-- During the squeeze the radius is an injective function of `sin φ`. -/
theorem sin_eq_of_squeezeRadius_eq {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) {t t' : ℝ}
    (h : squeezeRadius u t = squeezeRadius u t') : sin (angle t) = sin (angle t') := by
  have key : ∀ t t' : ℝ, sin (angle t) < sin (angle t') →
      squeezeRadius u t < squeezeRadius u t' := by
    intro t t' hlt
    have h1 := curlRadius_lt_of_sin_lt hlt
    have h2 := collarRadius_lt_of_lt hlt
    unfold squeezeRadius
    rcases hu.1.eq_or_lt with h | h
    · rw [← h]
      simpa using h1
    · nlinarith [mul_pos h (sub_pos.2 h2), mul_nonneg (sub_nonneg.2 hu.2) (sub_pos.2 h1).le]
  rcases lt_trichotomy (sin (angle t)) (sin (angle t')) with hlt | heq | hgt
  · exact absurd h (key t t' hlt).ne
  · exact heq
  · exact absurd h (key t' t hgt).ne'

/-- A point at distance `ρ` from the centre which is outside the discs of radius `1` about
`(-2, 0)` and `(-1, 0)` stays outside the first one when it moves away from the centre. -/
theorem pos_of_radius_le {ρ r c : ℝ} (h1 : 0 < ρ ^ 2 + 4 * (ρ * c) + 3) (h3 : 0 < ρ + 2 * c)
    (h : ρ ≤ r) : 0 < r ^ 2 + 4 * (r * c) + 3 := by
  nlinarith [mul_nonneg (sub_nonneg.2 h) h3.le, sq_nonneg (r - ρ)]

/-- A point at distance more than `7 / 2` from the centre is outside the disc of radius `1`
about `(-2, 0)`. -/
theorem pos_of_radius_gt {r c : ℝ} (hc1 : -1 ≤ c) (h : 7 / 2 < r) :
    0 < r ^ 2 + 4 * (r * c) + 3 := by
  nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ r) (by linarith : (0 : ℝ) ≤ c + 1),
    mul_pos (by linarith : (0 : ℝ) < r - 1) (by linarith : (0 : ℝ) < r - 3)]

/-- The squeezed limaçon lies in the interior of the twice-punctured disc. -/
theorem squeezeCurve_mem_interior {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (t : ℝ) :
    squeezeCurve (u, t) ∈ Opens.interior twicePuncturedDisc := by
  have hρ := curlRadius_pos t
  have hr := squeezeRadius_pos hu t
  have hr4 := squeezeRadius_lt hu t
  obtain ⟨h1, h2, h3, h4⟩ := curl_holes t
  have hcs := sin_sq_add_cos_sq (curlAngle t)
  have hc1 := neg_one_le_cos (curlAngle t)
  have hc2 := cos_le_one (curlAngle t)
  have hsq : (squeezeRadius u t * cos (curlAngle t)) ^ 2 +
      (squeezeRadius u t * sin (curlAngle t)) ^ 2 = squeezeRadius u t ^ 2 := by
    linear_combination squeezeRadius u t ^ 2 * hcs
  -- outside the collar the point moves outwards
  have hcase : curlRadius t ≤ squeezeRadius u t ∨ 7 / 2 < squeezeRadius u t := by
    rcases le_or_gt (curlRadius t) (squeezeRadius u t) with h | h
    · exact Or.inl h
    · right
      have hR := collarRadius_gt (sin (angle t))
      unfold squeezeRadius at h ⊢
      have hRρ : collarRadius (sin (angle t)) < curlRadius t := by
        by_contra hcon
        nlinarith [mul_nonneg hu.1 (sub_nonneg.2 (not_lt.1 hcon))]
      nlinarith [mul_nonneg (sub_nonneg.2 hu.2) (sub_pos.2 hRρ).le]
  have key₁ : 0 < squeezeRadius u t ^ 2 + 4 * (squeezeRadius u t * cos (curlAngle t)) + 3 := by
    rcases hcase with h | h
    · exact pos_of_radius_le h1 h3 h
    · exact pos_of_radius_gt hc1 h
  have key₂ : 0 < squeezeRadius u t ^ 2 + 4 * (squeezeRadius u t * -cos (curlAngle t)) + 3 := by
    rcases hcase with h | h
    · exact pos_of_radius_le (by linarith) (by linarith) h
    · exact pos_of_radius_gt (by linarith) h
  refine mk_mem_interior_twicePuncturedDisc ?_ ?_ ?_
  · rw [hsq]
    nlinarith
  · have e : (squeezeRadius u t * cos (curlAngle t) + 2) ^ 2 +
        (squeezeRadius u t * sin (curlAngle t)) ^ 2 =
        squeezeRadius u t ^ 2 + 4 * (squeezeRadius u t * cos (curlAngle t)) + 4 := by
      linear_combination hsq
    rw [e]
    linarith
  · have e : (squeezeRadius u t * cos (curlAngle t) - 2) ^ 2 +
        (squeezeRadius u t * sin (curlAngle t)) ^ 2 =
        squeezeRadius u t ^ 2 + 4 * (squeezeRadius u t * -cos (curlAngle t)) + 4 := by
      linear_combination hsq
    rw [e]
    linarith

/-! ### Smoothness, period and velocity -/

/-- The angle `2πt` is a smooth function of `t`. -/
theorem contDiff_angle : ContDiff ℝ ∞ angle :=
  contDiff_const.mul contDiff_id

/-- The angle `2πt` advances by `2π` over a period. -/
theorem angle_add_one (t : ℝ) : angle (t + 1) = angle t + 2 * π := by
  simp only [angle]
  ring

/-- The derivative of the angle `2πt`. -/
theorem hasDerivAt_angle (t : ℝ) : HasDerivAt angle (2 * π) t :=
  hasDerivAt_two_pi_mul t

/-- The squeeze is smooth in both variables. -/
theorem contDiff_squeezeCurve : ContDiff ℝ ∞ squeezeCurve := by
  rw [contDiff_euclidean]
  have hu : ContDiff ℝ ∞ fun q : ℝ × ℝ => q.1 := contDiff_fst
  have ht : ContDiff ℝ ∞ fun q : ℝ × ℝ => q.2 := contDiff_snd
  have hr : ContDiff ℝ ∞ fun q : ℝ × ℝ => squeezeRadius q.1 q.2 :=
    ((contDiff_const.sub hu).mul (contDiff_curlRadius.comp ht)).add
      (hu.mul (contDiff_collarRadius.comp (Real.contDiff_sin.comp (contDiff_angle.comp ht))))
  have hΘ : ContDiff ℝ ∞ fun q : ℝ × ℝ => curlAngle q.2 := contDiff_curlAngle.comp ht
  intro i
  fin_cases i
  · simpa [squeezeCurve] using hr.mul (Real.contDiff_cos.comp hΘ)
  · simpa [squeezeCurve] using hr.mul (Real.contDiff_sin.comp hΘ)

/-- The radius of the squeezed limaçon has period `1`. -/
theorem squeezeRadius_add_one (u t : ℝ) : squeezeRadius u (t + 1) = squeezeRadius u t := by
  simp only [squeezeRadius, curlRadius_add_one, angle_add_one, sin_add_two_pi]

/-- The squeezed limaçon has period `1`. -/
theorem squeezeCurve_add_one (u t : ℝ) : squeezeCurve (u, t + 1) = squeezeCurve (u, t) := by
  simp only [squeezeCurve, squeezeRadius_add_one, curlAngle_add_one, sin_add_two_pi,
    cos_add_two_pi]

/-- The derivative of the radius of the limaçon. -/
theorem hasDerivAt_curlRadius (t : ℝ) :
    HasDerivAt curlRadius (24 * π * cos (angle t) / √(89 + 80 * sin (angle t))) t := by
  have hE : 0 < 89 + 80 * sin (angle t) := by linarith [nine_le_curl (angle t)]
  have hf : HasDerivAt (fun t => 89 + 80 * sin (angle t)) (80 * (cos (angle t) * (2 * π))) t :=
    (((Real.hasDerivAt_sin (angle t)).comp t (hasDerivAt_angle t)).const_mul 80).const_add 89
  have h := (hf.sqrt hE.ne').const_mul (3 / 10)
  have e : 24 * π * cos (angle t) / √(89 + 80 * sin (angle t)) =
      3 / 10 * (80 * (cos (angle t) * (2 * π)) / (2 * √(89 + 80 * sin (angle t)))) := by
    have hE0 : √(89 + 80 * sin (angle t)) ≠ 0 := (Real.sqrt_pos.2 hE).ne'
    generalize √(89 + 80 * sin (angle t)) = E at hE0
    field_simp
    ring
  rw [e]
  exact h

/-- The derivative in `t` of the radius of the squeezed limaçon, divided by `cos φ`: a positive
function for `u ∈ [0, 1]`. -/
def squeezeSlope (u t : ℝ) : ℝ :=
  (1 - u) * (24 * π / √(89 + 80 * sin (angle t))) + u * (1 / (1 + sin (angle t) ^ 2))

/-- The slope of the squeeze is positive. -/
theorem squeezeSlope_pos {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (t : ℝ) : 0 < squeezeSlope u t := by
  have hpi := pi_pos
  have hE : 0 < √(89 + 80 * sin (angle t)) :=
    Real.sqrt_pos.2 (by linarith [nine_le_curl (angle t)])
  have h1 : 0 < 24 * π / √(89 + 80 * sin (angle t)) := by positivity
  have h2 : 0 < 1 / (1 + sin (angle t) ^ 2) := by positivity
  unfold squeezeSlope
  rcases hu.1.eq_or_lt with h | h
  · rw [← h]
    simpa using h1
  · have := mul_pos h h2
    have := mul_nonneg (sub_nonneg.2 hu.2) h1.le
    linarith

/-- The derivative in `t` of the radius of the squeezed limaçon. -/
theorem hasDerivAt_squeezeRadius (u t : ℝ) :
    HasDerivAt (fun t => squeezeRadius u t) (cos (angle t) * squeezeSlope u t) t := by
  have hpi := pi_pos
  have h1 := (hasDerivAt_curlRadius t).const_mul (1 - u)
  have h2 := (((hasDerivAt_collarRadius (sin (angle t))).comp t
    ((Real.hasDerivAt_sin (angle t)).comp t (hasDerivAt_angle t))).const_mul u)
  have h := h1.add h2
  have e : cos (angle t) * squeezeSlope u t =
      (1 - u) * (24 * π * cos (angle t) / √(89 + 80 * sin (angle t))) +
        u * (1 / (1 + sin (angle t) ^ 2) / (2 * π) * (cos (angle t) * (2 * π))) := by
    have e1 : 1 / (1 + sin (angle t) ^ 2) / (2 * π) * (cos (angle t) * (2 * π)) =
        cos (angle t) * (1 / (1 + sin (angle t) ^ 2)) := by
      field_simp
    rw [e1]
    unfold squeezeSlope
    ring
  rw [e]
  exact h

/-- The velocity of the squeezed limaçon. -/
def squeezeVel (q : ℝ × ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[cos (angle q.2) * squeezeSlope q.1 q.2 * cos (curlAngle q.2) +
      squeezeRadius q.1 q.2 * (-sin (curlAngle q.2) *
        (2 * π * ((114 + 120 * sin (angle q.2)) / (89 + 80 * sin (angle q.2))))),
    cos (angle q.2) * squeezeSlope q.1 q.2 * sin (curlAngle q.2) +
      squeezeRadius q.1 q.2 * (cos (curlAngle q.2) *
        (2 * π * ((114 + 120 * sin (angle q.2)) / (89 + 80 * sin (angle q.2)))))]

/-- The velocity of the squeezed limaçon is its derivative in `t`. -/
theorem hasDerivAt_squeezeCurve (u t : ℝ) :
    HasDerivAt (fun t => squeezeCurve (u, t)) (squeezeVel (u, t)) t :=
  hasDerivAt_euclidean_two
    ((hasDerivAt_squeezeRadius u t).mul
      ((Real.hasDerivAt_cos (curlAngle t)).comp t (hasDerivAt_curlAngle t)))
    ((hasDerivAt_squeezeRadius u t).mul
      ((Real.hasDerivAt_sin (curlAngle t)).comp t (hasDerivAt_curlAngle t)))

/-- The velocity of the squeezed limaçon does not vanish: where the radius is stationary,
`cos φ = 0`, the polar angle is not. -/
theorem squeezeVel_ne_zero {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (t : ℝ) : squeezeVel (u, t) ≠ 0 := by
  intro h0
  have hpi := pi_pos
  have hr := squeezeRadius_pos hu t
  have hK := squeezeSlope_pos hu t
  have hE : 0 < 89 + 80 * sin (angle t) := by linarith [nine_le_curl (angle t)]
  have hcs := sin_sq_add_cos_sq (curlAngle t)
  have hcs' := sin_sq_add_cos_sq (angle t)
  obtain ⟨hX, hY⟩ := euclidean_two_eq_iff.1 (h0.trans euclidean_two_zero.symm)
  simp only at hX hY
  set W : ℝ := 2 * π * ((114 + 120 * sin (angle t)) / (89 + 80 * sin (angle t))) with hW
  -- the radial and the angular parts of the velocity
  have hrad : cos (angle t) * squeezeSlope u t = 0 := by
    linear_combination cos (curlAngle t) * hX + sin (curlAngle t) * hY -
      (cos (angle t) * squeezeSlope u t) * hcs
  have hang : squeezeRadius u t * W = 0 := by
    linear_combination -sin (curlAngle t) * hX + cos (curlAngle t) * hY -
      (squeezeRadius u t * W) * hcs
  have hc : cos (angle t) = 0 := (mul_eq_zero.1 hrad).resolve_right hK.ne'
  have hW0 : W = 0 := (mul_eq_zero.1 hang).resolve_left hr.ne'
  have hs : 114 + 120 * sin (angle t) = 0 := by
    rw [hW] at hW0
    rcases mul_eq_zero.1 hW0 with h | h
    · exact absurd h (by positivity)
    · exact (div_eq_zero_iff.1 h).resolve_right hE.ne'
  rw [hc] at hcs'
  nlinarith

/-- During the squeeze two parameters give the same point only if they differ by an integer or
are the two parameters of the double point, where the heights `-cos φ` differ by `6 / 5`. -/
theorem squeezeCurve_sep {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) {t t' : ℝ}
    (h : squeezeCurve (u, t) = squeezeCurve (u, t')) :
    (∃ k : ℤ, t' = t + k) ∨ 1 / 2 < |-cos (angle t) - -cos (angle t')| := by
  have hr := squeezeRadius_pos hu t
  have hr' := squeezeRadius_pos hu t'
  have hcs := sin_sq_add_cos_sq (curlAngle t)
  have hcs' := sin_sq_add_cos_sq (curlAngle t')
  obtain ⟨h0, h1⟩ := euclidean_two_eq_iff.1 h
  simp only at h0 h1
  -- the radii agree
  have hsq : squeezeRadius u t ^ 2 = squeezeRadius u t' ^ 2 := by
    have e1 : squeezeRadius u t ^ 2 = (squeezeRadius u t * cos (curlAngle t)) ^ 2 +
        (squeezeRadius u t * sin (curlAngle t)) ^ 2 := by
      linear_combination (-(squeezeRadius u t ^ 2)) * hcs
    have e2 : squeezeRadius u t' ^ 2 = (squeezeRadius u t' * cos (curlAngle t')) ^ 2 +
        (squeezeRadius u t' * sin (curlAngle t')) ^ 2 := by
      linear_combination (-(squeezeRadius u t' ^ 2)) * hcs'
    rw [e1, e2, h0, h1]
  have hrr : squeezeRadius u t = squeezeRadius u t' := by
    have e := (sq_eq_sq_iff_abs_eq_abs _ _).1 hsq
    rwa [abs_of_pos hr, abs_of_pos hr'] at e
  have hsin := sin_eq_of_squeezeRadius_eq hu hrr
  rw [← hrr] at h0 h1
  have hc : cos (curlAngle t) = cos (curlAngle t') := mul_left_cancel₀ hr.ne' h0
  have hs : sin (curlAngle t) = sin (curlAngle t') := mul_left_cancel₀ hr.ne' h1
  have hρ : curlRadius t = curlRadius t' := by
    unfold curlRadius
    rw [hsin]
  have hcurl : curlCurve t = curlCurve t' := by
    rw [curlCurve_eq_polar, curlCurve_eq_polar, hρ, hc, hs]
  rcases curlCurve_eq_iff hcurl with hk | ⟨-, -, hneg, habs⟩
  · exact Or.inl hk
  · right
    rw [hneg]
    have e : -cos (angle t) - - -cos (angle t) = -2 * cos (angle t) := by ring
    rw [e, abs_mul, habs]
    norm_num

/-! ### The band in the collar -/

/-- The band upstairs, in the coordinates `(z, q, x)` of the collar covering, over the squeezed
limaçon: the point of parameter `t` is at the height `-cos φ`, at the radial parameter `sin φ`
and at the angle of the limaçon about the centre; the band is vertical, of half-width
`1 / 4`. -/
def curlBand (x : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[-cos (angle x.1) + x.2 / 4, sin (angle x.1), curlAngle x.1 / (2 * π)]

/-- The band `curlBand` is smooth. -/
theorem contDiff_curlBand : ContDiff ℝ ∞ curlBand := by
  rw [contDiff_euclidean]
  have hs : ContDiff ℝ ∞ fun x : ℝ × ℝ => x.1 := contDiff_fst
  have ht : ContDiff ℝ ∞ fun x : ℝ × ℝ => x.2 := contDiff_snd
  have ha : ContDiff ℝ ∞ fun x : ℝ × ℝ => angle x.1 := contDiff_angle.comp hs
  intro i
  fin_cases i
  · simpa [curlBand] using ((Real.contDiff_cos.comp ha).neg).add (ht.div_const 4)
  · simpa [curlBand, Function.comp_def] using Real.contDiff_sin.comp ha
  · simpa [curlBand] using (contDiff_curlAngle.comp hs).div_const (2 * π)

/-- The image of the band `curlBand` under the collar covering is the vertically framed knot
over the squeezed limaçon, at the heights `-cos φ`. -/
theorem collarCover_curlBand :
    (fun x => collarCover (curlBand x)) =
      verticalBand (fun t => toDisc (squeezeCurve (1, t))) (fun t => -cos (angle t)) (1 / 4) := by
  have hpi := pi_pos
  funext x
  have e : 2 * π * (curlAngle x.1 / (2 * π)) = curlAngle x.1 := by field_simp
  unfold collarCover curlBand verticalBand
  refine Prod.ext ?_ ?_
  · simp [squeezeCurve_one, e]
  · simp
    ring

/-- The vertically framed knot over the squeezed limaçon is a family of bands. -/
theorem isBandFamily_collarCover_curlBand :
    IsBandFamily ((𝓡 2).prod 𝓘(ℝ, ℝ)) fun _ : Fin 1 => fun x => collarCover (curlBand x) := by
  rw [collarCover_curlBand]
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  exact isBandFamily_verticalKnot_planeCurve (c := fun t => squeezeCurve (1, t))
    (c' := fun t => squeezeVel (1, t)) (fun t => squeezeCurve_mem_interior h1 t)
    (contDiff_squeezeCurve.comp (contDiff_const.prodMk contDiff_id))
    ((Real.contDiff_cos.comp contDiff_angle).neg) (fun t => squeezeCurve_add_one 1 t)
    (fun t => by simp only [angle_add_one, cos_add_two_pi])
    (fun t => hasDerivAt_squeezeCurve 1 t) (fun t => squeezeVel_ne_zero h1 t)
    fun t t' h => squeezeCurve_sep h1 h

/-- The band `curlBand` is a band modulo the lattice of the collar covering. -/
theorem isBandFamilyMod_curlBand : IsBandFamilyMod collarLattice fun _ : Fin 1 => curlBand :=
  isLatticeCover_collarCover.isBandFamilyMod_of_isBandFamily (fun _ => contDiff_curlBand)
    isBandFamily_collarCover_curlBand

variable {R : Type*} [CommRing R]

/-- **Squeezing the kinked loop into the collar.**  Threading a polynomial along the kinked
outer loop gives the same element of the skein module as threading it along the image of the
band `curlBand` under the collar covering. -/
theorem thread_curlLoop_eq_collar (A : Rˣ) (p : R[X]) :
    threadFamily (thickenedOrientation orientation) A (fun _ : Fin 1 => p) (fun _ => curlLoop) =
      threadFamily (thickenedOrientation orientation) A (fun _ : Fin 1 => p)
        fun _ => fun x => collarCover (curlBand x) := by
  have key := thread_verticalKnot_eq_of_path A (c := squeezeCurve) (c' := squeezeVel)
    (h := fun q => -cos (angle q.2)) contDiff_squeezeCurve
    ((Real.contDiff_cos.comp (contDiff_angle.comp contDiff_snd)).neg) squeezeCurve_add_one
    (fun u t => by simp only [angle_add_one, cos_add_two_pi]) hasDerivAt_squeezeCurve
    (fun u hu t => squeezeCurve_mem_interior hu t) (fun u hu t => squeezeVel_ne_zero hu t)
    (fun u hu t t' h => squeezeCurve_sep hu h) p
  simp only [squeezeCurve_zero] at key
  rw [collarCover_curlBand]
  exact key

end Skein.TwicePuncturedDisc
