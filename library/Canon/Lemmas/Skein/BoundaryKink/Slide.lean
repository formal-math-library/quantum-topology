/-
A kink of a returning arc next to the boundary of the half-plane: the slide of its ends.
-/
import Canon.Lemmas.Skein.BoundaryKink.Defs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# The slide of the ends of the kink

The kink of `Canon/Lemmas/Skein/BoundaryKink/Defs.lean` is the arc with cylinder coordinates
`(zag b, b)`, `-8 ≤ b ≤ 71`, which crosses itself once, at `b = 0` and `b = 64`.  Its pieces
between the parameters `slideP τ` and `slideQ τ`, `0 ≤ τ ≤ 1`, cut off so as to end on the
boundary line, are boundary tangles with one rectangle: the two ends run along the kink, pass
each other on the boundary line, and the last piece has no double point.  So the kink is
isotopic to an arc without double point.

## Main results

* `Skein.BoundaryKink.isTangleParam_kinkBand`: every piece is a boundary tangle.
* `Skein.BoundaryKink.kinkTangle`: the piece at the time `τ`, as a stated tangle.
* `Skein.BoundaryKink.isotopic_kinkTangle`: the kink is isotopic to its last piece.
* `Skein.BoundaryKink.injOn_kinkCurve_one`: the last piece has no double point.
-/

open scoped Manifold ContDiff
open Set Real

noncomputable section

namespace Skein.BoundaryKink

open HalfPlaneBand HalfPlaneCrossing

/-! ### Trigonometry -/

/-- Between `-3π/4` and `π/4` the cosine is larger than the sine. -/
theorem sin_lt_cos {x : ℝ} (h1 : -(3 * π / 4) < x) (h2 : x < π / 4) : sin x < cos x := by
  have h := cos_add x (π / 4)
  rw [cos_pi_div_four, sin_pi_div_four] at h
  have hc : 0 < cos (x + π / 4) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have e : cos (x + π / 4) = √2 / 2 * (cos x - sin x) := by rw [h]; ring
  rw [e] at hc
  have h0 : 0 < cos x - sin x := pos_of_mul_pos_right hc (by positivity)
  linarith

/-- Between `-π/4` and `3π/4` the sum of the sine and the cosine is positive. -/
theorem sin_add_cos_pos {x : ℝ} (h1 : -(π / 4) < x) (h2 : x < 3 * π / 4) :
    0 < sin x + cos x := by
  have h := sin_add x (π / 4)
  rw [cos_pi_div_four, sin_pi_div_four] at h
  have hc : 0 < sin (x + π / 4) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have e : sin (x + π / 4) = √2 / 2 * (sin x + cos x) := by rw [h]; ring
  rw [e] at hc
  exact pos_of_mul_pos_right hc (by positivity)

/-- For `0 < x < 1` the product `exp x * cos x` is larger than `1`. -/
theorem one_lt_exp_mul_cos {x : ℝ} (h0 : 0 < x) (h1 : x < 1) : 1 < exp x * cos x := by
  have he : x + 1 ≤ exp x := add_one_le_exp x
  have hc : 1 - x ^ 2 / 2 ≤ cos x := one_sub_sq_div_two_le_cos
  have hc0 : 0 < 1 - x ^ 2 / 2 := by nlinarith
  calc (1 : ℝ) < (x + 1) * (1 - x ^ 2 / 2) := by nlinarith
    _ ≤ exp x * (1 - x ^ 2 / 2) := mul_le_mul_of_nonneg_right he hc0.le
    _ ≤ exp x * cos x := mul_le_mul_of_nonneg_left hc (exp_pos x).le

/-- The hill and the absolute value add up to at least `1/2`. -/
theorem half_le_hill_add_abs (x : ℝ) : 1 / 2 ≤ hill x + |x| := by
  by_cases h : 1 / 2 ≤ |x|
  · linarith [hill_nonneg x]
  · have h1 : Real.smoothTransition (1 / 2) = 1 / 2 := by
      have hpos := expNegInvGlue.pos_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
      unfold Real.smoothTransition
      rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
      field_simp
      ring
    have h2 : x * x ≤ 1 / 2 := by
      have := abs_mul_abs_self x
      nlinarith [abs_nonneg x]
    have h3 : 1 / 2 ≤ hill x := by
      rw [← h1]
      exact Real.smoothTransition.monotone (by linarith)
    linarith [abs_nonneg x]

/-! ### Points with equal cylinder coordinates -/

/-- Two points of the open half-plane given in cylinder coordinates, whose angle coordinates
differ by less than a full turn, are equal only if the angle coordinates are. -/
theorem eq_of_cylX_eq_of_cylY_eq_of_abs_lt {a a' b b' : ℝ} (hx : cylX a b = cylX a' b')
    (hy : cylY a b = cylY a' b') (h : |b - b'| < 64) : b = b' := by
  unfold cylX at hx
  unfold cylY at hy
  have hx' : exp (-(π / 32 * a)) * cos (π / 32 * b) = exp (-(π / 32 * a')) * cos (π / 32 * b') :=
    neg_injective (exp_injective hx)
  set ρ := exp (-(π / 32 * a)) with hρ
  set ρ' := exp (-(π / 32 * a')) with hρ'
  have hρ0 : 0 < ρ := exp_pos _
  have hρ0' : 0 < ρ' := exp_pos _
  have hsq : ρ ^ 2 = ρ' ^ 2 := by
    have e1 := sin_sq_add_cos_sq (π / 32 * b)
    have e2 := sin_sq_add_cos_sq (π / 32 * b')
    calc ρ ^ 2 = (ρ * sin (π / 32 * b)) ^ 2 + (ρ * cos (π / 32 * b)) ^ 2 := by
          rw [mul_pow, mul_pow, ← mul_add, e1, mul_one]
      _ = (ρ' * sin (π / 32 * b')) ^ 2 + (ρ' * cos (π / 32 * b')) ^ 2 := by rw [hx', hy]
      _ = ρ' ^ 2 := by rw [mul_pow, mul_pow, ← mul_add, e2, mul_one]
  have hρρ : ρ = ρ' := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with e | e
    · exact e
    · linarith
  rw [← hρρ] at hx' hy
  have hcos : cos (π / 32 * b) = cos (π / 32 * b') := mul_left_cancel₀ hρ0.ne' hx'
  have hsin : sin (π / 32 * b) = sin (π / 32 * b') := mul_left_cancel₀ hρ0.ne' hy
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj hcos hsin)
  have hb : b - b' = 64 * k := by
    have hpi := pi_pos
    have e : π * (b - b') = π * (64 * k) := by linarith
    exact mul_left_cancel₀ hpi.ne' e
  rw [hb, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 64)] at h
  have hk1 : |(k : ℝ)| < 1 := by linarith
  have hk0 : k = 0 := by
    have : |k| < 1 := by exact_mod_cast hk1
    exact Int.abs_lt_one_iff.1 this
  rw [hk0] at hb
  simp only [Int.cast_zero, mul_zero] at hb
  linarith

/-! ### The velocity of the kink -/

/-- Along the first passage of the kink the square wave is `1`. -/
theorem squareWave_div_of_abs_le {b : ℝ} (h : |b| ≤ 64 / 3) : squareWave (b / 32) = 1 := by
  apply squareWave_of_abs_le
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 32), div_le_iff₀ (by norm_num)]
  linarith

/-- Along the second passage of the kink the square wave is `-1`. -/
theorem squareWave_div_of_abs_sub_le {b : ℝ} (h : |b - 64| ≤ 64 / 3) :
    squareWave (b / 32) = -1 := by
  have h' : |b / 32 - 2 * ((1 : ℤ) : ℝ)| ≤ 2 / 3 := by
    have e : b / 32 - 2 * ((1 : ℤ) : ℝ) = (b - 64) / 32 := by push_cast; ring
    rw [e, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 32), div_le_iff₀ (by norm_num)]
    linarith
  rw [squareWave_of_abs_sub_le h']
  norm_num

/-- The derivative of the radius `exp (-π / 32 * zag b)` of the kink. -/
theorem hasDerivAt_exp_neg_zag (b : ℝ) :
    HasDerivAt (fun b => exp (-(π / 32 * zag b)))
      (exp (-(π / 32 * zag b)) * -(π / 32 * squareWave (b / 32))) b :=
  (((hasDerivAt_zag b).const_mul (π / 32)).neg).exp

/-- The derivative of the second coordinate of the kink. -/
theorem hasDerivAt_kinkY (b : ℝ) :
    HasDerivAt kinkY (exp (-(π / 32 * zag b)) * (π / 32) *
      (cos (π / 32 * b) - squareWave (b / 32) * sin (π / 32 * b))) b := by
  have h1 : HasDerivAt (fun b : ℝ => sin (π / 32 * b)) (cos (π / 32 * b) * (π / 32)) b := by
    have := (hasDerivAt_sin (π / 32 * b)).comp b ((hasDerivAt_id b).const_mul (π / 32))
    rwa [mul_one] at this
  have h := (hasDerivAt_exp_neg_zag b).mul h1
  have e : exp (-(π / 32 * zag b)) * -(π / 32 * squareWave (b / 32)) * sin (π / 32 * b) +
      exp (-(π / 32 * zag b)) * (cos (π / 32 * b) * (π / 32)) =
      exp (-(π / 32 * zag b)) * (π / 32) *
        (cos (π / 32 * b) - squareWave (b / 32) * sin (π / 32 * b)) := by ring
  rw [e] at h
  exact h

/-- The derivative of the first coordinate of the kink. -/
theorem hasDerivAt_kinkX (b : ℝ) :
    HasDerivAt kinkX (kinkX b * (exp (-(π / 32 * zag b)) * (π / 32) *
      (squareWave (b / 32) * cos (π / 32 * b) + sin (π / 32 * b)))) b := by
  have h1 : HasDerivAt (fun b : ℝ => cos (π / 32 * b)) (-sin (π / 32 * b) * (π / 32)) b := by
    have := (hasDerivAt_cos (π / 32 * b)).comp b ((hasDerivAt_id b).const_mul (π / 32))
    rwa [mul_one] at this
  have h2 : HasDerivAt (fun b : ℝ => -(exp (-(π / 32 * zag b)) * cos (π / 32 * b)))
      (-(exp (-(π / 32 * zag b)) * -(π / 32 * squareWave (b / 32)) * cos (π / 32 * b) +
        exp (-(π / 32 * zag b)) * (-sin (π / 32 * b) * (π / 32)))) b :=
    ((hasDerivAt_exp_neg_zag b).mul h1).neg
  refine h2.exp.congr_deriv ?_
  unfold kinkX cylX
  ring

/-- The velocity of the kink does not vanish. -/
theorem deriv_kinkX_ne_zero_or (b : ℝ) : deriv kinkX b ≠ 0 ∨ deriv kinkY b ≠ 0 := by
  rw [(hasDerivAt_kinkX b).deriv, (hasDerivAt_kinkY b).deriv]
  by_contra hcon
  rw [not_or, not_not, not_not] at hcon
  obtain ⟨hX, hY⟩ := hcon
  have hρ : exp (-(π / 32 * zag b)) * (π / 32) ≠ 0 :=
    mul_ne_zero (exp_pos _).ne' (div_pos pi_pos (by norm_num)).ne'
  have hX' : squareWave (b / 32) * cos (π / 32 * b) + sin (π / 32 * b) = 0 := by
    rcases mul_eq_zero.1 hX with h | h
    · exact absurd h (kinkX_pos b).ne'
    · exact (mul_eq_zero.1 h).resolve_left hρ
  have hY' : cos (π / 32 * b) - squareWave (b / 32) * sin (π / 32 * b) = 0 :=
    (mul_eq_zero.1 hY).resolve_left hρ
  have h1 := sin_sq_add_cos_sq (π / 32 * b)
  have h2 : sin (π / 32 * b) * (squareWave (b / 32) * cos (π / 32 * b) + sin (π / 32 * b)) +
      cos (π / 32 * b) * (cos (π / 32 * b) - squareWave (b / 32) * sin (π / 32 * b)) =
      sin (π / 32 * b) ^ 2 + cos (π / 32 * b) ^ 2 := by ring
  rw [hX', hY', mul_zero, mul_zero, add_zero] at h2
  linarith

/-- On the first passage the second coordinate of the kink has positive derivative. -/
theorem deriv_kinkY_pos_of_le {b : ℝ} (h1 : -8 ≤ b) (h2 : b ≤ 3) : 0 < deriv kinkY b := by
  rw [(hasDerivAt_kinkY b).deriv,
    squareWave_div_of_abs_le (abs_le.2 ⟨by linarith, by linarith⟩), one_mul]
  have hpi := pi_pos
  have hlt : sin (π / 32 * b) < cos (π / 32 * b) :=
    sin_lt_cos (by nlinarith) (by nlinarith)
  exact mul_pos (mul_pos (exp_pos _) (div_pos hpi (by norm_num))) (by linarith)

/-- On the second passage the second coordinate of the kink has positive derivative. -/
theorem deriv_kinkY_pos_of_ge {b : ℝ} (h1 : 61 ≤ b) (h2 : b ≤ 71) : 0 < deriv kinkY b := by
  rw [(hasDerivAt_kinkY b).deriv,
    squareWave_div_of_abs_sub_le (abs_le.2 ⟨by linarith, by linarith⟩)]
  have hpi := pi_pos
  have e : π / 32 * b = π / 32 * (b - 64) + 2 * π := by ring
  have hpos : 0 < sin (π / 32 * (b - 64)) + cos (π / 32 * (b - 64)) :=
    sin_add_cos_pos (by nlinarith) (by nlinarith)
  rw [e, cos_add_two_pi, sin_add_two_pi]
  exact mul_pos (mul_pos (exp_pos _) (div_pos hpi (by norm_num))) (by linarith)

/-- The second coordinate of the kink is strictly increasing along the first passage. -/
theorem strictMonoOn_kinkY_left : StrictMonoOn kinkY (Icc (-8) 3) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) contDiff_kinkY.continuous.continuousOn ?_
  intro x hx
  rw [interior_Icc] at hx
  exact deriv_kinkY_pos_of_le hx.1.le hx.2.le

/-- The second coordinate of the kink is strictly increasing along the second passage. -/
theorem strictMonoOn_kinkY_right : StrictMonoOn kinkY (Icc 61 71) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) contDiff_kinkY.continuous.continuousOn ?_
  intro x hx
  rw [interior_Icc] at hx
  exact deriv_kinkY_pos_of_ge hx.1.le hx.2.le

/-- **The velocity of a piece of the kink.**  The curve of a piece of the kink, squeezed to the
boundary line at its two ends, has nonzero velocity. -/
theorem deriv_kinkX_mul_cut_ne_zero_or {p q : ℝ} (hp1 : -8 ≤ p) (hp2 : p ≤ 1 / 2) (hq1 : 63 ≤ q)
    (hq2 : q ≤ 71) {w : ℝ} (hw : w ∈ Icc p q) :
    deriv (fun w => kinkX w * cut p q w) w ≠ 0 ∨ deriv kinkY w ≠ 0 := by
  by_cases h3 : w ≤ 3
  · exact Or.inr (deriv_kinkY_pos_of_le (by linarith [hw.1]) h3).ne'
  by_cases h61 : 61 ≤ w
  · exact Or.inr (deriv_kinkY_pos_of_ge h61 (by linarith [hw.2])).ne'
  rw [not_le] at h3 h61
  have hev : (fun w => kinkX w * cut p q w) =ᶠ[nhds w] kinkX := by
    have hmem : Ioo (p + 1) (q - 1) ∈ nhds w := Ioo_mem_nhds (by linarith) (by linarith)
    filter_upwards [hmem] with x hx
    rw [cut_eq_one hx.1.le hx.2.le, mul_one]
  rw [hev.deriv_eq]
  exact deriv_kinkX_ne_zero_or w

/-! ### The kink along its two passages -/

/-- The first coordinate of the kink along the first passage. -/
theorem kinkX_of_abs_le {b : ℝ} (h : |b| ≤ 64 / 3) :
    kinkX b = exp (-(exp (-(π / 32 * b)) * cos (π / 32 * b))) := by
  unfold kinkX cylX
  rw [zag_of_abs_le h]

/-- The second coordinate of the kink along the first passage. -/
theorem kinkY_of_abs_le {b : ℝ} (h : |b| ≤ 64 / 3) :
    kinkY b = exp (-(π / 32 * b)) * sin (π / 32 * b) := by
  unfold kinkY cylY
  rw [zag_of_abs_le h]

/-- The first coordinate of the kink along the second passage. -/
theorem kinkX_of_abs_sub_le {b : ℝ} (h : |b - 64| ≤ 64 / 3) :
    kinkX b = exp (-(exp (π / 32 * (b - 64)) * cos (π / 32 * (b - 64)))) := by
  unfold kinkX cylX
  rw [zag_of_abs_sub_le h]
  have e : π / 32 * b = π / 32 * (b - 64) + 2 * π := by ring
  have e' : -(π / 32 * (64 - b)) = π / 32 * (b - 64) := by ring
  rw [e', e, cos_add_two_pi]

/-- The second coordinate of the kink along the second passage. -/
theorem kinkY_of_abs_sub_le {b : ℝ} (h : |b - 64| ≤ 64 / 3) :
    kinkY b = exp (π / 32 * (b - 64)) * sin (π / 32 * (b - 64)) := by
  unfold kinkY cylY
  rw [zag_of_abs_sub_le h]
  have e : π / 32 * b = π / 32 * (b - 64) + 2 * π := by ring
  have e' : -(π / 32 * (64 - b)) = π / 32 * (b - 64) := by ring
  rw [e', e, sin_add_two_pi]

/-! ### Double points of the pieces of the kink -/

/-- Squeezing a point of the open half-plane towards the boundary line, on the side where the
first coordinate is less than `1`, does not decrease its distance from the centre of the
cylinder coordinates. -/
theorem sq_le_sq_of_exp_mul_eq {ρ θ c ρ' θ' : ℝ} (hcos : 0 ≤ ρ * cos θ) (hc0 : 0 < c)
    (hc1 : c ≤ 1) (hx : exp (-(ρ * cos θ)) * c = exp (-(ρ' * cos θ')))
    (hy : ρ * sin θ = ρ' * sin θ') : ρ ^ 2 ≤ ρ' ^ 2 := by
  have hlog : -(ρ * cos θ) + log c = -(ρ' * cos θ') := by
    have := congrArg log hx
    rwa [log_mul (exp_pos _).ne' hc0.ne', log_exp, log_exp] at this
  have hlc : log c ≤ 0 := log_nonpos hc0.le hc1
  have h1 : ρ * cos θ ≤ ρ' * cos θ' := by linarith
  have h2 : (ρ * cos θ) ^ 2 ≤ (ρ' * cos θ') ^ 2 := pow_le_pow_left₀ hcos h1 2
  have e1 := sin_sq_add_cos_sq θ
  have e2 := sin_sq_add_cos_sq θ'
  calc ρ ^ 2 = (ρ * sin θ) ^ 2 + (ρ * cos θ) ^ 2 := by
        rw [mul_pow, mul_pow, ← mul_add, e1, mul_one]
    _ ≤ (ρ' * sin θ') ^ 2 + (ρ' * cos θ') ^ 2 := by rw [hy]; linarith
    _ = ρ' ^ 2 := by rw [mul_pow, mul_pow, ← mul_add, e2, mul_one]

/-- A point of the kink close to the centre line of the cylinder coordinates, squeezed towards
the boundary line or not, is not a point of the far part of the kink. -/
theorem kink_near_ne_far {w w' c : ℝ} (hz : zag w < 3) (hz' : 3 ≤ zag w')
    (hcos : 0 < cos (π / 32 * w)) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hx : kinkX w * c = kinkX w')
    (hy : kinkY w = kinkY w') : False := by
  have hc : 0 < c := by
    rcases hc0.eq_or_lt with h | h
    · rw [← h, mul_zero] at hx
      exact absurd hx.symm (kinkX_pos w').ne'
    · exact h
  have hle : exp (-(π / 32 * zag w)) ^ 2 ≤ exp (-(π / 32 * zag w')) ^ 2 :=
    sq_le_sq_of_exp_mul_eq (θ := π / 32 * w) (θ' := π / 32 * w')
      (mul_nonneg (exp_pos _).le hcos.le) hc hc1 hx hy
  have hpi := pi_pos
  have hlt : exp (-(π / 32 * zag w')) < exp (-(π / 32 * zag w)) :=
    exp_lt_exp.2 (by nlinarith)
  have := pow_lt_pow_left₀ hlt (exp_pos _).le two_ne_zero
  linarith

/-- Two points of the far part of the kink with the same coordinates are equal. -/
theorem kink_far_far {w w' : ℝ} (h1 : 3 ≤ w) (h2 : w ≤ 61) (h1' : 3 ≤ w') (h2' : w' ≤ 61)
    (hx : kinkX w = kinkX w') (hy : kinkY w = kinkY w') : w = w' :=
  eq_of_cylX_eq_of_cylY_eq_of_abs_lt hx hy (abs_lt.2 ⟨by linarith, by linarith⟩)

/-- A point of the first passage and a point of the second passage of a piece of the kink with
the same coordinates lie before the double point of the kink, respectively not after it. -/
theorem kink_left_right {p q w w' : ℝ} (hp1 : -8 ≤ p) (hq2 : q ≤ 71)
    (hpq : p + q < 64) (hw1 : p ≤ w) (hw2 : w < 3) (hw1' : 61 < w') (hw2' : w' ≤ q)
    (hx : kinkX w * cut p q w = kinkX w' * cut p q w') (hy : kinkY w = kinkY w') :
    w ≤ 0 ∧ w' ≤ 64 := by
  have hpi := pi_pos
  have hpi' := pi_lt_d2
  have hYw : kinkY w = exp (-(π / 32 * w)) * sin (π / 32 * w) :=
    kinkY_of_abs_le (abs_le.2 ⟨by linarith, by linarith⟩)
  have hYw' : kinkY w' = exp (π / 32 * (w' - 64)) * sin (π / 32 * (w' - 64)) :=
    kinkY_of_abs_sub_le (abs_le.2 ⟨by linarith, by linarith⟩)
  have hs1 : 0 < w → 0 < kinkY w := fun h => by
    rw [hYw]
    exact mul_pos (exp_pos _) (sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith))
  have hs2 : w ≤ 0 → kinkY w ≤ 0 := fun h => by
    rw [hYw]
    exact mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le
      (sin_nonpos_of_nonpos_of_neg_pi_le (by nlinarith) (by nlinarith))
  have hs1' : 64 < w' → 0 < kinkY w' := fun h => by
    rw [hYw']
    exact mul_pos (exp_pos _) (sin_pos_of_pos_of_lt_pi (by nlinarith) (by nlinarith))
  have hs2' : w' ≤ 64 → kinkY w' ≤ 0 := fun h => by
    rw [hYw']
    exact mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le
      (sin_nonpos_of_nonpos_of_neg_pi_le (by nlinarith) (by nlinarith))
  by_contra hcon
  have hboth : 0 < w ∧ 64 < w' := by
    rw [not_and_or, not_le, not_le] at hcon
    rcases hcon with h | h
    · refine ⟨h, ?_⟩
      by_contra h'
      have := hs1 h
      have := hs2' (not_lt.1 h')
      linarith
    · refine ⟨?_, h⟩
      by_contra h'
      have := hs1' h
      have := hs2 (not_lt.1 h')
      linarith
  obtain ⟨hw0, hw0'⟩ := hboth
  rw [cut_eq_left (by linarith), cut_eq_right (by linarith)] at hx
  have hσ : Real.smoothTransition (q - w') ≤ Real.smoothTransition (w - p) :=
    Real.smoothTransition.monotone (by linarith)
  have hσ0 : 0 < Real.smoothTransition (w - p) := Real.smoothTransition.pos_of_pos (by linarith)
  have hA : exp (-(π / 32 * w)) * cos (π / 32 * w) < 1 := by
    have h1 : exp (-(π / 32 * w)) < 1 := by
      rw [exp_lt_one_iff]
      nlinarith
    have h2 : cos (π / 32 * w) ≤ 1 := cos_le_one _
    have h3 : 0 < exp (-(π / 32 * w)) := exp_pos _
    nlinarith
  have hB : 1 < exp (π / 32 * (w' - 64)) * cos (π / 32 * (w' - 64)) :=
    one_lt_exp_mul_cos (by nlinarith) (by nlinarith)
  have hXlt : kinkX w' < kinkX w := by
    rw [kinkX_of_abs_le (b := w) (abs_le.2 ⟨by linarith, by linarith⟩),
      kinkX_of_abs_sub_le (b := w') (abs_le.2 ⟨by linarith, by linarith⟩)]
    exact exp_lt_exp.2 (by linarith)
  have hσ' : 0 < Real.smoothTransition (q - w') := by
    by_contra h
    have h0 : Real.smoothTransition (q - w') = 0 :=
      le_antisymm (not_lt.1 h) (Real.smoothTransition.nonneg _)
    rw [h0, mul_zero] at hx
    exact absurd hx (mul_pos (kinkX_pos w) hσ0).ne'
  have hlt : kinkX w' * Real.smoothTransition (q - w') <
      kinkX w * Real.smoothTransition (w - p) :=
    calc kinkX w' * Real.smoothTransition (q - w') < kinkX w * Real.smoothTransition (q - w') :=
          mul_lt_mul_of_pos_right hXlt hσ'
      _ ≤ kinkX w * Real.smoothTransition (w - p) :=
          mul_le_mul_of_nonneg_left hσ (kinkX_pos w).le
  linarith

/-- **The double points of a piece of the kink.**  Two parameters of a piece of the kink,
squeezed to the boundary line at its two ends, give the same point of the half-plane only if
they are equal, or one of them lies before the first passage through the double point of the
kink and the other one on the second passage, not after the double point. -/
theorem kink_eq_cases {p q : ℝ} (hp1 : -8 ≤ p) (hp2 : p ≤ 1 / 2) (hq1 : 63 ≤ q) (hq2 : q ≤ 71)
    (hpq : p + q < 64) {w w' : ℝ} (hw : w ∈ Icc p q) (hw' : w' ∈ Icc p q)
    (hx : kinkX w * cut p q w = kinkX w' * cut p q w') (hy : kinkY w = kinkY w') :
    w = w' ∨ (w ≤ 0 ∧ 61 < w' ∧ w' ≤ 64) ∨ (w' ≤ 0 ∧ 61 < w ∧ w ≤ 64) := by
  have hpi := pi_pos
  have hnear : ∀ x, p ≤ x → x ≤ q → x < 3 ∨ 61 < x → zag x < 3 ∧ 0 < cos (π / 32 * x) := by
    intro x hx1 hx2 hx
    rcases hx with h | h
    · rw [zag_of_abs_le (abs_le.2 ⟨by linarith, by linarith⟩)]
      exact ⟨h, cos_pos_of_mem_Ioo ⟨by nlinarith, by nlinarith⟩⟩
    · rw [zag_of_abs_sub_le (abs_le.2 ⟨by linarith, by linarith⟩)]
      have e : π / 32 * x = π / 32 * (x - 64) + 2 * π := by ring
      rw [e, cos_add_two_pi]
      exact ⟨by linarith, cos_pos_of_mem_Ioo ⟨by nlinarith, by nlinarith⟩⟩
  have hfar : ∀ x, 3 ≤ x → x ≤ 61 → 3 ≤ zag x ∧ cut p q x = 1 := fun x h1 h2 =>
    ⟨three_le_zag h1 h2, cut_eq_one (by linarith) (by linarith)⟩
  rcases lt_or_ge w 3 with h3 | h3
  · rcases lt_or_ge w' 3 with h3' | h3'
    · exact Or.inl (strictMonoOn_kinkY_left.injOn ⟨by linarith [hw.1], h3.le⟩
        ⟨by linarith [hw'.1], h3'.le⟩ hy)
    · rcases le_or_gt w' 61 with h61' | h61'
      · exfalso
        obtain ⟨hz', hc'⟩ := hfar w' h3' h61'
        rw [hc', mul_one] at hx
        obtain ⟨hz, hcos⟩ := hnear w hw.1 hw.2 (Or.inl h3)
        exact kink_near_ne_far hz hz' hcos (cut_nonneg _ _ _) (cut_le_one _ _ _) hx hy
      · obtain ⟨h0, h64⟩ := kink_left_right hp1 hq2 hpq hw.1 h3 h61' hw'.2 hx hy
        exact Or.inr (Or.inl ⟨h0, h61', h64⟩)
  · rcases le_or_gt w 61 with h61 | h61
    · obtain ⟨hz, hc⟩ := hfar w h3 h61
      rw [hc, mul_one] at hx
      rcases lt_or_ge w' 3 with h3' | h3'
      · exfalso
        obtain ⟨hz', hcos'⟩ := hnear w' hw'.1 hw'.2 (Or.inl h3')
        exact kink_near_ne_far hz' hz hcos' (cut_nonneg _ _ _) (cut_le_one _ _ _) hx.symm hy.symm
      · rcases le_or_gt w' 61 with h61' | h61'
        · rw [(hfar w' h3' h61').2, mul_one] at hx
          exact Or.inl (kink_far_far h3 h61 h3' h61' hx hy)
        · exfalso
          obtain ⟨hz', hcos'⟩ := hnear w' hw'.1 hw'.2 (Or.inr h61')
          exact kink_near_ne_far hz' hz hcos' (cut_nonneg _ _ _) (cut_le_one _ _ _) hx.symm
            hy.symm
    · rcases lt_or_ge w' 3 with h3' | h3'
      · obtain ⟨h0, h64⟩ := kink_left_right hp1 hq2 hpq hw'.1 h3' h61 hw.2 hx.symm hy.symm
        exact Or.inr (Or.inr ⟨h0, h61, h64⟩)
      · rcases le_or_gt w' 61 with h61' | h61'
        · exfalso
          obtain ⟨hz', hc'⟩ := hfar w' h3' h61'
          rw [hc', mul_one] at hx
          obtain ⟨hz, hcos⟩ := hnear w hw.1 hw.2 (Or.inr h61)
          exact kink_near_ne_far hz hz' hcos (cut_nonneg _ _ _) (cut_le_one _ _ _) hx hy
        · exact Or.inl (strictMonoOn_kinkY_right.injOn ⟨h61.le, by linarith [hw.2]⟩
            ⟨h61'.le, by linarith [hw'.2]⟩ hy)

/-! ### Heights -/

/-- A point of the kink before its first passage through the double point lies at least `1`
higher than a point of the second passage which is not after the double point. -/
theorem one_le_kinkH_sub {w w' : ℝ} (h1 : -8 ≤ w) (h2 : w ≤ 0) (h1' : 61 < w') (h2' : w' ≤ 64) :
    1 ≤ kinkH w - kinkH w' := by
  unfold kinkH
  rw [zag_of_abs_le (abs_le.2 ⟨by linarith, by linarith⟩),
    zag_of_abs_sub_le (abs_le.2 ⟨by linarith, by linarith⟩),
    hill_of_one_le (x := w - 64) (by rw [abs_of_nonpos (by linarith)]; linarith),
    hill_of_one_le (x := w') (by rw [abs_of_nonneg (by linarith)]; linarith)]
  have ha := half_le_hill_add_abs w
  have hb := half_le_hill_add_abs (w' - 64)
  rw [abs_of_nonpos h2] at ha
  rw [abs_of_nonpos (by linarith)] at hb
  linarith

/-- The first end of a piece of the kink lies more than `1/2` higher than its last end. -/
theorem half_lt_kinkH_slide {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    1 / 2 < kinkH (slideP τ) - kinkH (slideQ τ) := by
  obtain ⟨h0, h1⟩ := hτ
  unfold kinkH slideP slideQ
  rw [zag_of_abs_le (abs_le.2 ⟨by linarith, by linarith⟩),
    zag_of_abs_sub_le (abs_le.2 ⟨by linarith, by linarith⟩),
    hill_of_one_le (x := -8 + 17 / 2 * τ - 64) (by rw [abs_of_nonpos (by linarith)]; linarith),
    hill_of_one_le (x := 71 - 8 * τ) (by rw [abs_of_nonneg (by linarith)]; linarith)]
  have ha := hill_nonneg (-8 + 17 / 2 * τ)
  have hb := hill_nonneg (71 - 8 * τ - 64)
  rcases h1.eq_or_lt with h | h
  · have hpos : 0 < hill (-8 + 17 / 2 * τ) := hill_pos_iff.2 (by rw [h]; norm_num)
    linarith
  · linarith

/-! ### The pieces of the kink as tangles -/

variable {L : Type*}

/-- (S1) Every piece of the kink between the parameters `slideP τ` and `slideQ τ`, `0 ≤ τ ≤ 1`,
cut off so as to end on the boundary line, is a boundary tangle with one rectangle. -/
theorem isTangleParam_kinkBand {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary (EuclideanHalfSpace 2)) (fun i : Fin 0 => i.elim0)
      (fun _ : Fin 1 => ribbonBand kinkX kinkY kinkH (slideP τ) (slideQ τ)) := by
  have hp1 : -8 ≤ slideP τ := by unfold slideP; linarith [hτ.1]
  have hp2 : slideP τ ≤ 1 / 2 := by unfold slideP; linarith [hτ.2]
  have hq1 : 63 ≤ slideQ τ := by unfold slideQ; linarith [hτ.2]
  have hq2 : slideQ τ ≤ 71 := by unfold slideQ; linarith [hτ.1]
  have hpq : slideP τ + slideQ τ < 64 := by unfold slideP slideQ; linarith [hτ.2]
  refine isTangleParam_ribbonBand (m := 1) (X := fun _ => kinkX) (Y := fun _ => kinkY)
    (H := fun _ => kinkH) (p := fun _ => slideP τ) (q := fun _ => slideQ τ)
    (fun _ => contDiff_kinkX) (fun _ => kinkX_pos) (fun _ => contDiff_kinkY)
    (fun _ => contDiff_kinkH) (fun _ => by linarith) ?_ ?_ ?_
    (fun _ => ⟨pt_mem_boundary_iff.2 le_rfl, pt_mem_boundary_iff.2 le_rfl⟩) _
  · intro _ w hw
    exact deriv_kinkX_mul_cut_ne_zero_or hp1 hp2 hq1 hq2 hw
  · intro j j' w hw w' hw' hx hy
    rcases kink_eq_cases hp1 hp2 hq1 hq2 hpq hw hw' hx hy with h | ⟨h0, h61, h64⟩ | ⟨h0, h61, h64⟩
    · exact Or.inl ⟨Subsingleton.elim _ _, h⟩
    · right
      have := one_le_kinkH_sub (by linarith [hw.1]) h0 h61 h64
      rw [abs_of_nonneg (by linarith)]
      linarith
    · right
      have := one_le_kinkH_sub (by linarith [hw'.1]) h0 h61 h64
      rw [abs_sub_comm, abs_of_nonneg (by linarith)]
      linarith
  · intro j j' w hw w' hw'
    have hend := half_lt_kinkH_slide hτ
    rcases hw with rfl | rfl <;> rcases hw' with rfl | rfl
    · exact Or.inl ⟨Subsingleton.elim _ _, rfl⟩
    · right
      rw [abs_of_pos (by linarith)]
      exact hend
    · right
      rw [abs_sub_comm, abs_of_pos (by linarith)]
      exact hend
    · exact Or.inl ⟨Subsingleton.elim _ _, rfl⟩

/-- The piece of the kink at the time `τ` of the slide, as a stated tangle. -/
def kinkTangle {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) (μ ν : L) :
    StatedTangle (𝓡∂ 2) ((𝓡∂ 2).boundary (EuclideanHalfSpace 2)) L :=
  arcTangle (isTangleParam_kinkBand hτ) μ ν

/-- The bands of the pieces of the kink depend smoothly on the time of the slide and on the
point of the band. -/
theorem contMDiff_kinkFamily :
    ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ (fun x : ℝ × ℝ × ℝ =>
      ribbonBand kinkX kinkY kinkH (slideP x.1) (slideQ x.1) x.2) := by
  have hP : ContDiff ℝ ∞ (fun x : ℝ × ℝ × ℝ => slideP x.1) := by unfold slideP; fun_prop
  have hQ : ContDiff ℝ ∞ (fun x : ℝ × ℝ × ℝ => slideQ x.1) := by unfold slideQ; fun_prop
  have hw : ContDiff ℝ ∞ (fun x : ℝ × ℝ × ℝ => param (slideP x.1) (slideQ x.1) x.2.1) := by
    unfold param
    exact hP.add ((hQ.sub hP).mul (contDiff_fst.comp contDiff_snd))
  have hcut : ContDiff ℝ ∞ (fun x : ℝ × ℝ × ℝ =>
      cut (slideP x.1) (slideQ x.1) (param (slideP x.1) (slideQ x.1) x.2.1)) := by
    unfold cut
    exact (Real.smoothTransition.contDiff.comp (hw.sub hP)).mul
      (Real.smoothTransition.contDiff.comp (hQ.sub hw))
  have hx : ContDiff ℝ ∞ (fun x : ℝ × ℝ × ℝ =>
      kinkX (param (slideP x.1) (slideQ x.1) x.2.1) *
        cut (slideP x.1) (slideQ x.1) (param (slideP x.1) (slideQ x.1) x.2.1)) :=
    (contDiff_kinkX.comp hw).mul hcut
  have hy : ContDiff ℝ ∞ (fun x : ℝ × ℝ × ℝ =>
      kinkY (param (slideP x.1) (slideQ x.1) x.2.1)) := contDiff_kinkY.comp hw
  have hz : ContDiff ℝ ∞ (fun x : ℝ × ℝ × ℝ =>
      kinkH (param (slideP x.1) (slideQ x.1) x.2.1) + 1 / 4 * x.2.2) :=
    (contDiff_kinkH.comp hw).add (contDiff_const.mul (contDiff_snd.comp contDiff_snd))
  rw [← contMDiffOn_univ]
  exact HalfPlaneBand.contMDiffOn_band hx.contDiffOn hy.contDiffOn hz.contDiffOn
    fun x _ => mul_nonneg (kinkX_pos _).le (cut_nonneg _ _ _)

/-- (S2) The slide: the kink is isotopic to its last piece. -/
theorem isotopic_kinkTangle (μ ν : L) :
    (kinkTangle (τ := 0) ⟨le_rfl, zero_le_one⟩ μ ν).IsotopicB
      (kinkTangle (τ := 1) ⟨zero_le_one, le_rfl⟩ μ ν) :=
  ⟨0, 1, fun _ i => i.elim0, fun u _ => ribbonBand kinkX kinkY kinkH (slideP u) (slideQ u),
    fun _ b => bif b then ν else μ,
    ⟨fun i => i.elim0, fun _ => contMDiff_kinkFamily.contMDiffOn⟩,
    fun _ hu => isTangleParam_kinkBand hu, rfl, rfl⟩

/-- (S3) The last piece of the kink has no double point. -/
theorem injOn_kinkCurve_one : InjOn (curve kinkX kinkY (slideP 1) (slideQ 1)) (Icc 0 1) := by
  have hp : slideP 1 = 1 / 2 := by unfold slideP; norm_num
  have hq : slideQ 1 = 63 := by unfold slideQ; norm_num
  rw [hp, hq]
  intro t ht t' ht' e
  have e0 := congrArg (fun y : EuclideanHalfSpace 2 => y.val 0) e
  have e1 := congrArg (fun y : EuclideanHalfSpace 2 => y.val 1) e
  simp only [curve_val_zero (fun w => (kinkX_pos w).le), curve_val_one] at e0 e1
  have hw := param_mem_Icc (p := 1 / 2) (q := 63) (by norm_num) ht
  have hw' := param_mem_Icc (p := 1 / 2) (q := 63) (by norm_num) ht'
  rcases kink_eq_cases (by norm_num) le_rfl le_rfl (by norm_num) (by norm_num) hw hw' e0 e1
    with h | ⟨h0, -, -⟩ | ⟨h0, -, -⟩
  · exact param_injective (by norm_num) h
  · linarith [hw.1]
  · linarith [hw'.1]

end Skein.BoundaryKink
