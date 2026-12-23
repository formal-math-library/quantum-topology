/-
The inverse velocity of the conformal map onto a straight rectangle.
-/
import Canon.Lemmas.Published5.StraightRectangle.Ends

/-!
# The slowness of the straight rectangle

The strip `0 ≤ re z ≤ 1` with the points `0` and `i h` marked on its edge goes conformally onto a
rectangle with straight edges, the two ends and the marked points to its vertices.  The velocity of
this map in the direction of the time is the inverse of a square root of
`sin (π z / 2) sin (π (z - i h) / 2)`.

## Main definitions

* `Published5.StraightRectangle.slowness`: this square root.
-/

open scoped ContDiff Real
open Set Complex
open HeegaardFloer hiding halfPlanePoint
open FarFloer.ContactIndependence (halfPlanePoint)

noncomputable section

namespace Published5.StraightRectangle

/-- The square root of `sin (π z / 2)`. -/
def rootSin (z : ℂ) : ℂ := cexp (Complex.log (sin (π / 2 * z)) / 2)

/-- The square root of `sin (π z / 2) sin (π (z - i h) / 2)`: the inverse of the velocity `∂m/∂t` of
the map `m` onto the straight rectangle. -/
def slowness (h : ℝ) (z : ℂ) : ℂ := rootSin z * rootSin (z - h * I)

theorem sin_re_im (z : ℂ) :
    (sin (π / 2 * z)).re = Real.sin (π / 2 * z.re) * Real.cosh (π / 2 * z.im) ∧
      (sin (π / 2 * z)).im = Real.cos (π / 2 * z.re) * Real.sinh (π / 2 * z.im) := by
  have h1 : (π / 2 * z : ℂ).re = π / 2 * z.re := by simp
  have h2 : (π / 2 * z : ℂ).im = π / 2 * z.im := by simp
  have e : sin (π / 2 * z) = ((Real.sin (π / 2 * z.re) * Real.cosh (π / 2 * z.im) : ℝ) : ℂ) +
      ((Real.cos (π / 2 * z.re) * Real.sinh (π / 2 * z.im) : ℝ) : ℂ) * I := by
    rw [sin_eq, h1, h2]
    push_cast
    ring
  rw [e]
  simp only [add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im]
  constructor <;> ring

/-- In the closed strip off the origin the sine lies off the cut of the root. -/
theorem sin_mem_slitPlane {z : ℂ} (hz : z.re ∈ Icc (0 : ℝ) 1) (h0 : z ≠ 0) :
    sin (π / 2 * z) ∈ slitPlane := by
  have hπ := Real.pi_pos
  rw [mem_slitPlane_iff, (sin_re_im z).1, (sin_re_im z).2]
  rcases hz.1.eq_or_lt with h | h
  · right
    rw [← h, mul_zero, Real.cos_zero, one_mul]
    exact fun hs => h0 (Complex.ext h.symm
      (by simpa [Real.pi_ne_zero] using Real.sinh_eq_zero.1 hs))
  · left
    exact mul_pos (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [hz.2]))
      (Real.cosh_pos _)

theorem rootSin_sq {z : ℂ} (hz : z.re ∈ Icc (0 : ℝ) 1) (h0 : z ≠ 0) :
    rootSin z ^ 2 = sin (π / 2 * z) := by
  rw [rootSin, ← Complex.exp_nat_mul, Nat.cast_ofNat, mul_div_cancel₀ _ two_ne_zero,
    Complex.exp_log (slitPlane_ne_zero (sin_mem_slitPlane hz h0))]

theorem analyticAt_rootSin {z : ℂ} (hz : z.re ∈ Icc (0 : ℝ) 1) (h0 : z ≠ 0) :
    AnalyticAt ℂ rootSin z :=
  ((((differentiable_sin.analyticAt _).comp (analyticAt_const.mul analyticAt_id)).clog
    (sin_mem_slitPlane hz h0)).div_const).cexp

/-- The root of a positive multiple. -/
theorem exp_log_mul_div {r : ℝ} (hr : 0 < r) {x : ℂ} (hx : x ≠ 0) :
    cexp (Complex.log (r * x) / 2) =
      (Real.exp (Real.log r / 2) : ℂ) * cexp (Complex.log x / 2) := by
  rw [Complex.log_ofReal_mul hr hx, add_div, Complex.exp_add]
  push_cast
  rfl

/-- On the right edge the root is positive. -/
theorem exists_rootSin_right (t : ℝ) : ∃ r : ℝ, 0 < r ∧ rootSin ((1 : ℝ) + t * I) = r := by
  have hc := Real.cosh_pos (π / 2 * t)
  have e : sin (π / 2 * ((1 : ℝ) + t * I)) = (Real.cosh (π / 2 * t) : ℝ) * 1 := by
    obtain ⟨h1, h2⟩ := sin_re_im ((1 : ℝ) + t * I)
    have a1 : ((1 : ℝ) + t * I : ℂ).re = 1 := by simp
    have a2 : ((1 : ℝ) + t * I : ℂ).im = t := by simp
    rw [a1, a2, mul_one] at h1 h2
    rw [mul_one]
    exact Complex.ext (h1.trans (by rw [Real.sin_pi_div_two, one_mul, ofReal_re]))
      (h2.trans (by rw [Real.cos_pi_div_two, zero_mul, ofReal_im]))
  refine ⟨_, Real.exp_pos (Real.log (Real.cosh (π / 2 * t)) / 2), ?_⟩
  rw [rootSin, e, exp_log_mul_div hc one_ne_zero, Complex.log_one, zero_div, Complex.exp_zero,
    mul_one]

/-- On the left edge above the origin the root has the argument `π / 4`, below it the opposite. -/
theorem exists_rootSin_left {t : ℝ} : (0 < t → ∃ r : ℝ, 0 < r ∧ rootSin (t * I) =
      r * cexp (π / 4 * I)) ∧
    (t < 0 → ∃ r : ℝ, 0 < r ∧ rootSin (t * I) = r * cexp (-(π / 4 * I))) := by
  have hπ := Real.pi_pos
  have e : sin (π / 2 * (t * I)) = (Real.sinh (π / 2 * t) : ℝ) * I := by
    obtain ⟨h1, h2⟩ := sin_re_im (t * I)
    have a1 : (t * I : ℂ).re = 0 := by simp
    have a2 : (t * I : ℂ).im = t := by simp
    rw [a1, a2, mul_zero] at h1 h2
    exact Complex.ext (h1.trans (by rw [Real.sin_zero, zero_mul, re_ofReal_mul, I_re, mul_zero]))
      (h2.trans (by rw [Real.cos_zero, one_mul, im_ofReal_mul, I_im, mul_one]))
  constructor <;> intro ht
  · refine ⟨_, Real.exp_pos (Real.log (Real.sinh (π / 2 * t)) / 2), ?_⟩
    rw [rootSin, e, exp_log_mul_div (Real.sinh_pos_iff.2 (by positivity)) I_ne_zero, log_I]
    congr 2
    ring
  · refine ⟨_, Real.exp_pos (Real.log (-Real.sinh (π / 2 * t)) / 2), ?_⟩
    rw [rootSin, e, show ((Real.sinh (π / 2 * t) : ℝ) : ℂ) * I =
      ((-Real.sinh (π / 2 * t) : ℝ) : ℂ) * -I by push_cast; ring, exp_log_mul_div
      (neg_pos.2 (Real.sinh_neg_iff.2 (by nlinarith))) (neg_ne_zero.2 I_ne_zero), log_neg_I]
    congr 2
    ring

theorem slowness_ne_zero (h : ℝ) (z : ℂ) : slowness h z ≠ 0 :=
  mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)

/-- The point of the plane with the coordinates `p`. -/
abbrev pt (p : ℝ × ℝ) : ℂ := equivRealProdCLM.symm p

theorem pt_eq (p : ℝ × ℝ) : pt p = p.1 + p.2 * I :=
  equivRealProdCLM_symm_apply p

variable {h : ℝ} {p : ℝ × ℝ}

/-- Off the marked points the factors of the slowness are regular. -/
theorem pt_mem (hp : p ∈ strip \ {(0, 0), (0, h)}) :
    ((pt p).re ∈ Icc (0 : ℝ) 1 ∧ pt p ≠ 0) ∧
      (pt p - h * I).re ∈ Icc (0 : ℝ) 1 ∧ pt p - h * I ≠ 0 := by
  obtain ⟨⟨h1, -⟩, h2⟩ := hp
  have e1 : (pt p).re = p.1 := by simp [pt]
  have e2 : (pt p).im = p.2 := by simp [pt]
  refine ⟨⟨by rwa [e1], fun h0 => h2 (Or.inl ?_)⟩, by simpa [e1] using h1, fun h0 => h2 (Or.inr ?_)⟩
  · exact Prod.ext (by rw [← e1, h0]; rfl) (by rw [← e2, h0]; rfl)
  · rw [sub_eq_zero] at h0
    exact Prod.ext (by rw [← e1, h0]; simp) (by rw [← e2, h0]; simp)

/-- The slowness is holomorphic up to the edges. -/
theorem analyticAt_slowness (hp : p ∈ strip \ {(0, 0), (0, h)}) :
    AnalyticAt ℂ (slowness h) (pt p) := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := pt_mem hp
  exact (analyticAt_rootSin h1 h2).mul (AnalyticAt.comp (f := fun z => z - h * I)
    (analyticAt_rootSin h3 h4) (analyticAt_id.sub analyticAt_const))

/-- The square of the slowness in terms of the half plane point. -/
theorem slowness_sq (hp : p ∈ strip \ {(0, 0), (0, h)}) :
    slowness h (pt p) ^ 2 = ((Real.exp (π * h / 2) + (Real.exp (π * h / 2) : ℂ)⁻¹) -
      (Real.exp (π * h / 2) * halfPlanePoint p +
        (Real.exp (π * h / 2) : ℂ)⁻¹ * (halfPlanePoint p)⁻¹)) / 4 := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := pt_mem hp
  rw [slowness, mul_pow, rootSin_sq h1 h2, rootSin_sq h3 h4, Complex.sin, Complex.sin]
  set E := cexp (π / 2 * pt p * I) with hE
  have e1 : cexp (-(π / 2 * pt p) * I) = E⁻¹ := by rw [hE, ← Complex.exp_neg]; ring_nf
  have e2 : cexp (π / 2 * (pt p - h * I) * I) = E * Real.exp (π * h / 2) := by
    rw [hE, ofReal_exp, ← Complex.exp_add]
    congr 1
    push_cast
    linear_combination (-(π * h / 2 : ℂ)) * I_mul_I
  have e3 : cexp (-(π / 2 * (pt p - h * I)) * I) = (E * Real.exp (π * h / 2))⁻¹ := by
    rw [← e2, ← Complex.exp_neg]
    ring_nf
  have e4 : halfPlanePoint p = E ^ 2 := by
    rw [hE, ← Complex.exp_nat_mul, halfPlanePoint]
    congr 1
    rw [pt_eq]
    push_cast
    ring
  have hE0 : E ≠ 0 := Complex.exp_ne_zero _
  have ha : (Real.exp (π * h / 2) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.exp_pos _).ne'
  rw [e1, e2, e3, e4]
  field_simp
  linear_combination (4 * (1 - E ^ 2) * (1 - E ^ 2 * Real.exp (π * h / 2) ^ 2)) * I_sq

/-- On the right edge the slowness is positive. -/
theorem exists_slowness_right (h t : ℝ) : ∃ r : ℝ, 0 < r ∧ slowness h (pt (1, t)) = r := by
  obtain ⟨r, hr, e⟩ := exists_rootSin_right t
  obtain ⟨r', hr', e'⟩ := exists_rootSin_right (t - h)
  refine ⟨r * r', mul_pos hr hr', ?_⟩
  rw [slowness, pt_eq, show (((1 : ℝ), t).1 + ((1 : ℝ), t).2 * I - h * I : ℂ) =
    (1 : ℝ) + ((t - h : ℝ) : ℂ) * I by push_cast; ring, e', show (((1 : ℝ), t).1 +
      ((1 : ℝ), t).2 * I : ℂ) = (1 : ℝ) + t * I from rfl, e, ofReal_mul]

/-- On the left edge the slowness is positive between the marked points, a positive multiple of `i`
above and of `-i` below them. -/
theorem exists_slowness_left (hh : 0 < h) (t : ℝ) :
    (0 < t → t < h → ∃ r : ℝ, 0 < r ∧ slowness h (pt (0, t)) = r) ∧
      (h < t → ∃ r : ℝ, 0 < r ∧ slowness h (pt (0, t)) = r * I) ∧
      (t < 0 → ∃ r : ℝ, 0 < r ∧ slowness h (pt (0, t)) = -(r * I)) := by
  have e1 : pt (0, t) = t * I := by simp [pt_eq]
  have e2 : pt (0, t) - h * I = ((t - h : ℝ) : ℂ) * I := by rw [e1]; push_cast; ring
  have q1 : cexp (π / 4 * I) * cexp (π / 4 * I) = I := by
    rw [← Complex.exp_add, ← add_mul, show (π / 4 + π / 4 : ℂ) = π / 2 by ring,
      exp_pi_div_two_mul_I]
  have q2 : cexp (π / 4 * I) * cexp (-(π / 4 * I)) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have q3 : cexp (-(π / 4 * I)) * cexp (-(π / 4 * I)) = -I := by
    rw [← Complex.exp_add, ← neg_add, Complex.exp_neg, Complex.exp_add, q1, inv_I]
  rw [slowness, e2, e1]
  refine ⟨fun h1 h2 => ?_, fun h1 => ?_, fun h1 => ?_⟩
  · obtain ⟨r, hr, e⟩ := exists_rootSin_left.1 h1
    obtain ⟨r', hr', e'⟩ := exists_rootSin_left.2 (sub_neg.2 h2)
    exact ⟨r * r', mul_pos hr hr', by rw [e, e', ofReal_mul]; linear_combination (r * r' : ℂ) * q2⟩
  · obtain ⟨r, hr, e⟩ := exists_rootSin_left.1 (hh.trans h1)
    obtain ⟨r', hr', e'⟩ := exists_rootSin_left.1 (sub_pos.2 h1)
    exact ⟨r * r', mul_pos hr hr', by rw [e, e', ofReal_mul]; linear_combination (r * r' : ℂ) * q1⟩
  · obtain ⟨r, hr, e⟩ := exists_rootSin_left.2 h1
    obtain ⟨r', hr', e'⟩ := exists_rootSin_left.2 (show t - h < 0 by linarith)
    exact ⟨r * r', mul_pos hr hr', by rw [e, e', ofReal_mul]; linear_combination (r * r' : ℂ) * q3⟩

end Published5.StraightRectangle

end
