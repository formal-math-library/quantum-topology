/-
A family of knots along a rounded rectangle and the spheres that they sweep out.
-/
import Canon.Knot.Basic
import Canon.SurfaceKnot.Basic
import Canon.Lemmas.SurfaceKnot.RoundedRectangle
import Canon.Lemmas.Manifold.SphereIsometry
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Analysis.Calculus.Deriv.Pi

/-!
# Knots along a rounded rectangle

The knot `rectangleKnot b d` runs along a rounded rectangle in the plane `y = 0` with the top side
at height `2`; the top leaves the plane by a hump of height `b` and the lower part is dropped by
`d`.  For `|b| ≤ 1/4` the sphere `spunSphere b` is swept out by it when the half-space turns once
about its boundary plane while the hump makes one turn about the top side.

## Main definitions

* `SurfaceKnot.RoundedRectangle.rectangleKnot`, `SurfaceKnot.RoundedRectangle.spunSphere`.
-/

noncomputable section

namespace SurfaceKnot.RoundedRectangle

open Real Filter Set Manifold
open scoped Topology ContDiff Manifold

attribute [local instance] fact_finrank_euclideanSpace_succ

/-- The drop of the lower part. -/
def drop (u : ℝ) : ℝ := 1 - cutOff (3 / 10) (3 / 5) u

/-- The shape of the hump, as a function of the square of the height parameter. -/
def swell (u : ℝ) : ℝ := cutOff (81 / 100) 1 u

/-- The shape of the hump on the top side alone. -/
def hump (q : ℝ) : ℝ := swell (q ^ 2) * cutOff (-(1 / 2)) (1 / 2) q

/-- A point of the rectangle, from the cosine and the sine. -/
def rectangle (b d p q : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[-xProfile p, b * hump q, q * zWeight (q ^ 2) - d * drop (q ^ 2)]

/-- The rectangle as a curve. -/
def rectangleCurve (b d t : ℝ) : EuclideanSpace ℝ (Fin 3) := rectangle b d (cos t) (sin t)

/-- The hump is trivial off the top. -/
theorem swell_eq_zero {u : ℝ} (h : u ≤ 81 / 100) : swell u = 0 := cutOff_eq_zero (by norm_num) h

/-- There is no drop at the top. -/
theorem drop_eq_zero {u : ℝ} (h : 3 / 5 ≤ u) : drop u = 0 := by
  rw [drop, cutOff_eq_one (by norm_num) h, sub_self]

/-- The drop is between `0` and `1`. -/
theorem drop_nonneg (u : ℝ) : 0 ≤ drop u := sub_nonneg.2 (smoothTransition.le_one _)

/-- The drop is total near the bottom. -/
theorem drop_eq_one {u : ℝ} (h : u ≤ 3 / 10) : drop u = 1 := by
  rw [drop, cutOff_eq_zero (by norm_num) h, sub_zero]

/-- On the top the hump is its shape. -/
theorem hump_of_nonneg {q : ℝ} (h : 0 ≤ q) : hump q = swell (q ^ 2) := by
  rcases le_or_gt (1 / 2) q with hq | hq
  · rw [hump, cutOff_eq_one (by norm_num) hq, mul_one]
  · rw [hump, swell_eq_zero (by nlinarith), zero_mul]

/-- The hump is trivial on the lower half. -/
theorem hump_of_nonpos {q : ℝ} (h : q ≤ 0) : hump q = 0 := by
  rcases le_or_gt q (-(1 / 2)) with hq | hq
  · rw [hump, cutOff_eq_zero (by norm_num) hq, mul_zero]
  · rw [hump, swell_eq_zero (by nlinarith), zero_mul]

/-- Two points of the circle with the same place on the rectangle are equal. -/
theorem rectangle_injective {b d p q p' q' : ℝ} (h : p ^ 2 + q ^ 2 = 1)
    (h' : p' ^ 2 + q' ^ 2 = 1) (e : rectangle b d p q = rectangle b d p' q') :
    p = p' ∧ q = q' := by
  have e0 : xProfile p = xProfile p' := by
    simpa [rectangle] using congrArg (fun z : EuclideanSpace ℝ (Fin 3) => z 0) e
  have e2 : q * zWeight (q ^ 2) - d * drop (q ^ 2) = q' * zWeight (q' ^ 2) - d * drop (q' ^ 2) :=
    congrArg (fun z : EuclideanSpace ℝ (Fin 3) => z 2) e
  rcases eq_or_flat_of_xProfile_eq e0 with rfl | ⟨hp, hp', hs⟩
  · have hq : q ^ 2 = q' ^ 2 := by linarith
    rw [hq] at e2
    exact ⟨rfl, mul_right_cancel₀ (zWeight_pos _).ne' (sub_left_inj.1 e2)⟩
  · rw [zWeight_of_le (by linarith), zWeight_of_le (by linarith), drop_eq_one (by linarith),
      drop_eq_one (by linarith)] at e2
    have hq : q = q' := by linarith
    subst hq
    refine ⟨?_, rfl⟩
    rcases mul_eq_zero.1 (show (p - p') * (p + p') = 0 by linear_combination h - h') with h0 | h0
    · linarith
    · have : p' = -p := by linarith
      subst this
      nlinarith

/-- The curve is smooth. -/
theorem contDiff_rectangleCurve (b d : ℝ) : ContDiff ℝ ∞ (rectangleCurve b d) := by
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i
  · exact (contDiff_xProfile.comp contDiff_cos).neg
  · exact contDiff_const.mul ((((contDiff_cutOff _ _).comp (contDiff_id.pow 2)).mul
      (contDiff_cutOff _ _)).comp contDiff_sin)
  · exact (contDiff_sin.mul (contDiff_zWeight.comp (contDiff_sin.pow 2))).sub
      (contDiff_const.mul ((contDiff_const.sub (contDiff_cutOff _ _)).comp (contDiff_sin.pow 2)))

/-- The curve is regular. -/
theorem deriv_rectangleCurve_ne_zero (b d t : ℝ) : deriv (rectangleCurve b d) t ≠ 0 := by
  intro h
  have hd := ((contDiff_rectangleCurve b d).differentiable (by simp) t).hasDerivAt
  rw [h] at hd
  have h0 : HasDerivAt (fun s => -xProfile (cos s)) 0 t :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.comp_hasDerivAt t hd
  have h2 : HasDerivAt (fun s => sin s * zWeight (sin s ^ 2) - d * drop (sin s ^ 2)) 0 t :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.comp_hasDerivAt t hd
  have hsq := sin_sq_add_cos_sq t
  by_cases hc : cos t ^ 2 < 9 / 10
  · have e := h0.unique
      (((contDiff_xProfile.differentiable (by simp) (cos t)).hasDerivAt.comp t
        (hasDerivAt_cos t)).neg)
    have hs : sin t = 0 := by
      rcases mul_eq_zero.1 (neg_eq_zero.1 e.symm) with h' | h'
      · exact absurd h' (deriv_xProfile_pos hc).ne'
      · linarith
    rw [hs] at hsq
    nlinarith
  · rw [not_lt] at hc
    have hs : sin t ^ 2 < 3 / 10 := by linarith
    have e : (fun s => sin s * zWeight (sin s ^ 2) - d * drop (sin s ^ 2)) =ᶠ[𝓝 t]
        fun s => sin s * 2 - d := by
      filter_upwards [(continuous_sin.pow 2).continuousAt.eventually_lt continuousAt_const hs]
        with s hs
      rw [zWeight_of_le (show sin s ^ 2 ≤ 3 / 10 from hs.le),
        drop_eq_one (show sin s ^ 2 ≤ 3 / 10 from hs.le), mul_one]
    have := (h2.congr_of_eventuallyEq e.symm).unique (((hasDerivAt_sin t).mul_const 2).sub_const d)
    have hc0 : cos t = 0 := by linarith
    rw [hc0] at hc
    norm_num at hc

/-- The knot along the rectangle. -/
def rectangleKnot (b d : ℝ) :
    Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 :=
  Knot.Link.ofContDiff (fun _ => rectangleCurve b d) (fun _ => contDiff_rectangleCurve b d)
    (fun _ t => by simp [rectangleCurve])
    (fun _ => deriv_rectangleCurve_ne_zero b d)
    (fun i j s t h => by
      refine ⟨Subsingleton.elim i j, ?_⟩
      obtain ⟨hc, hs⟩ := rectangle_injective (cos_sq_add_sin_sq s) (cos_sq_add_sin_sq t) h
      have hone : cos (s - t) = 1 := by rw [cos_sub, hc, hs]; nlinarith [sin_sq_add_cos_sq t]
      obtain ⟨k, hk⟩ := (cos_eq_one_iff _).1 hone
      exact ⟨k, hk.symm⟩)

/-- The knot is the curve. -/
theorem rectangleKnot_apply (b d t : ℝ) :
    rectangleKnot b d 0 t = rectangle b d (cos t) (sin t) := rfl

/-- The middle third of `[0, π]` is where the cosine is less than `1/2` in absolute value. -/
theorem mem_window_iff {t : ℝ} (ht : t ∈ Icc 0 π) :
    t ∈ Ioo (π / 3) (2 * π / 3) ↔ |cos t| < 1 / 2 := by
  have h3 : cos (π / 3) = 1 / 2 := cos_pi_div_three
  have h23 : cos (2 * π / 3) = -(1 / 2) := by
    rw [show 2 * π / 3 = π - π / 3 by ring, cos_pi_sub, h3]
  have hp := pi_pos
  have hm := strictAntiOn_cos
  constructor
  · intro h
    rw [abs_lt]
    exact ⟨h23 ▸ hm ht ⟨by linarith, by linarith⟩ h.2, h3 ▸ hm ⟨by linarith, by linarith⟩ ht h.1⟩
  · intro h
    rw [abs_lt] at h
    refine ⟨?_, ?_⟩
    · by_contra h'
      have := hm.antitoneOn ht (⟨by linarith, by linarith⟩ : π / 3 ∈ Icc 0 π) (not_lt.1 h')
      linarith
    · by_contra h'
      have := hm.antitoneOn (⟨by linarith, by linarith⟩ : 2 * π / 3 ∈ Icc 0 π) ht (not_lt.1 h')
      linarith

/-- Without a drop above, the upper half is above the boundary plane. -/
theorem rectangle_pos (b : ℝ) {d : ℝ} (hd : d ≤ 0) :
    ∀ t ∈ Ioo 0 π, 0 < rectangleKnot b d 0 t 2 := by
  intro t ht
  show 0 < sin t * zWeight (sin t ^ 2) - d * drop (sin t ^ 2)
  have h1 := mul_pos (sin_pos_of_pos_of_lt_pi ht.1 ht.2) (zWeight_pos (sin t ^ 2))
  have h2 := mul_nonpos_of_nonpos_of_nonneg hd (drop_nonneg (sin t ^ 2))
  linarith

/-- Without a drop below, the lower half is below the boundary plane. -/
theorem rectangle_neg (b : ℝ) {d : ℝ} (hd : 0 ≤ d) :
    ∀ t ∈ Ioo π (2 * π), rectangleKnot b d 0 t 2 < 0 := by
  intro t ht
  show sin t * zWeight (sin t ^ 2) - d * drop (sin t ^ 2) < 0
  have hs : sin t < 0 := by
    rw [← sin_sub_two_pi]
    exact sin_neg_of_neg_of_neg_pi_lt (by linarith [ht.2]) (by linarith [ht.1])
  have h1 := mul_neg_of_neg_of_pos hs (zWeight_pos (sin t ^ 2))
  have h2 := mul_nonneg hd (drop_nonneg (sin t ^ 2))
  linarith

/-- The sides are vertical. -/
theorem rectangle_vertical (b d : ℝ) :
    ∀ e ∈ ({0, π} : Set ℝ), ∀ᶠ t in 𝓝 e, rectangleKnot b d 0 t 0 = rectangleKnot b d 0 e 0 := by
  intro e he
  have hev : 9 / 10 < cos e ^ 2 := by
    rcases he with rfl | rfl <;> norm_num
  filter_upwards [(continuous_cos.pow 2).continuousAt.eventually_const_lt hev,
    (continuous_cos.mul continuous_const).continuousAt.eventually_const_lt
      (show 0 < cos e * cos e by nlinarith)] with t h1 h3
  have key : ∀ x y : ℝ, 9 / 10 ≤ x ^ 2 → 9 / 10 ≤ y ^ 2 → 0 < x * y →
      xProfile x = xProfile y := by
    intro x y hx hy hxy
    rcases le_total 0 x with h | h
    · rw [xProfile_of_le h hx, xProfile_of_le (by nlinarith) hy]
    · rw [← neg_neg x, ← neg_neg y, xProfile_neg, xProfile_neg (-y),
        xProfile_of_le (by linarith) (by rwa [neg_sq]),
        xProfile_of_le (by nlinarith) (by rwa [neg_sq])]
  show -xProfile (cos t) = -xProfile (cos e)
  rw [key _ _ h1.le hev.le h3]

/-- On `[0, π]` the points over the middle third are the top side, with its hump. -/
theorem rectangleKnot_eq_top (b d : ℝ) {t : ℝ} (ht : t ∈ Icc 0 π) (hc : cos t ^ 2 ≤ 2 / 5) :
    rectangleKnot b d 0 t = !₂[-(2 * cos t), b * swell (sin t ^ 2), 2] := by
  have hs := sin_nonneg_of_nonneg_of_le_pi ht.1 ht.2
  have hu : 3 / 5 ≤ sin t ^ 2 := by linarith [sin_sq_add_cos_sq t]
  show rectangle b d (cos t) (sin t) = _
  rw [rectangle, xProfile_of_sq_le (by linarith), hump_of_nonneg hs, mul_zWeight_of_le hs hu,
    drop_eq_zero hu, mul_zero, sub_zero]

/-- A low hump stays in the ball. -/
theorem rectangle_mem_ball {b : ℝ} (hb : |b| ≤ 1 / 4) (d : ℝ) :
    ∀ t ∈ Ioo (π / 3) (2 * π / 3),
      rectangleKnot b d 0 t ∈ Metric.ball (!₂[0, 0, 2] : EuclideanSpace ℝ (Fin 3)) 1 := by
  intro t ht
  have hp := pi_pos
  have htI : t ∈ Icc 0 π := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hc := (mem_window_iff htI).1 ht
  have hc2 : cos t ^ 2 < 1 / 4 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg (cos t)]
  have hS : 4 * cos t ^ 2 + (b * swell (sin t ^ 2)) ^ 2 < 1 := by
    rcases le_or_gt (sin t ^ 2) (81 / 100) with h | h
    · rw [swell_eq_zero h, mul_zero]
      linarith
    · have h1 : |b * swell (sin t ^ 2)| ≤ 1 / 4 := by
        rw [abs_mul]
        calc |b| * |swell (sin t ^ 2)| ≤ 1 / 4 * 1 := mul_le_mul hb
              (abs_le.2 ⟨by linarith [show 0 ≤ swell (sin t ^ 2) from smoothTransition.nonneg _],
                smoothTransition.le_one _⟩) (abs_nonneg _) (by norm_num)
          _ = 1 / 4 := mul_one _
      nlinarith [abs_le.1 h1, sin_sq_add_cos_sq t]
  rw [rectangleKnot_eq_top b d htI (by linarith), mem_ball_iff_norm,
    ← sq_lt_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp [mul_pow]
  linarith [mul_pow b (swell (sin t ^ 2)) 2]

/-- The rest of the upper half is outside the ball. -/
theorem rectangle_not_mem_ball (b d : ℝ) :
    ∀ t ∈ Icc 0 π \ Ioo (π / 3) (2 * π / 3),
      rectangleKnot b d 0 t ∉ Metric.ball (!₂[0, 0, 2] : EuclideanSpace ℝ (Fin 3)) 1 := by
  rintro t ⟨h1, h2⟩ hb
  rw [mem_window_iff h1, not_lt] at h2
  have hx : 1 ≤ xProfile (cos t) ^ 2 := by
    rcases le_or_gt 0 (cos t) with h0 | h0
    · have := one_le_xProfile (by rwa [abs_of_nonneg h0] at h2 : 1 / 2 ≤ cos t)
      nlinarith
    · have := one_le_xProfile (by rwa [abs_of_neg h0] at h2 : 1 / 2 ≤ -cos t)
      rw [xProfile_neg] at this
      nlinarith
  rw [mem_ball_iff_norm] at hb
  have h0 := (PiLp.norm_apply_le (rectangleKnot b d 0 t - !₂[0, 0, 2]) 0).trans_lt hb
  have h0' : |xProfile (cos t)| < 1 := by simpa [rectangleKnot_apply, rectangle] using h0
  nlinarith [abs_lt.1 h0']

/-- Off the middle third the knot is in the plane. -/
theorem rectangle_planar (b d : ℝ) :
    ∀ t ∈ Icc 0 (2 * π) \ Ioo (π / 3) (2 * π / 3), rectangleKnot b d 0 t 1 = 0 := by
  rintro t ⟨ht, hn⟩
  show b * hump (sin t) = 0
  rcases le_or_gt t π with h | h
  · rw [mem_window_iff ⟨ht.1, h⟩, not_lt] at hn
    rw [hump_of_nonneg (sin_nonneg_of_nonneg_of_le_pi ht.1 h),
      swell_eq_zero (by nlinarith [sin_sq_add_cos_sq t, sq_abs (cos t)]), mul_zero]
  · rw [hump_of_nonpos, mul_zero]
    rw [← sin_sub_two_pi]
    exact sin_nonpos_of_nonpos_of_neg_pi_le (by linarith [ht.2]) (by linarith)

/-- The middle third starts at one pole. -/
theorem rectangle_pole_neg (b d : ℝ) : rectangleKnot b d 0 (π / 3) = !₂[-1, 0, 2] := by
  rw [rectangleKnot_eq_top b d ⟨by positivity, by linarith [pi_pos]⟩
      (by rw [cos_pi_div_three]; norm_num),
    swell_eq_zero (by nlinarith [sin_sq_add_cos_sq (π / 3), cos_pi_div_three]), cos_pi_div_three]
  simp

/-- The cosine at the end of the middle third. -/
theorem cos_two_pi_div_three_eq : cos (2 * π / 3) = -(1 / 2) := by
  rw [show 2 * π / 3 = π - π / 3 by ring, cos_pi_sub, cos_pi_div_three]

/-- The middle third ends at the other pole. -/
theorem rectangle_pole_pos (b d : ℝ) : rectangleKnot b d 0 (2 * π / 3) = !₂[1, 0, 2] := by
  rw [rectangleKnot_eq_top b d ⟨by positivity, by linarith [pi_pos]⟩
      (by rw [cos_two_pi_div_three_eq]; norm_num),
    swell_eq_zero (by nlinarith [sin_sq_add_cos_sq (2 * π / 3), cos_two_pi_div_three_eq]),
    cos_two_pi_div_three_eq]
  simp

/-- Near the poles the knot runs along the axis. -/
theorem rectangle_axial (b d : ℝ) :
    ∀ e ∈ ({π / 3, 2 * π / 3} : Set ℝ),
      ∀ᶠ t in 𝓝 e, rectangleKnot b d 0 t 1 = 0 ∧ rectangleKnot b d 0 t 2 = 2 := by
  intro e he
  have hp := pi_pos
  have hse : cos e ^ 2 = 1 / 4 ∧ e ∈ Ioo 0 π := by
    rcases he with rfl | rfl
    · exact ⟨by rw [cos_pi_div_three]; norm_num, by constructor <;> linarith⟩
    · exact ⟨by rw [cos_two_pi_div_three_eq]; norm_num, by constructor <;> linarith⟩
  filter_upwards [Ioo_mem_nhds hse.2.1 hse.2.2,
    (continuous_cos.pow 2).continuousAt.eventually_lt continuousAt_const
      (show cos e ^ 2 < 2 / 5 by rw [hse.1]; norm_num),
    (continuous_cos.pow 2).continuousAt.eventually_const_lt
      (show 19 / 100 < cos e ^ 2 by rw [hse.1]; norm_num)] with t ht h1 h2
  rw [rectangleKnot_eq_top b d ⟨ht.1.le, ht.2.le⟩ h1.le,
    swell_eq_zero (by linarith [sin_sq_add_cos_sq t, show 19 / 100 < cos t ^ 2 from h2])]
  simp

/-! ### The spheres -/

/-- The map of three-space behind the sphere with hump `b`. -/
def spunMap (b : ℝ) (a : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 4) :=
  !₂[xProfile (a 0), b / 2 * swell (1 - a 0 ^ 2) * (a 1 * zWeight (1 - a 0 ^ 2)),
    a 1 * zWeight (1 - a 0 ^ 2) *
      (1 + b / 4 * swell (1 - a 0 ^ 2) * (a 2 * zWeight (1 - a 0 ^ 2))),
    a 2 * zWeight (1 - a 0 ^ 2) *
      (1 + b / 4 * swell (1 - a 0 ^ 2) * (a 2 * zWeight (1 - a 0 ^ 2)))]

/-- The map behind the spheres is smooth. -/
theorem contDiff_spunMap (b : ℝ) : ContDiff ℝ ∞ (spunMap b) := by
  have hp : ∀ i, ContDiff ℝ ∞ fun a : EuclideanSpace ℝ (Fin 3) => a i :=
    fun i => contDiff_euclidean.1 contDiff_id i
  have hu : ContDiff ℝ ∞ fun a : EuclideanSpace ℝ (Fin 3) => (1 : ℝ) - a 0 ^ 2 :=
    contDiff_const.sub ((hp 0).pow 2)
  have hz := contDiff_zWeight.comp hu
  have hs : ContDiff ℝ ∞ fun a : EuclideanSpace ℝ (Fin 3) => swell (1 - a 0 ^ 2) :=
    (contDiff_cutOff _ _).comp hu
  have hf := (contDiff_const (c := (1 : ℝ))).add
    ((((contDiff_const (c := b / 4))).mul hs).mul ((hp 2).mul hz))
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i
  · exact contDiff_xProfile.comp (hp 0)
  · exact ((contDiff_const (c := b / 2)).mul hs).mul ((hp 1).mul hz)
  · exact ((hp 1).mul hz).mul hf
  · exact ((hp 2).mul hz).mul hf

/-- The squares of the coordinates of a point of the sphere sum to one. -/
theorem sum_sq (a : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    a.1 0 ^ 2 + a.1 1 ^ 2 + a.1 2 ^ 2 = 1 := by
  have := EuclideanSpace.norm_sq_eq a.1
  rw [norm_eq_of_mem_sphere, Fin.sum_univ_three] at this
  simpa using this.symm

/-- For a low hump the factor that turns it stays above `3/4`. -/
theorem three_fourths_le_factor {b : ℝ} (hb : |b| ≤ 1 / 4)
    (a : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    3 / 4 ≤ 1 + b / 4 * swell (1 - a.1 0 ^ 2) * (a.1 2 * zWeight (1 - a.1 0 ^ 2)) := by
  rcases le_or_gt (1 - a.1 0 ^ 2) (81 / 100) with h | h
  · rw [swell_eq_zero h]
    norm_num
  · have hu : 0 ≤ 1 - a.1 0 ^ 2 := by linarith
    have hq : √(1 - a.1 0 ^ 2) * zWeight (√(1 - a.1 0 ^ 2) ^ 2) = 2 :=
      mul_zWeight_of_le (sqrt_nonneg _) (by rw [sq_sqrt hu]; linarith)
    rw [sq_sqrt hu] at hq
    have h2 : |a.1 2 * zWeight (1 - a.1 0 ^ 2)| ≤ 2 := by
      rw [abs_mul, abs_of_pos (zWeight_pos _)]
      exact (mul_le_mul_of_nonneg_right (Real.abs_le_sqrt (by nlinarith [sum_sq a]))
        (zWeight_pos _).le).trans_eq hq
    have h1 : |b / 4 * swell (1 - a.1 0 ^ 2)| ≤ 1 / 16 := by
      rw [abs_mul, abs_div, abs_of_pos (show (0 : ℝ) < 4 by norm_num),
        abs_of_nonneg (show 0 ≤ swell (1 - a.1 0 ^ 2) from smoothTransition.nonneg _)]
      calc |b| / 4 * swell (1 - a.1 0 ^ 2) ≤ 1 / 16 * 1 :=
            mul_le_mul (by linarith) (smoothTransition.le_one _) (smoothTransition.nonneg _)
              (by norm_num)
        _ = 1 / 16 := mul_one _
    have := mul_le_mul h1 h2 (abs_nonneg _) (by norm_num)
    rw [← abs_mul] at this
    linarith [(abs_le.1 this).1]

/-- The spun map is injective on the sphere. -/
theorem eq_of_spunMap_eq {b : ℝ} (hb : |b| ≤ 1 / 4)
    (a a' : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (h : spunMap b a.1 = spunMap b a'.1) :
    a = a' := by
  have h' := fun i => congrArg (fun z : EuclideanSpace ℝ (Fin 4) => z i) h
  have e0 : xProfile (a.1 0) = xProfile (a'.1 0) := h' 0
  have e2 : a.1 1 * zWeight (1 - a.1 0 ^ 2) *
      (1 + b / 4 * swell (1 - a.1 0 ^ 2) * (a.1 2 * zWeight (1 - a.1 0 ^ 2))) =
      a'.1 1 * zWeight (1 - a'.1 0 ^ 2) *
        (1 + b / 4 * swell (1 - a'.1 0 ^ 2) * (a'.1 2 * zWeight (1 - a'.1 0 ^ 2))) := h' 2
  have e3 : a.1 2 * zWeight (1 - a.1 0 ^ 2) *
      (1 + b / 4 * swell (1 - a.1 0 ^ 2) * (a.1 2 * zWeight (1 - a.1 0 ^ 2))) =
      a'.1 2 * zWeight (1 - a'.1 0 ^ 2) *
        (1 + b / 4 * swell (1 - a'.1 0 ^ 2) * (a'.1 2 * zWeight (1 - a'.1 0 ^ 2))) := h' 3
  have fa := three_fourths_le_factor hb a
  have fa' := three_fourths_le_factor hb a'
  have ha := sum_sq a
  have ha' := sum_sq a'
  rcases eq_or_flat_of_xProfile_eq e0 with e | ⟨hp, hq, hs⟩
  · rw [← e] at e2 e3 ha' fa'
    have hZ := zWeight_pos (1 - a.1 0 ^ 2)
    generalize swell (1 - a.1 0 ^ 2) = S, zWeight (1 - a.1 0 ^ 2) = Z at *
    generalize hA : 1 + b / 4 * S * (a.1 2 * Z) = A at *
    generalize hA' : 1 + b / 4 * S * (a'.1 2 * Z) = A' at *
    have g1 : a.1 1 * A = a'.1 1 * A' := mul_left_cancel₀ hZ.ne' (by linear_combination e2)
    have g2 : a.1 2 * A = a'.1 2 * A' := mul_left_cancel₀ hZ.ne' (by linear_combination e3)
    have hr : (a.1 1 ^ 2 + a.1 2 ^ 2) * ((A - A') * (A + A')) = 0 := by
      have : a'.1 1 ^ 2 + a'.1 2 ^ 2 = a.1 1 ^ 2 + a.1 2 ^ 2 := by linarith
      linear_combination (a.1 1 * A + a'.1 1 * A') * g1 + (a.1 2 * A + a'.1 2 * A') * g2 +
        A' ^ 2 * this
    rcases mul_eq_zero.1 hr with h0 | h0
    · have z : ∀ x y : ℝ, x ^ 2 + y ^ 2 = 0 → x = 0 ∧ y = 0 := fun x y h =>
        ⟨by nlinarith, by nlinarith⟩
      obtain ⟨p1, p2⟩ := z _ _ h0
      obtain ⟨q1, q2⟩ := z (a'.1 1) (a'.1 2) (by linarith)
      ext i
      fin_cases i
      · exact e
      · exact p1.trans q1.symm
      · exact p2.trans q2.symm
    · have hAA : A = A' := by
        rcases mul_eq_zero.1 h0 with h | h <;> linarith
      subst hAA
      have hA0 : A ≠ 0 := by linarith
      ext i
      fin_cases i
      · exact e
      · exact mul_right_cancel₀ hA0 g1
      · exact mul_right_cancel₀ hA0 g2
  · have u1 : 1 - a.1 0 ^ 2 ≤ 3 / 10 := by linarith only [hp]
    have u2 : 1 - a'.1 0 ^ 2 ≤ 3 / 10 := by linarith only [hq]
    simp only [zWeight_of_le u1, zWeight_of_le u2,
      swell_eq_zero (u1.trans (show (3 : ℝ) / 10 ≤ 81 / 100 by norm_num)),
      swell_eq_zero (u2.trans (show (3 : ℝ) / 10 ≤ 81 / 100 by norm_num)),
      mul_zero, zero_mul, add_zero, mul_one] at e2 e3
    have f1 : a.1 1 = a'.1 1 := by linarith only [e2]
    have f2 : a.1 2 = a'.1 2 := by linarith only [e3]
    rw [f1, f2] at ha
    have f0 : a.1 0 = a'.1 0 := by
      rcases mul_eq_zero.1 (show (a.1 0 - a'.1 0) * (a.1 0 + a'.1 0) = 0 by linarith)
        with h0 | h0
      · linarith
      · nlinarith
    ext i
    fin_cases i <;> assumption

/-- A tangent vector of the sphere along which the spun map does not move is zero. -/
theorem eq_zero_of_hasDerivAt_spunMap {b : ℝ} (hb : |b| ≤ 1 / 4)
    (a : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (w : EuclideanSpace ℝ (Fin 3))
    (horth : inner ℝ a.1 w = 0)
    (hline : HasDerivAt (fun s : ℝ => spunMap b (a.1 + s • w)) 0 0) : w = 0 := by
  have hl : ∀ i, HasDerivAt (fun s : ℝ => spunMap b (a.1 + s • w) i) 0 0 := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt 0 hline
  have hc : ∀ i, HasDerivAt (fun s : ℝ => a.1 i + s * w i) (w i) 0 := fun i => by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (w i)).const_add (a.1 i)
  have ha := sum_sq a
  have fa := three_fourths_le_factor hb a
  simp [PiLp.inner_apply, Fin.sum_univ_three] at horth
  by_cases hflat : a.1 0 ^ 2 < 9 / 10
  · have hX : HasDerivAt (fun s : ℝ => xProfile (a.1 0 + s * w 0))
        (deriv xProfile (a.1 0) * w 0) 0 :=
      ((contDiff_xProfile.differentiable (by simp)) (a.1 0)).hasDerivAt.comp_of_eq 0 (hc 0)
        (by simp)
    have h0 : w 0 = 0 :=
      (mul_eq_zero.1 (hX.unique (by simpa [spunMap] using hl 0))).resolve_left
        (deriv_xProfile_pos hflat).ne'
    have hZ := zWeight_pos (1 - a.1 0 ^ 2)
    have hD : ∀ i : Fin 3, HasDerivAt (fun s : ℝ => (a.1 i + s * w i) *
          zWeight (1 - a.1 0 ^ 2) * (1 + b / 4 * swell (1 - a.1 0 ^ 2) *
            ((a.1 2 + s * w 2) * zWeight (1 - a.1 0 ^ 2))))
        (w i * zWeight (1 - a.1 0 ^ 2) * (1 + b / 4 * swell (1 - a.1 0 ^ 2) *
            (a.1 2 * zWeight (1 - a.1 0 ^ 2))) + a.1 i * zWeight (1 - a.1 0 ^ 2) *
          (b / 4 * swell (1 - a.1 0 ^ 2) * (w 2 * zWeight (1 - a.1 0 ^ 2)))) 0 := fun i => by
      simpa using ((hc i).mul_const (zWeight (1 - a.1 0 ^ 2))).fun_mul
        ((((hc 2).mul_const (zWeight (1 - a.1 0 ^ 2))).const_mul
          (b / 4 * swell (1 - a.1 0 ^ 2))).const_add 1)
    have k1 := (hD 1).unique (by simpa [spunMap, h0] using hl 2)
    have k2 := (hD 2).unique (by simpa [spunMap, h0] using hl 3)
    have w2 : w 2 = 0 := by
      have hA : (2 * (1 + b / 4 * swell (1 - a.1 0 ^ 2) *
          (a.1 2 * zWeight (1 - a.1 0 ^ 2))) - 1) * (w 2 * zWeight (1 - a.1 0 ^ 2)) = 0 := by
        linear_combination k2
      rcases mul_eq_zero.1 hA with h | h
      · linarith
      · exact (mul_eq_zero.1 h).resolve_right hZ.ne'
    have w1 : w 1 = 0 := by
      rw [w2] at k1
      simp [hZ.ne'] at k1
      rcases k1 with h | h
      · exact h
      · linarith
    ext i
    fin_cases i <;> simp [h0, w1, w2]
  · rw [not_lt] at hflat
    have hz : ∀ᶠ s : ℝ in 𝓝 0, zWeight (1 - (a.1 0 + s * w 0) ^ 2) = 2 ∧
        swell (1 - (a.1 0 + s * w 0) ^ 2) = 0 := by
      have hcont : ContinuousAt (fun s : ℝ => 1 - (a.1 0 + s * w 0) ^ 2) 0 := by fun_prop
      filter_upwards [hcont.eventually_lt continuousAt_const
        (show 1 - (a.1 0 + 0 * w 0) ^ 2 < 3 / 10 by rw [zero_mul, add_zero]; linarith)] with s hs
      exact ⟨zWeight_of_le hs.le, swell_eq_zero (by linarith)⟩
    have h1 : ∀ i : Fin 3, ∀ j : Fin 4, (∀ s : ℝ,
        zWeight (1 - (a.1 0 + s * w 0) ^ 2) = 2 → swell (1 - (a.1 0 + s * w 0) ^ 2) = 0 →
          spunMap b (a.1 + s • w) j = (a.1 i + s * w i) * 2) → w i = 0 := by
      intro i j e
      have e2 : (fun s => spunMap b (a.1 + s • w) j) =ᶠ[𝓝 0]
          fun s => (a.1 i + s * w i) * 2 := by
        filter_upwards [hz] with s hs
        exact e s hs.1 hs.2
      have := ((hc i).mul_const 2).unique ((hl j).congr_of_eventuallyEq e2.symm)
      linarith
    have w1 : w 1 = 0 := h1 1 2 fun s g1 g2 => by simp [spunMap, g1, g2]
    have w2 : w 2 = 0 := h1 2 3 fun s g1 g2 => by simp [spunMap, g1, g2]
    rw [w1, w2] at horth
    have h0 : w 0 = 0 := by
      simp at horth
      rcases horth with h | h
      · exact h
      · rw [h] at hflat; norm_num at hflat
    ext i
    fin_cases i <;> simp [h0, w1, w2]

/-- The sphere swept out by the rectangle with hump `b`. -/
def spunSphere (b : ℝ) (hb : |b| ≤ 1 / 4) :
    SurfaceKnot (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) where
  orientation := sphereOrientation 2
  toFun a := spunMap b a
  contMDiff := (contDiff_spunMap b).contMDiff.comp contMDiff_coe_sphere
  injective a a' h := eq_of_spunMap_eq hb a a' h
  mfderiv_injective a := by
    have hd : DifferentiableAt ℝ (spunMap b) a.1 :=
      ((contDiff_spunMap b).differentiable (by simp)) a.1
    rw [mfderiv_comp_coe_sphere (n := 2) (spunMap b) a hd]
    refine (injective_iff_map_eq_zero _).2 fun u hu => ?_
    let w : EuclideanSpace ℝ (Fin 3) := mvfderiv (𝓡 2) Subtype.val a u
    have hu' : fderiv ℝ (spunMap b) a.1 w = 0 := hu
    have horth : inner ℝ a.1 w = 0 := by
      have hm : w ∈ (ℝ ∙ a.1)ᗮ := range_mvfderiv_subtypeVal (n := 2) a ▸ ⟨u, rfl⟩
      exact Submodule.mem_orthogonal_singleton_iff_inner_right.1 hm
    refine injective_mvfderiv_subtypeVal_sphere a (Eq.trans ?_ (map_zero _).symm)
    show w = 0
    have hline : HasDerivAt (fun s : ℝ => spunMap b (a.1 + s • w)) 0 0 := by
      have hh : HasDerivAt (fun s : ℝ => a.1 + s • w) w 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add a.1
      rw [← hu']
      exact hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 hh (by simp)
    exact eq_zero_of_hasDerivAt_spunMap hb a w horth hline

/-- The value of the sphere over the circle of latitude of `t` at the angle `θ`. -/
theorem spunMap_latitude (b θ : ℝ) {t : ℝ} (ht : t ∈ Icc 0 π) :
    spunMap b !₂[-cos t, sin t * cos θ, sin t * sin θ] =
      !₂[-xProfile (cos t), cos θ * (b * swell (sin t ^ 2)),
        cos θ * (sin t * zWeight (sin t ^ 2) + sin θ * (b * swell (sin t ^ 2))),
        sin θ * (sin t * zWeight (sin t ^ 2) + sin θ * (b * swell (sin t ^ 2)))] := by
  have hw : 1 - cos t ^ 2 = sin t ^ 2 := by linarith [sin_sq_add_cos_sq t]
  have hSZ : swell (sin t ^ 2) * (sin t * zWeight (sin t ^ 2)) = 2 * swell (sin t ^ 2) := by
    rcases le_or_gt (sin t ^ 2) (81 / 100) with h | h
    · rw [swell_eq_zero h]
      ring
    · rw [mul_zWeight_of_le (sin_nonneg_of_nonneg_of_le_pi ht.1 ht.2) (by linarith)]
      ring
  ext i
  fin_cases i
  · simp [spunMap, xProfile_neg]
  · simp [spunMap, hw]
    linear_combination b / 2 * cos θ * hSZ
  · simp [spunMap, hw]
    linear_combination b / 4 * cos θ * sin θ * (sin t * zWeight (sin t ^ 2) + 2) * hSZ
  · simp [spunMap, hw]
    linear_combination b / 4 * sin θ * sin θ * (sin t * zWeight (sin t ^ 2) + 2) * hSZ

/-- Every point of the sphere lies over a latitude and an angle. -/
theorem exists_latitude (a : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ∃ θ, ∃ t ∈ Icc 0 π, a.1 = !₂[-cos t, sin t * cos θ, sin t * sin θ] := by
  have ha := sum_sq a
  let t := arccos (-a.1 0)
  have hb : -1 ≤ -a.1 0 ∧ -a.1 0 ≤ 1 := by constructor <;> nlinarith
  have hct : cos t = -a.1 0 := cos_arccos hb.1 hb.2
  have ht : t ∈ Icc 0 π := ⟨arccos_nonneg _, arccos_le_pi _⟩
  have hs : sin t ^ 2 = 1 - a.1 0 ^ 2 := by
    have := sin_sq_add_cos_sq t
    rw [hct] at this
    linarith
  let z : ℂ := ⟨a.1 1, a.1 2⟩
  have hz : ‖z‖ = sin t := by
    rw [← sq_eq_sq₀ (norm_nonneg z) (sin_nonneg_of_nonneg_of_le_pi ht.1 ht.2),
      Complex.sq_norm, Complex.normSq_mk, hs]
    linarith
  refine ⟨z.arg, t, ht, ?_⟩
  ext i
  fin_cases i
  · simp [hct]
  · simp [← hz, Complex.norm_mul_cos_arg, z]
  · simp [← hz, Complex.norm_mul_sin_arg, z]

/-- Every latitude and angle gives a point of the sphere. -/
theorem latitude_mem_sphere (θ t : ℝ) :
    (!₂[-cos t, sin t * cos θ, sin t * sin θ] : EuclideanSpace ℝ (Fin 3)) ∈
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
  rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
    EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp [mul_pow]
  linear_combination sin_sq_add_cos_sq t + sin t ^ 2 * sin_sq_add_cos_sq θ

/-- The image of the sphere is the union of its latitudes. -/
theorem range_spunSphere {b : ℝ} (hb : |b| ≤ 1 / 4) :
    range (spunSphere b hb).toFun =
      (fun x : ℝ × ℝ => spunMap b !₂[-cos x.2, sin x.2 * cos x.1, sin x.2 * sin x.1]) ''
        (univ ×ˢ Icc 0 π) := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨a, rfl⟩
    obtain ⟨θ, t, ht, e⟩ := exists_latitude a
    exact ⟨(θ, t), ⟨trivial, ht⟩, (congrArg (spunMap b) e).symm⟩
  · rintro _ ⟨⟨θ, t⟩, -, rfl⟩
    exact ⟨⟨_, latitude_mem_sphere θ t⟩, rfl⟩

end SurfaceKnot.RoundedRectangle

end
