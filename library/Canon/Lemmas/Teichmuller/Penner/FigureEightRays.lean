/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Hyperbolic.SphereThreePlane
import Canon.Lemmas.Hyperbolic.SphereCusp
import Canon.Lemmas.Skein.TwicePuncturedPlaneSign
import Canon.Lemmas.Teichmuller.Moebius
import Mathlib.Topology.Instances.AddCircle.Real

/-!
# The figure eight of the sphere with three punctures

The closed geodesic of the matrix `(-3, -2; -4, -3)` of the level two group, in a coordinate
`toAxis` along its axis.  The perpendiculars at the heights `1` and `3 + 2√2` run freely to
punctures on both sides, and parabolic elements of the group fixing their ends give closed curves
through the base point of the geodesic.

## Main statements

* `Teichmuller.FigureEight.rays_free`: the free perpendiculars.
* `Teichmuller.FigureEight.exists_parabolic_loop`: the loops around their ends.
-/

noncomputable section

namespace Teichmuller.FigureEight

open UpperHalfPlane Topology Filter
open scoped MatrixGroups
open Hyperbolic.Pleated Surface Surface.IdealTriangulation Surface.PointPush FareySet.Modular

/-- The point of the imaginary axis at signed distance `s` from `i`. -/
def axisHeight (s : ℝ) : ℍ := UpperHalfPlane.mk ⟨0, Real.exp s⟩ (Real.exp_pos s)

/-- The point at signed distance `s` on the perpendicular to the axis at the height `R`. -/
def ray (R : {R : ℝ // 0 < R}) (s : ℝ) : ℍ :=
  UpperHalfPlane.mk ⟨R * (Real.sinh s / Real.cosh s), R / Real.cosh s⟩
    (div_pos R.2 (Real.cosh_pos s))

/-- Its coordinates. -/
theorem ray_re_im (R : {R : ℝ // 0 < R}) (s : ℝ) :
    (ray R s).re = R * Real.tanh s ∧ (ray R s).im = R / Real.cosh s :=
  ⟨by rw [Real.tanh_eq_sinh_div_cosh]; rfl, rfl⟩

/-- The projection of the imaginary axis. -/
theorem planeProj_imAxis {z : ℍ} (hz : z.re = 0) :
    (planeProj z : ℂ) = ((-(z.im * z.im) : ℝ) : ℂ) := by
  have h0 : z ∈ sphereTile 0 := by
    refine ⟨?_, ?_, ?_⟩ <;> simp [hz, mul_self_nonneg]
  have e : sphereProj z = IdealRealization.mk sphereSide 0 (tileCoord 0 z h0) :=
    (sphereProjFun_eq z 1 0 (by rw [one_smul]; exact h0)).trans
      (congrArg _ (tileCoord_congr (one_smul _ z) _ _))
  change ((spherePlaneHomeo (sphereProj z) : twicePuncturedPlane) : ℂ) = _
  rw [e]
  change upperPoint (tileCoord 0 z h0) = _
  obtain ⟨e0, e1, e2⟩ := tileCoord_apply 0 z h0
  have hd : (0 : ℝ) < 1 + z.im ^ 2 := by positivity
  have hp : distZero (tileCoord 0 z h0) = z.im * z.im := by
    rw [distZero, e0, e2]
    simp [hz]
    field_simp
    ring
  have hq : distOne (tileCoord 0 z h0) = 1 + z.im * z.im := by
    rw [distOne, e1, e2]
    simp [hz]
    field_simp
  have hr : planeRe (tileCoord 0 z h0) = -(z.im * z.im) := by
    rw [planeRe, hp, hq]; ring
  refine Complex.ext hr ?_
  simp [upperPoint, hp, hr]

/-- The puncture `∞`. -/
theorem infty_notMem_range :
    (OnePoint.infty : OnePoint ℂ) ∉
      Set.range (Surface.TwicePuncturedPlane.toSphere : twicePuncturedPlane → OnePoint ℂ) := by
  rintro ⟨w, hw⟩
  exact OnePoint.coe_ne_infty _ hw

def cayleyMatrix : SL(2, ℝ) :=
  ⟨!![(√2)⁻¹, -(√2)⁻¹; (√2)⁻¹, (√2)⁻¹], by
    rw [Matrix.det_fin_two_of]
    field_simp
    rw [Real.sq_sqrt two_pos.le]
    norm_num⟩

/-- The map `w ↦ (w - 1) / (√2 (w + 1))` as a matrix. -/
def toAxis : SL(2, ℝ) :=
  dil (-(Real.log 2) / 4) * cayleyMatrix

/-- Its action: the imaginary axis goes to the half circle of radius `1 / √2`. -/
theorem coe_toAxis (w : ℍ) :
    ((toAxis • w : ℍ) : ℂ) = ((w : ℂ) - 1) / (((√2 : ℝ) : ℂ) * ((w : ℂ) + 1)) := by
  rw [toAxis, mul_smul, dil_smul_coe, sl2_smul_coe,
    show 2 * (-(Real.log 2) / 4) = -(Real.log 2 / 2) by ring, Real.exp_neg, Real.exp_half,
    Real.exp_log two_pos]
  have h2 : (0 : ℝ) < √2 := Real.sqrt_pos.2 two_pos
  have h2' : ((√2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h2.ne'
  have hw : (w : ℂ) + 1 ≠ 0 := fun h => by
    have := congrArg Complex.im h
    simp at this
    exact w.im_pos.ne' this
  simp [cayleyMatrix]
  field_simp
  ring

/-- The point `i eˢ` in complex numbers. -/
theorem coe_axisHeight (s : ℝ) : (axisHeight s : ℂ) = (Real.exp s : ℂ) * Complex.I :=
  Complex.ext (by simp [axisHeight, -Complex.ofReal_exp]) (by simp [axisHeight, -Complex.ofReal_exp])

/-- A radial point is a multiple of the Cayley image of a point of the axis. -/
theorem coe_ray (R : {R : ℝ // 0 < R}) (s : ℝ) :
    (ray R s : ℂ) = (R : ℂ) * (((axisHeight s : ℂ) - 1) / ((axisHeight s : ℂ) + 1)) := by
  have he := Real.exp_pos s
  have hs : Real.exp s * Real.exp s + 1 ≠ 0 := by positivity
  refine Complex.ext ?_ ?_
  · change (ray R s).re = _
    rw [(ray_re_im R s).1, coe_axisHeight, Real.tanh_eq_sinh_div_cosh, Real.sinh_eq,
      Real.cosh_eq, Real.exp_neg]
    simp [Complex.div_re, Complex.normSq_apply, -Complex.ofReal_exp]
    field_simp
    ring_nf
    simp
  · change (ray R s).im = _
    rw [(ray_re_im R s).2, coe_axisHeight, Real.cosh_eq, Real.exp_neg]
    simp [Complex.div_im, Complex.normSq_apply, -Complex.ofReal_exp]
    field_simp
    ring

/-- The larger of the two feet, `3 + 2√2`. -/
def farFoot : {R : ℝ // 0 < R} :=
  ⟨3 + 2 * √2, by positivity⟩

/-- The foot `1`. -/
def nearFoot : {R : ℝ // 0 < R} :=
  ⟨1, one_pos⟩

/-- The perpendicular at the foot `1` runs along the imaginary axis. -/
theorem toAxis_nearFoot (s : ℝ) :
    toAxis • ray nearFoot s = axisHeight (-s - Real.log 2 / 2) := by
  refine UpperHalfPlane.ext ?_
  rw [coe_toAxis, coe_ray, coe_axisHeight, coe_axisHeight, Real.exp_sub, Real.exp_half,
    Real.exp_log two_pos, Real.exp_neg]
  have hs : ((Real.exp s : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos s).ne'
  have h2' : ((√2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 two_pos).ne'
  have hp : (Real.exp s : ℂ) * Complex.I + 1 ≠ 0 := fun h => by
    have := congrArg Complex.re h; simp at this
  generalize hE : ((Real.exp s : ℝ) : ℂ) = E at hs hp
  push_cast [hE, nearFoot]
  rw [one_mul, div_sub_one hp, div_add_one hp, mul_div_assoc', div_div_eq_mul_div]
  field_simp
  ring_nf
  rw [Complex.I_sq]
  ring

/-- The point `-1 + i v`. -/
def leftPoint (v : {v : ℝ // 0 < v}) : ℍ :=
  UpperHalfPlane.mk ⟨-1, v⟩ v.2

/-- The line over `-1` covers the segment of the real axis beyond `1`. -/
theorem planeProj_leftPoint (v : {v : ℝ // 0 < v}) :
    (planeProj (leftPoint v) : ℂ) = ((1 + v * v : ℝ) : ℂ) := by
  have h1 : leftPoint v ∈ sphereTile 1 := by
    refine ⟨?_, ?_, ?_⟩ <;> simp [leftPoint, mul_self_nonneg]
  have e : sphereProj (leftPoint v) = IdealRealization.mk sphereSide 1 (tileCoord 1 _ h1) :=
    (sphereProjFun_eq _ 1 1 (by rw [one_smul]; exact h1)).trans
      (congrArg _ (tileCoord_congr (one_smul _ _) _ _))
  change ((spherePlaneHomeo (sphereProj (leftPoint v)) : twicePuncturedPlane) : ℂ) = _
  rw [e]
  change starRingEnd ℂ (upperPoint (idealSwap (tileCoord 1 _ h1))) = _
  obtain ⟨e0, e1, e2⟩ := tileCoord_apply 1 _ h1
  have hd : (0 : ℝ) < 1 + (v : ℝ) ^ 2 := by positivity
  have hp : distZero (idealSwap (tileCoord 1 _ h1)) = 1 + v * v := by
    change (1 - (tileCoord 1 _ h1).1 1) / (1 - (tileCoord 1 _ h1).1 2) = _
    rw [e1, e2]
    simp [leftPoint]
    field_simp
  have hq : distOne (idealSwap (tileCoord 1 _ h1)) = v * v := by
    change (1 - (tileCoord 1 _ h1).1 0) / (1 - (tileCoord 1 _ h1).1 2) = _
    rw [e0, e2]
    simp [leftPoint]
    field_simp
    ring
  have hr : planeRe (idealSwap (tileCoord 1 _ h1)) = 1 + v * v := by
    rw [planeRe, hp, hq]; ring
  refine Complex.ext hr ?_
  simp [upperPoint, hp, hr]

/-- The perpendicular at the foot `3 + 2√2` is carried by the group to the line over `-1`. -/
theorem toAxis_farFoot (s : ℝ) :
    toAxis • ray farFoot s = (⟨parabolicZero, parabolicZero_mem⟩ : sanov) •
      leftPoint ⟨Real.exp s / √2, by positivity⟩ := by
  refine UpperHalfPlane.ext ?_
  change _ = ((parabolicZero • leftPoint _ : ℍ) : ℂ)
  rw [coe_smul_eq, coe_toAxis, coe_ray, coe_axisHeight]
  have hl : (leftPoint ⟨Real.exp s / √2, by positivity⟩ : ℂ) =
      -1 + ((Real.exp s / √2 : ℝ) : ℂ) * Complex.I :=
    Complex.ext (by simp [leftPoint, -Complex.ofReal_exp])
      (by simp [leftPoint, -Complex.ofReal_exp])
  rw [hl]
  simp only [parabolicZero, farFoot]
  have hs : ((Real.exp s : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos s).ne'
  have h2' : ((√2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 two_pos).ne'
  have hq : ((√2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt two_pos.le]; norm_num
  have hp : (Real.exp s : ℂ) * Complex.I + 1 ≠ 0 := fun h => by
    have := congrArg Complex.re h; simp at this
  have hd1 : ((3 : ℂ) + 2 * ((√2 : ℝ) : ℂ)) * ((Real.exp s : ℂ) * Complex.I - 1) +
      ((Real.exp s : ℂ) * Complex.I + 1) ≠ 0 := fun h => by
    have := congrArg Complex.im h
    simp [-Complex.ofReal_exp] at this
    nlinarith [Real.exp_pos s, Real.sqrt_nonneg 2]
  have hd2 : (2 : ℂ) * (-((√2 : ℝ) : ℂ) + (Real.exp s : ℂ) * Complex.I) + ((√2 : ℝ) : ℂ) ≠ 0 :=
    fun h => by
    have := congrArg Complex.im h
    simp [-Complex.ofReal_exp] at this
  simp [-Complex.ofReal_exp]
  generalize ((Real.exp s : ℝ) : ℂ) = E at hs hp hd1 hd2
  generalize ((√2 : ℝ) : ℂ) = r at h2' hq hd1 hd2
  field_simp
  linear_combination (-2 * (E * Complex.I) ^ 2 + 2 * (r + 2) * (E * Complex.I) - 2 * r) * hq

/-- The matrix `(-3, -2; -4, -3)`. -/
def periodMatrix : SL(2, ℤ) :=
  ⟨!![-3, -2; -4, -3], by simp [Matrix.det_fin_two]⟩

/-- It lies in the level two group. -/
def period : sanov :=
  ⟨periodMatrix, by rw [mem_sanov]; simp [periodMatrix]⟩

/-- The translation by `-1`. -/
def shiftBack : SL(2, ℤ) :=
  ⟨!![1, -1; 0, 1], by simp [Matrix.det_fin_two]⟩

/-- The matrix moves the axis along itself by its length. -/
theorem period_smul_toAxis (t : ℝ) :
    period • toAxis • axisHeight t = toAxis • axisHeight (t + 2 * Real.log (farFoot : ℝ)) := by
  refine UpperHalfPlane.ext ?_
  change ((((period : sanov) : SL(2, ℤ)) • toAxis • axisHeight t : ℍ) : ℂ) = _
  rw [coe_smul_eq, coe_toAxis, coe_toAxis, coe_axisHeight, coe_axisHeight, Real.exp_add,
    show 2 * Real.log (farFoot : ℝ) = Real.log ((farFoot : ℝ) ^ 2) by rw [Real.log_pow]; norm_num,
    Real.exp_log (pow_pos farFoot.2 2)]
  simp [period, periodMatrix, farFoot, -Complex.ofReal_exp]
  have hp : (Real.exp t : ℂ) * Complex.I + 1 ≠ 0 := fun h => by
    have := congrArg Complex.re h; simp at this
  have h2' : ((√2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 two_pos).ne'
  have hq : ((√2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt two_pos.le]; norm_num
  have hd1 : -(((Real.exp t : ℂ) * Complex.I - 1) * 4) +
      -(3 * ((√2 : ℝ) : ℂ) * ((Real.exp t : ℂ) * Complex.I + 1)) ≠ 0 := fun h => by
    have := congrArg Complex.im h
    simp [-Complex.ofReal_exp] at this
    nlinarith [Real.exp_pos t, Real.sqrt_nonneg 2]
  have hd2 : (Real.exp t : ℂ) * Complex.I * (3 + ((√2 : ℝ) : ℂ) * 2) ^ 2 + 1 ≠ 0 := fun h => by
    have := congrArg Complex.re h
    simp [pow_two, -Complex.ofReal_exp] at this
  generalize ((Real.exp t : ℝ) : ℂ) = E at hp hd1 hd2
  generalize ((√2 : ℝ) : ℂ) = r at h2' hq hd1 hd2
  field_simp
  linear_combination
    (-2 * (3 + r * 2) ^ 2 * (E * Complex.I) ^ 2 - 4 * (2 * r ^ 2 - 5) * (E * Complex.I) - 2) * hq

/-- The axis in the sphere. -/
def axisProj (t : ℝ) : twicePuncturedPlane :=
  planeProj (toAxis • axisHeight t)

/-- It is periodic. -/
theorem periodic_axisProj : Function.Periodic axisProj (2 * Real.log (farFoot : ℝ)) := fun t => by
  rw [axisProj, ← period_smul_toAxis]
  exact congrArg spherePlaneHomeo (sphereProjFun_smul period _)

/-- The period is positive. -/
theorem period_pos : 0 < 2 * Real.log (farFoot : ℝ) :=
  mul_pos two_pos (Real.log_pos (by simp [farFoot]; nlinarith [Real.sqrt_pos.2 two_pos]))

/-- The closed geodesic. -/
def figureEight : C(Circle, twicePuncturedPlane) :=
  (⟨periodic_axisProj.lift, continuous_quot_lift _
    (planeProj.continuous.comp ((continuous_const_smul toAxis).comp
      (isometry_vertical_line 0).continuous))⟩ :
      C(AddCircle (2 * Real.log (farFoot : ℝ)), twicePuncturedPlane)).comp
    ((AddCircle.homeomorphCircle period_pos.ne').symm : C(Circle, _))

/-- Its range is the image of the axis. -/
theorem range_figureEight : Set.range figureEight = Set.range axisProj := by
  ext w
  constructor
  · rintro ⟨z, rfl⟩
    induction h : (AddCircle.homeomorphCircle period_pos.ne').symm z using QuotientAddGroup.induction_on with
    | H t => exact ⟨t, by simp [figureEight, h]; exact (periodic_axisProj.lift_coe t).symm⟩
  · rintro ⟨t, rfl⟩
    exact ⟨AddCircle.homeomorphCircle period_pos.ne' t, by
      simp [figureEight]; exact periodic_axisProj.lift_coe t⟩

/-- The radial point `0` at height `R` is the axis point. -/
theorem ray_zero (R : {R : ℝ // 0 < R}) : ray R 0 = axisHeight (Real.log R) :=
  UpperHalfPlane.ext (Complex.ext (by simp [coe_axisHeight, ray, -Complex.ofReal_exp])
    (by simp [coe_axisHeight, ray, -Complex.ofReal_exp, Real.exp_log R.2]))

/-- The axis lies over the curve. -/
theorem axis_mem (r : {R : ℝ // 0 < R}) :
    planeProj (toAxis • ray r 0) ∈ Set.range figureEight := by
  rw [range_figureEight, ray_zero]; exact ⟨_, rfl⟩

/-- A point over the curve is moved by the group to the circle of radius `1 / √2`. -/
theorem exists_normSq_eq_half {z : ℍ} (hz : planeProj z ∈ Set.range figureEight) :
    ∃ γ : sanov, 2 * Complex.normSq ((γ • z : ℍ) : ℂ) = 1 := by
  rw [range_figureEight] at hz
  obtain ⟨t, ht⟩ := hz
  obtain ⟨γ, hγ⟩ := sphereProj_eq_iff.1 (spherePlaneHomeo.injective ht)
  refine ⟨γ, ?_⟩
  rw [hγ, coe_toAxis, coe_axisHeight]
  have hE := Real.exp_pos t
  simp [Complex.normSq_apply, -Complex.ofReal_exp]
  field_simp
  rw [Real.sq_sqrt two_pos.le]
  ring

/-- The arithmetic of the translates of the circle: an image of the imaginary axis under an
integral matrix meets it at one height only. -/
theorem eq_of_forms {a b c : ℤ} {y : ℝ} (hd : b ^ 2 - 4 * a * c = 8) (hb : (4 : ℤ) ∣ b)
    (hy : 0 < y) (he : (a : ℝ) * (y * y) + c = 0) (ha0 : a ≠ 0) :
    a * c = -2 := by
  have hac : a * c < 0 := by
    rcases lt_or_gt_of_ne ha0 with h | h
    · have : (0 : ℝ) < c := by
        have : (a : ℝ) < 0 := by exact_mod_cast h
        nlinarith [mul_pos hy hy]
      have : 0 < c := by exact_mod_cast this
      exact mul_neg_of_neg_of_pos h this
    · have : (c : ℝ) < 0 := by
        have : (0 : ℝ) < a := by exact_mod_cast h
        nlinarith [mul_pos hy hy]
      have : c < 0 := by exact_mod_cast this
      exact mul_neg_of_pos_of_neg h this
  obtain ⟨k, rfl⟩ := hb
  have hk : k = 0 := by
    rcases lt_trichotomy k 0 with h | h | h
    · nlinarith
    · exact h
    · nlinarith
  subst hk
  linarith

/-- A translate of the circle `2 |z|² = 1` meeting the imaginary axis at `i y`. -/
theorem forms_of_normSq {N : SL(2, ℤ)} {u : ℍ} (hu : u.re = 0)
    (h : 2 * Complex.normSq ((N • u : ℍ) : ℂ) = 1) :
    ((2 * N 0 0 ^ 2 - N 1 0 ^ 2 : ℤ) : ℝ) * (u.im * u.im) + (2 * N 0 1 ^ 2 - N 1 1 ^ 2 : ℤ) = 0 ∧
      (4 * N 0 0 * N 0 1 - 2 * N 1 0 * N 1 1) ^ 2 -
        4 * (2 * N 0 0 ^ 2 - N 1 0 ^ 2) * (2 * N 0 1 ^ 2 - N 1 1 ^ 2) = 8 := by
  refine ⟨?_, ?_⟩
  · have hd := det_entries N
    rw [coe_smul_eq, map_div₀, ← mul_div_assoc, div_eq_one_iff_eq] at h
    · simp [Complex.normSq_apply, hu] at h
      push_cast
      linarith
    · refine (Complex.normSq_pos.2 fun h0 => ?_).ne'
      have hr := congrArg Complex.re h0
      have hi := congrArg Complex.im h0
      simp [hu, u.im_ne_zero] at hr hi
      rw [hi, hr] at hd
      simp at hd
  · have hd := det_entries N
    linear_combination 8 * (N 0 0 * N 1 1 - N 0 1 * N 1 0 + 1) * hd

/-- The imaginary axis meets the curve only at height `1 / √2`. -/
theorem im_eq_of_mem {u : ℍ} (hu : u.re = 0) (h : planeProj u ∈ Set.range figureEight) :
    2 * (u.im * u.im) = 1 := by
  obtain ⟨⟨N, hN⟩, hN'⟩ := exists_normSq_eq_half h
  obtain ⟨e, hd⟩ := forms_of_normSq hu hN'
  obtain ⟨ha, ⟨b, hb⟩, ⟨c, hc⟩, hd'⟩ := mem_sanov.1 hN
  obtain ⟨a, ha⟩ : ∃ a, N 0 0 = 2 * a + 1 := ⟨N 0 0 / 2, by omega⟩
  obtain ⟨d, hd'⟩ : ∃ d, N 1 1 = 2 * d + 1 := ⟨N 1 1 / 2, by omega⟩
  rw [ha, hb, hc, hd'] at hd e
  have hA : 2 * (2 * a + 1) ^ 2 - (2 * c) ^ 2 = 4 * (2 * a ^ 2 + 2 * a - c ^ 2) + 2 := by ring
  have hC : 2 * (2 * b) ^ 2 - (2 * d + 1) ^ 2 = 4 * (2 * b ^ 2 - d ^ 2 - d) - 1 := by ring
  rw [hA, hC] at hd e
  set A := 4 * (2 * a ^ 2 + 2 * a - c ^ 2) + 2 with hA'
  set C := 4 * (2 * b ^ 2 - d ^ 2 - d) - 1 with hC'
  have hb4 : (4 : ℤ) ∣ 4 * (2 * a + 1) * (2 * b) - 2 * (2 * c) * (2 * d + 1) :=
    ⟨(2 * a + 1) * (2 * b) - c * (2 * d + 1), by ring⟩
  have hAC := eq_of_forms hd hb4 u.im_pos e (by rw [hA']; intro hz; omega)
  have hAb : -2 ≤ A ∧ A ≤ 2 := by
    have h1 : A ∣ 2 := ⟨-C, by linarith⟩
    exact ⟨neg_le.1 (Int.le_of_dvd two_pos (neg_dvd.2 h1)), Int.le_of_dvd two_pos h1⟩
  have hA2 : A = 2 := by
    rcases (show A = 2 ∨ A = -2 by omega) with h | h
    · exact h
    · rw [h] at hAC; omega
  rw [hA2] at hAC e
  have hC1 : C = -1 := by linarith
  rw [hC1] at e
  push_cast at e
  linarith

/-- The translated axis over the line `-1` meets the curve only at height `1 / √2`. -/
theorem im_eq_of_leftPoint_mem {v : {v : ℝ // 0 < v}}
    (h : planeProj (leftPoint v) ∈ Set.range figureEight) : 2 * ((v : ℝ) * v) = 1 := by
  obtain ⟨⟨N, hN⟩, hN'⟩ := exists_normSq_eq_half h
  let u : ℍ := UpperHalfPlane.mk ⟨0, (v : ℝ)⟩ v.2
  have hu : leftPoint v = shiftBack • u := by
    refine UpperHalfPlane.ext ?_
    rw [coe_smul_eq]
    refine Complex.ext ?_ ?_ <;> simp [shiftBack, u, leftPoint]
  change 2 * Complex.normSq ((N • leftPoint v : ℍ) : ℂ) = 1 at hN'
  rw [hu, ← mul_smul] at hN'
  obtain ⟨e, hd⟩ := forms_of_normSq (show u.re = 0 from rfl) hN'
  obtain ⟨ha, ⟨b, hb⟩, ⟨c, hc⟩, hd'⟩ := mem_sanov.1 hN
  obtain ⟨a, ha⟩ : ∃ a, N 0 0 = 2 * a + 1 := ⟨N 0 0 / 2, by omega⟩
  obtain ⟨d, hd'⟩ : ∃ d, N 1 1 = 2 * d + 1 := ⟨N 1 1 / 2, by omega⟩
  have e00 : (N * shiftBack) 0 0 = 2 * a + 1 := by
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
    simp [shiftBack, ha]
  have e10 : (N * shiftBack) 1 0 = 2 * c := by
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
    simp [shiftBack, hc]
  have e01 : (N * shiftBack) 0 1 = 2 * b - (2 * a + 1) := by
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
    simp [shiftBack, ha, hb]; ring
  have e11 : (N * shiftBack) 1 1 = 2 * d + 1 - 2 * c := by
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
    simp [shiftBack, hc, hd']; ring
  rw [e00, e10, e01, e11] at e hd
  have hA : 2 * (2 * a + 1) ^ 2 - (2 * c) ^ 2 = 4 * (2 * a ^ 2 + 2 * a - c ^ 2) + 2 := by ring
  have hC : 2 * (2 * b - (2 * a + 1)) ^ 2 - (2 * d + 1 - 2 * c) ^ 2 =
      4 * (2 * (b - a) ^ 2 - 2 * (b - a) - (d - c) ^ 2 - (d - c)) + 1 := by ring
  rw [hA, hC] at hd e
  set A := 4 * (2 * a ^ 2 + 2 * a - c ^ 2) + 2 with hA'
  set C := 4 * (2 * (b - a) ^ 2 - 2 * (b - a) - (d - c) ^ 2 - (d - c)) + 1 with hC'
  have hb4 : (4 : ℤ) ∣
      4 * (2 * a + 1) * (2 * b - (2 * a + 1)) - 2 * (2 * c) * (2 * d + 1 - 2 * c) :=
    ⟨(2 * a + 1) * (2 * b - (2 * a + 1)) - c * (2 * d + 1 - 2 * c), by ring⟩
  have hAC := eq_of_forms hd hb4 u.im_pos e (by omega)
  have hAb : -2 ≤ A ∧ A ≤ 2 := by
    have h1 : A ∣ 2 := ⟨-C, by linarith⟩
    exact ⟨neg_le.1 (Int.le_of_dvd two_pos (neg_dvd.2 h1)), Int.le_of_dvd two_pos h1⟩
  have hA2 : A = -2 := by
    rcases (show A = 2 ∨ A = -2 by omega) with h | h
    · rw [h] at hAC; omega
    · exact h
  rw [hA2] at hAC e
  have hC1 : C = 1 := by linarith
  rw [hC1] at e
  push_cast at e
  have : (2 : ℝ) * (u.im * u.im) = 1 := by linarith
  exact this

/-- **The free perpendiculars.** -/
theorem rays_free {ε : ℝ} (hε : ε = 1 ∨ ε = -1) (R : {R : ℝ // 0 < R})
    (hR : R = nearFoot ∨ R = farFoot) :
    Set.InjOn (fun s => planeProj (toAxis • ray R (ε * s))) (Set.Ioi 0) ∧
      (∀ s : ℝ, 0 < s → planeProj (toAxis • ray R (ε * s)) ∉ Set.range figureEight) ∧
      ∃ v, v ∉ Set.range (Surface.TwicePuncturedPlane.toSphere : twicePuncturedPlane → OnePoint ℂ) ∧
        Tendsto (fun s => Surface.TwicePuncturedPlane.toSphere
          (planeProj (toAxis • ray R (ε * s)))) atTop (𝓝 v) := by
  have h2 : (0 : ℝ) < √2 := Real.sqrt_pos.2 two_pos
  have hεne : ε ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
  have hnear : ∀ s, (planeProj (toAxis • ray nearFoot s) : ℂ) =
      ((-(Real.exp (-2 * s) / 2) : ℝ) : ℂ) := fun s => by
    rw [toAxis_nearFoot, planeProj_imAxis rfl]
    congr 1
    show -(Real.exp _ * Real.exp _) = _
    rw [← Real.exp_add, show -s - Real.log 2 / 2 + (-s - Real.log 2 / 2) = -2 * s - Real.log 2 by ring,
      Real.exp_sub, Real.exp_log two_pos]
  have hfar : ∀ s, (planeProj (toAxis • ray farFoot s) : ℂ) =
      ((1 + Real.exp (2 * s) / 2 : ℝ) : ℂ) := fun s => by
    have e : planeProj (toAxis • ray farFoot s) =
        planeProj (leftPoint ⟨Real.exp s / √2, by positivity⟩) := by
      rw [toAxis_farFoot]; exact congrArg spherePlaneHomeo (sphereProjFun_smul _ _)
    rw [e, planeProj_leftPoint]
    congr 2
    rw [div_mul_div_comm, ← Real.exp_add, Real.mul_self_sqrt two_pos.le, two_mul]
  have hinjexp : ∀ {k : ℝ}, k ≠ 0 → ∀ {s t : ℝ},
      Real.exp (k * (ε * s)) = Real.exp (k * (ε * t)) → s = t := fun {k} hk {s t} h =>
    mul_left_cancel₀ hεne (mul_left_cancel₀ hk (Real.exp_injective h))
  rcases hR with rfl | rfl
  · refine ⟨fun s _ t _ h => ?_, fun s hs hmem => ?_, ?_⟩
    · have h' := congrArg (fun w : twicePuncturedPlane => (w : ℂ).re) h
      simp only [hnear, Complex.ofReal_re] at h'
      exact hinjexp (k := -2) (by norm_num) (by linarith)
    · change planeProj (toAxis • ray nearFoot (ε * s)) ∈ _ at hmem
      rw [toAxis_nearFoot] at hmem
      have := im_eq_of_mem (u := axisHeight _) rfl hmem
      change 2 * (Real.exp _ * Real.exp _) = 1 at this
      rw [← Real.exp_add, show -(ε * s) - Real.log 2 / 2 + (-(ε * s) - Real.log 2 / 2) =
        -2 * (ε * s) - Real.log 2 by ring, Real.exp_sub, Real.exp_log two_pos] at this
      have hex : Real.exp (-2 * (ε * s)) = 1 := by linarith
      rw [Real.exp_eq_one_iff] at hex
      have : ε * s = 0 := by linarith
      exact hs.ne' ((mul_eq_zero.1 this).resolve_left hεne)
    · rcases hε with rfl | rfl
      · refine ⟨_, Surface.TwicePuncturedPlane.coe_zero_notMem_range_toSphere, (OnePoint.continuous_coe.tendsto (0 : ℂ)).comp ?_⟩
        refine ((Complex.continuous_ofReal.tendsto 0).comp ?_).congr fun s => (hnear _).symm
        have h0 : Tendsto (fun s : ℝ => Real.exp (-2 * (1 * s))) atTop (𝓝 0) :=
          Real.tendsto_exp_atBot.comp
            ((tendsto_id.const_mul_atTop_of_neg (by norm_num : (-2 : ℝ) < 0)).congr
              fun s => by simp)
        simpa using (h0.div_const 2).neg
      · refine ⟨_, infty_notMem_range, OnePoint.tendsto_coe_infty.comp ?_⟩
        rw [Filter.coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact,
          ← tendsto_norm_atTop_iff_cobounded]
        refine ((Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop two_pos)).atTop_div_const
          two_pos).congr fun s => ?_
        rw [hnear, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity)]
        simp [mul_comm]
  · refine ⟨fun s _ t _ h => ?_, fun s hs hmem => ?_, ?_⟩
    · have h' := congrArg (fun w : twicePuncturedPlane => (w : ℂ).re) h
      simp only [hfar, Complex.ofReal_re] at h'
      exact hinjexp (k := 2) (by norm_num) (by linarith)
    · change planeProj (toAxis • ray farFoot (ε * s)) ∈ _ at hmem
      rw [toAxis_farFoot] at hmem
      have h' := im_eq_of_leftPoint_mem (v := ⟨Real.exp (ε * s) / √2, by positivity⟩)
        (by rwa [show planeProj (leftPoint _) = planeProj _ from
          (congrArg spherePlaneHomeo (sphereProjFun_smul _ _)).symm])
      rw [div_mul_div_comm, ← Real.exp_add, Real.mul_self_sqrt two_pos.le] at h'
      have hex : Real.exp (ε * s + ε * s) = 1 := by linarith
      rw [Real.exp_eq_one_iff] at hex
      have : ε * s = 0 := by linarith
      exact hs.ne' ((mul_eq_zero.1 this).resolve_left hεne)
    · rcases hε with rfl | rfl
      · refine ⟨_, infty_notMem_range, OnePoint.tendsto_coe_infty.comp ?_⟩
        rw [Filter.coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact,
          ← tendsto_norm_atTop_iff_cobounded]
        refine (tendsto_atTop_add_const_left _ 1 ((Real.tendsto_exp_atTop.comp
          (tendsto_id.const_mul_atTop two_pos)).atTop_div_const two_pos)).congr fun s => ?_
        rw [hfar, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
        simp
      · refine ⟨_, Surface.TwicePuncturedPlane.coe_one_notMem_range_toSphere, (OnePoint.continuous_coe.tendsto (1 : ℂ)).comp ?_⟩
        refine ((Complex.continuous_ofReal.tendsto' 1 (1 : ℂ) (by simp)).comp ?_).congr
          fun s => (hfar _).symm
        have h0 : Tendsto (fun s : ℝ => Real.exp (2 * (-1 * s))) atTop (𝓝 0) :=
          Real.tendsto_exp_atBot.comp
            ((tendsto_id.const_mul_atTop_of_neg (by norm_num : (-2 : ℝ) < 0)).congr
              fun s => by simp)
        simpa using (h0.div_const 2).const_add 1

/-- The matrix `period` is, as a map, the translation along the axis. -/
theorem period_smul (z : ℍ) :
    period • z = toAxis • dil (Real.log (farFoot : ℝ)) • toAxis⁻¹ • z := by
  have hdil : ∀ t, dil (Real.log (farFoot : ℝ)) • axisHeight t =
      axisHeight (t + 2 * Real.log (farFoot : ℝ)) := fun t => UpperHalfPlane.ext (by
    rw [dil_smul_coe, coe_axisHeight, coe_axisHeight, Real.exp_add t]
    push_cast; ring)
  let N : SL(2, ℝ) := (toAxis * dil (Real.log (farFoot : ℝ)))⁻¹ *
    (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) ((period : sanov) : SL(2, ℤ)) * toAxis)
  have hmap : ∀ u : ℍ, Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ)
      ((period : sanov) : SL(2, ℤ)) • u = period • u := fun _ => rfl
  have hN : ∀ t, N • axisHeight t = axisHeight t := fun t => by
    simp only [N, mul_smul, hmap]
    rw [period_smul_toAxis, inv_smul_eq_iff, mul_smul, hdil]
  have fix : ∀ y : ℝ, 0 < y → N 0 1 = -(N 1 0 * y * y) ∧ N 0 0 = N 1 1 := fun y hy => by
    have h := congrArg UpperHalfPlane.coe (hN (Real.log y))
    rw [sl2_smul_coe, coe_axisHeight, Real.exp_log hy, div_eq_iff (fun h => by
      have h1 := congrArg Complex.re h
      have h2 := congrArg Complex.im h
      simp [hy.ne'] at h1 h2
      have hd := sl2_det N
      rw [h1, h2] at hd
      simp at hd)] at h
    have h1 := congrArg Complex.re h
    have h2 := congrArg Complex.im h
    simp at h1 h2
    exact ⟨by rw [h1]; ring, mul_right_cancel₀ hy.ne' (by linarith)⟩
  obtain ⟨e1, had⟩ := fix 1 one_pos
  obtain ⟨e2, -⟩ := fix 2 two_pos
  have hc : N 1 0 = 0 := by linarith
  have hb : N 0 1 = 0 := by rw [e1, hc]; ring
  have hid : ∀ u : ℍ, N • u = u := fun u => UpperHalfPlane.ext (by
    have hd := sl2_det N
    rw [hb, hc, had] at hd
    have h11 : (N 1 1 : ℂ) ≠ 0 := by
      exact_mod_cast (fun h => by rw [h] at hd; simp at hd : N 1 1 ≠ 0)
    rw [sl2_smul_coe, hb, hc, had]
    push_cast
    rw [add_zero, zero_mul, zero_add, mul_div_assoc, mul_comm, div_mul_cancel₀ _ h11])
  have h := hid (toAxis⁻¹ • z)
  simp only [N, mul_smul, hmap, smul_inv_smul] at h
  rw [inv_smul_eq_iff] at h
  rw [h, mul_smul]

/-- The projection does not see the translation along the axis. -/
theorem planeProj_dil (w : ℍ) :
    planeProj (toAxis • dil (Real.log (farFoot : ℝ)) • w) = planeProj (toAxis • w) := by
  have h := period_smul (toAxis • w)
  rw [inv_smul_smul] at h
  rw [← h]
  exact congrArg spherePlaneHomeo (sphereProjFun_smul period _)

/-- The lift of the closed geodesic along the axis. -/
theorem planeProj_axisHeight (s : ℝ) :
    planeProj (toAxis • axisHeight (2 * Real.log (farFoot : ℝ) * s)) =
      figureEight (Circle.exp (2 * Real.pi * s)) := by
  have hne : Real.log (farFoot : ℝ) ≠ 0 := fun h => period_pos.ne' (by rw [h, mul_zero])
  rw [show Circle.exp (2 * Real.pi * s) = AddCircle.homeomorphCircle period_pos.ne'
    ((2 * Real.log (farFoot : ℝ) * s : ℝ) : AddCircle (2 * Real.log (farFoot : ℝ))) by
      rw [AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk]
      congr 1
      field_simp]
  simp [figureEight]
  exact (periodic_axisProj.lift_coe _).symm

/-- The parabolic matrix with fixed point `x` and entry `k` below the diagonal. -/
def parabolicAt (x k : ℝ) : SL(2, ℝ) :=
  ⟨!![1 + k * x, -(k * x ^ 2); k, 1 - k * x], by rw [Matrix.det_fin_two_of]; ring⟩

/-- The parabolic matrices at one point form a group. -/
theorem parabolicAt_mul (x k k' : ℝ) :
    parabolicAt x k * parabolicAt x k' = parabolicAt x (k + k') := by
  ext i j
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [parabolicAt] <;> ring

/-- **The loop of a parabolic period**: a closed curve with a lift from `i` to its image under
the parabolic element. -/
theorem exists_loop_of_period {x k : ℝ}
    (h : ∀ w, planeProj (toAxis • parabolicAt x k • w) = planeProj (toAxis • w)) :
    ∃ d : C(Circle, twicePuncturedPlane), ∃ l : C(ℝ, ℍ), l 0 = axisHeight 0 ∧
      l 1 = parabolicAt x k • axisHeight 0 ∧
      ∀ s : ℝ, planeProj (toAxis • l s) = d (Circle.exp (2 * Real.pi * s)) := by
  have hc : Continuous fun s : ℝ => parabolicAt x (k * s) • axisHeight 0 := by
    rw [UpperHalfPlane.isEmbedding_coe.continuous_iff]
    refine Continuous.congr (f := fun s : ℝ =>
      ((1 + (k * s : ℝ) * x : ℝ) * (axisHeight 0 : ℂ) + (-(k * s * x ^ 2) : ℝ)) /
        (((k * s : ℝ) : ℂ) * (axisHeight 0 : ℂ) + (1 - k * s * x : ℝ))) ?_ fun s => by
      rw [Function.comp_apply, sl2_smul_coe]; simp [parabolicAt]
    refine Continuous.div (by fun_prop) (by fun_prop) fun s hs => ?_
    have h1 := congrArg Complex.re hs
    have h2 := congrArg Complex.im hs
    simp [axisHeight] at h1 h2
    rcases h2 with e | e <;> simp [e] at h1
  have hper : Function.Periodic
      (fun s : ℝ => planeProj (toAxis • parabolicAt x (k * s) • axisHeight 0)) 1 := fun s => by
    show planeProj _ = planeProj _
    rw [show k * (s + 1) = k + k * s by ring, ← parabolicAt_mul, mul_smul, h]
  let d : C(Circle, twicePuncturedPlane) :=
    (⟨hper.lift, continuous_quot_lift _
      (planeProj.continuous.comp ((continuous_const_smul toAxis).comp hc))⟩ :
        C(AddCircle (1 : ℝ), twicePuncturedPlane)).comp
      ((AddCircle.homeomorphCircle (one_ne_zero (α := ℝ))).symm : C(Circle, _))
  have h0 : parabolicAt x 0 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [parabolicAt]
  refine ⟨d, ⟨_, hc⟩, by simp [h0], by simp, fun s => ?_⟩
  have e : AddCircle.homeomorphCircle (one_ne_zero (α := ℝ)) (s : AddCircle (1 : ℝ)) =
      Circle.exp (2 * Real.pi * s) := by
    rw [AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk, div_one]
  rw [← e]
  simp [d]
  exact (hper.lift_coe s).symm

/-- **The loops around the ends** of the perpendiculars: on the right of the foot `1`, on the
left of it and on the left of the foot `3 + 2√2`. -/
theorem exists_parabolic_loop {x : ℝ}
    (hx : x = 1 ∨ x = -1 ∨ x = -(farFoot : ℝ)) :
    ∃ k : ℝ, k ≠ 0 ∧ ∀ w, planeProj (toAxis • parabolicAt x k • w) = planeProj (toAxis • w) := by
  have key : ∀ (M : SL(2, ℤ)) (k : ℝ), M ∈ sanov →
      (∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∀ i j, (toAxis * parabolicAt x k) i j =
        s * ((M i 0 : ℝ) * toAxis 0 j + (M i 1 : ℝ) * toAxis 1 j)) →
      ∀ w, planeProj (toAxis • parabolicAt x k • w) = planeProj (toAxis • w) := fun M k hM e w => by
    obtain ⟨s, hs, he⟩ := e
    have h1 : (toAxis * parabolicAt x k) • w =
        Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) M • toAxis • w := by
      rw [← mul_smul]
      refine UpperHalfPlane.ext ?_
      rw [sl2_smul_coe, sl2_smul_coe]
      simp only [he, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
      rcases hs with rfl | rfl
      · simp
      · simp [add_comm]
        rw [← neg_div_neg_eq]
        ring_nf
    rw [← mul_smul, h1]
    exact congrArg spherePlaneHomeo (sphereProjFun_smul ⟨M, hM⟩ _)
  have hb : Real.exp (Real.log 2 / 4) = √2 * Real.exp (-(Real.log 2 / 4)) := by
    rw [show √2 = Real.exp (Real.log 2 / 2) by rw [Real.exp_half, Real.exp_log two_pos],
      ← Real.exp_add]
    ring_nf
  have hr := Real.sq_sqrt (zero_le_two : (0 : ℝ) ≤ 2)
  have entry : ∀ i j, toAxis i j = Real.exp (-(Real.log 2 / 4)) *
      (!![(√2)⁻¹, -(√2)⁻¹; 1, 1] : Matrix (Fin 2) (Fin 2) ℝ) i j := fun i j => by
    rw [toAxis, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [cayleyMatrix, dil_apply, neg_div, hb] <;> field_simp
  have hr3 : √2 ^ 3 = 2 * √2 := by rw [pow_succ, hr]
  have hr4 : √2 ^ 4 = 4 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hr]; norm_num
  let Mi : SL(2, ℤ) := ⟨!![1, 2; 0, 1], by simp [Matrix.det_fin_two]⟩
  let Mo : SL(2, ℤ) := ⟨!![1, -2; 2, -3], by simp [Matrix.det_fin_two]⟩
  have hi : Mi ∈ sanov := mem_sanov.2 (by simp [Mi])
  have ho : Mo ∈ sanov := mem_sanov.2 (by simp [Mo])
  rcases hx with rfl | rfl | rfl
  on_goal 1 => refine ⟨1 / √2, by positivity,
    key parabolicZero _ parabolicZero_mem ⟨1, Or.inl rfl, fun i j => ?_⟩⟩
  on_goal 2 => refine ⟨-√2, by simp, key Mi _ hi ⟨1, Or.inl rfl, fun i j => ?_⟩⟩
  on_goal 3 => refine ⟨2 - 3 * √2 / 2, by nlinarith [Real.sqrt_nonneg 2],
    key Mo _ ho ⟨-1, Or.inr rfl, fun i j => ?_⟩⟩
  all_goals
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [parabolicAt, entry, farFoot, parabolicZero, Mi, Mo] <;>
      field_simp <;> ring_nf <;> simp [hr, hr3, hr4] <;> ring

/-- The loop around the end at `x` of a perpendicular: a closed curve whose lift from `i` in the
coordinate of the axis ends at the image of `i` under a parabolic period with fixed point `x`. -/
def endLoop (x : ℝ) (hx : x = 1 ∨ x = -1 ∨ x = -(farFoot : ℝ)) : C(Circle, twicePuncturedPlane) :=
  (exists_loop_of_period (exists_parabolic_loop hx).choose_spec.2).choose

/-- The period and the lift of a loop around an end. -/
theorem endLoop_spec {x : ℝ} (hx : x = 1 ∨ x = -1 ∨ x = -(farFoot : ℝ)) :
    ∃ k : ℝ, k ≠ 0 ∧ (∀ w, planeProj (toAxis • parabolicAt x k • w) = planeProj (toAxis • w)) ∧
      ∃ l : C(ℝ, ℍ), l 0 = axisHeight 0 ∧ l 1 = parabolicAt x k • axisHeight 0 ∧
        ∀ s : ℝ, planeProj (toAxis • l s) = endLoop x hx (Circle.exp (2 * Real.pi * s)) :=
  ⟨_, (exists_parabolic_loop hx).choose_spec.1, (exists_parabolic_loop hx).choose_spec.2,
    (exists_loop_of_period (exists_parabolic_loop hx).choose_spec.2).choose_spec⟩

/-- The lift of the closed geodesic from `i` ends at the image of `i` under the translation. -/
theorem exists_axis_lift :
    ∃ l : C(ℝ, ℍ), l 0 = axisHeight 0 ∧ l 1 = dil (Real.log (farFoot : ℝ)) • axisHeight 0 ∧
      ∀ s : ℝ, planeProj (toAxis • l s) = figureEight (Circle.exp (2 * Real.pi * s)) :=
  ⟨⟨fun s => axisHeight (2 * Real.log (farFoot : ℝ) * s),
    (isometry_vertical_line 0).continuous.comp (by fun_prop)⟩,
    congrArg axisHeight (mul_zero _),
    UpperHalfPlane.ext (by
      change ((axisHeight (2 * Real.log (farFoot : ℝ) * 1) : ℍ) : ℂ) = _
      rw [mul_one, dil_smul_coe, coe_axisHeight, coe_axisHeight, Real.exp_zero,
        Complex.ofReal_one, one_mul]), planeProj_axisHeight⟩

end Teichmuller.FigureEight

end
