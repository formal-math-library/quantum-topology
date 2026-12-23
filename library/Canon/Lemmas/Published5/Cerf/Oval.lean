/-
A solid torus about the oval in which a descending disc of the model of a birth meets the level.
-/
import Canon.Lemmas.Published5.Cerf.SolidTori
import Canon.Published5.Cerf.BirthModel
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# The oval of a birth

For small `η > 0` the zero level of `birthModel (-η)` contains the oval `x₁² = x₀³ - η x₀`,
`x₀ ≤ 0`, `x₂ = x₃ = 0`.  We write down a solid torus about it in the zero level.  Its first
coordinate is found by the trigonometric solution of the cubic equation.

## Main definitions

* `Published5.Cerf.Oval.oval η`: the solid torus.
* `Published5.Cerf.Oval.ridge η`: the first coordinate of the critical point of index one.
-/

open Metric Set Real
open scoped ContDiff

noncomputable section

namespace Published5.Cerf.Oval

/-- The first coordinate of the critical point of index one. -/
def ridge (η : ℝ) : ℝ := √(η / 3)

variable {η : ℝ}

/-- The critical point of index one has a positive first coordinate. -/
theorem ridge_pos (hη : 0 < η) : 0 < ridge η := sqrt_pos.2 (by positivity)

/-- The square of the first coordinate of the critical point. -/
theorem ridge_sq (hη : 0 < η) : ridge η ^ 2 = η / 3 := sq_sqrt (by positivity)

/-- The critical point of index one is near the centre. -/
theorem ridge_lt (hη : 0 < η) (h1 : η ≤ 1 / 4) : ridge η < 1 / 3 := by
  have := ridge_pos hη
  have := ridge_sq hη
  nlinarith

/-- The square of the absolute value of a complex number. -/
theorem norm_sq_eq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  ring

/-! ### The solid torus -/

/-- The squared width of the oval over a point of the disc. -/
def width (η : ℝ) (w : ℂ) : ℝ := 2 * ridge η ^ 3 + (ridge η ^ 2 / 2) ^ 2 * ‖tame one_lt_two w‖ ^ 2

/-- The oval has a positive width. -/
theorem width_pos (hη : 0 < η) (w : ℂ) : 0 < width η w := by
  have := ridge_pos hη
  unfold width
  positivity

/-- A bound for the width of the oval. -/
theorem width_lt (hη : 0 < η) (h1 : η ≤ 1 / 4) (w : ℂ) : width η w < 4 * ridge η ^ 3 := by
  have h1 := ridge_pos hη
  have h2 := ridge_lt hη ‹_›
  have h3 := norm_tame_le one_lt_two w
  have h4 : ‖tame one_lt_two w‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg (tame one_lt_two w)]
  have h5 : (ridge η ^ 2 / 2) ^ 2 * ‖tame one_lt_two w‖ ^ 2 ≤ (ridge η ^ 2 / 2) ^ 2 * 4 :=
    mul_le_mul_of_nonneg_left h4 (sq_nonneg _)
  have h6 : (ridge η ^ 2 / 2) ^ 2 * 4 < 2 * ridge η ^ 3 := by
    have : (ridge η ^ 2 / 2) ^ 2 * 4 = ridge η ^ 3 * ridge η := by ring
    rw [this]
    nlinarith [pow_pos h1 3]
  unfold width
  linarith

/-- The width of the oval is smooth. -/
theorem contDiff_width (η : ℝ) : ContDiff ℝ ∞ (width η) :=
  contDiff_const.add (contDiff_const.mul ((contDiff_tame one_lt_two).norm_sq ℝ))

/-- The sine of the angle that solves the cubic equation. -/
def slope (η : ℝ) (p : ℝ × ℂ) : ℝ := √(width η p.2 / (4 * ridge η ^ 3)) * cos p.1

/-- The square of the sine of the angle. -/
theorem slope_sq (hη : 0 < η) (p : ℝ × ℂ) :
    4 * ridge η ^ 3 * slope η p ^ 2 = width η p.2 * cos p.1 ^ 2 := by
  have h1 := ridge_pos hη
  have h2 := width_pos hη p.2
  unfold slope
  rw [mul_pow, sq_sqrt (by positivity)]
  field_simp

/-- The sine of the angle is less than one in size. -/
theorem abs_slope_lt (hη : 0 < η) (h1 : η ≤ 1 / 4) (p : ℝ × ℂ) : |slope η p| < 1 := by
  have h1 := ridge_pos hη
  have h2 := width_pos hη p.2
  have h3 := width_lt hη ‹_› p.2
  rw [← sq_lt_one_iff_abs_lt_one]
  have h4 := slope_sq hη p
  have h5 : cos p.1 ^ 2 ≤ 1 := cos_sq_le_one _
  have h6 : width η p.2 * cos p.1 ^ 2 ≤ width η p.2 := by nlinarith
  have h7 : 0 < 4 * ridge η ^ 3 := by positivity
  by_contra h
  push Not at h
  nlinarith

/-- The angle that solves the cubic equation. -/
def angle (η : ℝ) (p : ℝ × ℂ) : ℝ := (2 * π + 2 * arcsin (slope η p)) / 3

/-- The solid torus about the oval. -/
def oval (η : ℝ) (p : ℝ × ℂ) : EuclideanSpace ℝ (Fin 4) :=
  !₂[2 * ridge η * cos (angle η p), √(width η p.2) * sin p.1,
    ridge η ^ 2 / 2 * (tame one_lt_two p.2).re, ridge η ^ 2 / 2 * (tame one_lt_two p.2).im]

/-- The sine of the angle is smooth. -/
theorem contDiff_slope (hη : 0 < η) : ContDiff ℝ ∞ (slope η) := by
  have h1 : ContDiff ℝ ∞ fun p : ℝ × ℂ => √(width η p.2 / (4 * ridge η ^ 3)) :=
    (((contDiff_width η).comp contDiff_snd).div_const _).sqrt fun p =>
      (div_pos (width_pos hη _) (by have := ridge_pos hη; positivity)).ne'
  exact h1.mul (contDiff_cos.comp contDiff_fst)

/-- The solid torus is smooth. -/
theorem contDiff_oval (hη : 0 < η) (hη1 : η ≤ 1 / 4) : ContDiff ℝ ∞ (oval η) := by
  have h1 : ContDiff ℝ ∞ fun p => arcsin (slope η p) := by
    rw [contDiff_iff_contDiffAt]
    intro p
    have := abs_lt.1 (abs_slope_lt hη hη1 p)
    exact (contDiffAt_arcsin this.1.ne' this.2.ne).comp p (contDiff_slope hη).contDiffAt
  have h2 : ContDiff ℝ ∞ fun p : ℝ × ℂ => √(width η p.2) :=
    ((contDiff_width η).comp contDiff_snd).sqrt fun p => (width_pos hη _).ne'
  have h3 : ContDiff ℝ ∞ fun p : ℝ × ℂ => (tame one_lt_two p.2).re :=
    Complex.reCLM.contDiff.comp ((contDiff_tame one_lt_two).comp contDiff_snd)
  have h4 : ContDiff ℝ ∞ fun p : ℝ × ℂ => (tame one_lt_two p.2).im :=
    Complex.imCLM.contDiff.comp ((contDiff_tame one_lt_two).comp contDiff_snd)
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact contDiff_const.mul (contDiff_cos.comp
      ((contDiff_const.add (contDiff_const.mul h1)).div_const 3))
  · exact h2.mul (contDiff_sin.comp contDiff_fst)
  · exact contDiff_const.mul h3
  · exact contDiff_const.mul h4

/-- The solid torus closes up. -/
theorem oval_periodic (η t : ℝ) (w : ℂ) : oval η (t + 2 * π, w) = oval η (t, w) := by
  simp [oval, angle, slope]

/-- The solid torus lies in the zero level. -/
theorem birthModel_oval (hη : 0 < η) (hη1 : η ≤ 1 / 4) (p : ℝ × ℂ) :
    birthModel (-η) (oval η p) = 0 := by
  have h1 := ridge_sq hη
  have h2 := abs_lt.1 (abs_slope_lt hη hη1 p)
  set φ := arcsin (slope η p) with hφ
  have h3 : sin φ = slope η p := sin_arcsin h2.1.le h2.2.le
  have h4 : 4 * cos (angle η p) ^ 3 - 3 * cos (angle η p) = 1 - 2 * slope η p ^ 2 := by
    have e : 3 * angle η p = 2 * φ + 2 * π := by unfold angle; ring
    rw [← cos_three_mul, ← h3, e, cos_add_two_pi, cos_two_mul]
    linear_combination 2 * sin_sq_add_cos_sq φ
  have h5 := sq_sqrt (width_pos hη p.2).le
  have h6 := slope_sq hη p
  have h7 := norm_sq_eq (tame one_lt_two p.2)
  have h8 : width η p.2 = 2 * ridge η ^ 3 + (ridge η ^ 2 / 2) ^ 2 * ‖tame one_lt_two p.2‖ ^ 2 := rfl
  have h9 := sin_sq_add_cos_sq p.1
  have h10 : η = 3 * ridge η ^ 2 := by linarith
  simp only [birthModel, oval]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [mul_pow √(width η p.2), h5]
  linear_combination 2 * ridge η ^ 3 * h4 - h6 - width η p.2 * h9 - (ridge η ^ 2 / 2) ^ 2 * h7 -
    h8 - 2 * ridge η * cos (angle η p) * h10

/-- The solid torus lies near the centre. -/
theorem norm_oval_lt (hη : 0 < η) (hη1 : η ≤ 1 / 4) {ρ : ℝ} (hρ : 0 < ρ) (hηρ : η ≤ ρ ^ 2 / 4)
    (p : ℝ × ℂ) : ‖oval η p‖ < ρ := by
  have h1 := ridge_pos hη
  have h2 := ridge_lt hη hη1
  have h3 := width_lt hη hη1 p.2
  have h5 := sq_sqrt (width_pos hη p.2).le
  have h7 := norm_sq_eq (tame one_lt_two p.2)
  have h8 : ‖tame one_lt_two p.2‖ ^ 2 ≤ 4 := by
    nlinarith [norm_nonneg (tame one_lt_two p.2), norm_tame_le one_lt_two p.2]
  have h9 : cos (angle η p) ^ 2 ≤ 1 := cos_sq_le_one _
  have h10 : sin p.1 ^ 2 ≤ 1 := sin_sq_le_one _
  have h11 : ‖oval η p‖ ^ 2 < ρ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
    simp only [oval, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Real.norm_eq_abs,
      sq_abs]
    have e1 : (2 * ridge η * cos (angle η p)) ^ 2 ≤ 4 * ridge η ^ 2 := by
      rw [mul_pow]
      nlinarith [sq_nonneg (ridge η)]
    have e2 : (√(width η p.2) * sin p.1) ^ 2 ≤ 4 * ridge η ^ 3 := by
      rw [mul_pow, h5]
      nlinarith [width_pos hη p.2]
    have e3 : (ridge η ^ 2 / 2 * (tame one_lt_two p.2).re) ^ 2 +
        (ridge η ^ 2 / 2 * (tame one_lt_two p.2).im) ^ 2 ≤ ridge η ^ 4 := by
      rw [mul_pow, mul_pow, ← mul_add, ← h7]
      nlinarith [sq_nonneg (ridge η ^ 2)]
    have e4 : ridge η ^ 2 ≤ ρ ^ 2 / 12 := by
      rw [ridge_sq hη]
      linarith
    have e5 : ridge η ^ 3 ≤ ridge η ^ 2 / 3 := by nlinarith [sq_nonneg (ridge η)]
    have e6 : ridge η ^ 4 ≤ ridge η ^ 2 / 9 := by
      nlinarith [sq_nonneg (ridge η), sq_nonneg (ridge η ^ 2)]
    have e7 := pow_pos hρ 2
    linarith
  exact lt_of_pow_lt_pow_left₀ 2 hρ.le h11

/-- Distinct points of the solid torus have distinct images. -/
theorem oval_injective (hη : 0 < η) (hη1 : η ≤ 1 / 4) {s t : ℝ} {w w' : ℂ} (hw : ‖w‖ ≤ 1)
    (hw' : ‖w'‖ ≤ 1) (h : oval η (s, w) = oval η (t, w')) :
    w = w' ∧ ∃ k : ℤ, s - t = k * (2 * π) := by
  have h1 := ridge_pos hη
  have e0 := congrArg (fun x : EuclideanSpace ℝ (Fin 4) => x 0) h
  have e1 := congrArg (fun x : EuclideanSpace ℝ (Fin 4) => x 1) h
  have e2 := congrArg (fun x : EuclideanSpace ℝ (Fin 4) => x 2) h
  have e3 := congrArg (fun x : EuclideanSpace ℝ (Fin 4) => x 3) h
  simp only [oval, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    tame_of_norm_le one_lt_two hw, tame_of_norm_le one_lt_two hw'] at e0 e1 e2 e3
  have hr : ridge η ^ 2 / 2 ≠ 0 := by positivity
  obtain rfl : w = w' := Complex.ext (mul_left_cancel₀ hr e2) (mul_left_cancel₀ hr e3)
  refine ⟨rfl, ?_⟩
  have hsin : sin s = sin t := mul_left_cancel₀ (sqrt_pos.2 (width_pos hη w)).ne' e1
  have hcos : cos s = cos t := by
    have h2 := mul_left_cancel₀ (by positivity : 2 * ridge η ≠ 0) e0
    have hb : ∀ p : ℝ × ℂ, angle η p ∈ Icc 0 π := fun p => by
      have := neg_pi_div_two_le_arcsin (slope η p)
      have := arcsin_le_pi_div_two (slope η p)
      have := pi_pos
      unfold angle
      constructor <;> linarith
    have h3 := injOn_cos (hb _) (hb _) h2
    have h4 : arcsin (slope η (s, w)) = arcsin (slope η (t, w)) := by
      unfold angle at h3
      linarith
    have h5 := fun r => abs_lt.1 (abs_slope_lt hη hη1 (r, w))
    have h6 := injOn_arcsin ⟨(h5 s).1.le, (h5 s).2.le⟩ ⟨(h5 t).1.le, (h5 t).2.le⟩ h4
    refine mul_left_cancel₀ (sqrt_pos.2 (div_pos (width_pos hη w) ?_)).ne' h6
    positivity
  have hang : (s : Real.Angle) = t :=
    Real.Angle.cos_sin_inj (by simpa using hcos) (by simpa using hsin)
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 hang
  exact ⟨k, by rw [hk]; ring⟩

/-- The solid torus is immersed. -/
theorem fderiv_oval_injective (hη : 0 < η) (hη1 : η ≤ 1 / 4) (t : ℝ) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    Function.Injective (fderiv ℝ (oval η) (t, w)) := by
  have h1 := ridge_pos hη
  have hr : ridge η ^ 2 / 2 ≠ 0 := by positivity
  have hd := ((contDiff_oval hη hη1).differentiable (by simp)) (t, w)
  have hcoord : ∀ i : Fin 4, HasFDerivAt (fun p => oval η p i)
      ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).comp
        (fderiv ℝ (oval η) (t, w))) (t, w) := fun i =>
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).hasFDerivAt.comp (t, w)
      hd.hasFDerivAt
  -- the last two coordinates are the point of the disc
  have hdisc : HasFDerivAt (fun p : ℝ × ℂ => tame one_lt_two p.2)
      (ContinuousLinearMap.snd ℝ ℝ ℂ) (t, w) :=
    (HasFDerivAt.comp (t, w) (f := Prod.snd) (hasFDerivAt_tame one_lt_two hw) hasFDerivAt_snd)
  have h2 := ((Complex.reCLM.hasFDerivAt.comp (t, w) hdisc).const_mul (ridge η ^ 2 / 2)).unique
    (hcoord 2)
  have h3 := ((Complex.imCLM.hasFDerivAt.comp (t, w) hdisc).const_mul (ridge η ^ 2 / 2)).unique
    (hcoord 3)
  rw [injective_iff_map_eq_zero]
  rintro ⟨a, z⟩ h
  have hz : z = 0 := by
    have e2 := congrArg (fun φ : ℝ × ℂ →L[ℝ] ℝ => φ (a, z)) h2
    have e3 := congrArg (fun φ : ℝ × ℂ →L[ℝ] ℝ => φ (a, z)) h3
    simp [h] at e2 e3
    exact Complex.ext (e2.resolve_left h1.ne') (e3.resolve_left h1.ne')
  subst hz
  -- along the core the first two coordinates move
  have hline : HasDerivAt (fun s : ℝ => ((s, w) : ℝ × ℂ)) (1, 0) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t w)
  by_contra ha
  have ha' : a ≠ 0 := fun h0 => ha (by rw [h0]; rfl)
  have h0 : fderiv ℝ (oval η) (t, w) (1, 0) = 0 := by
    have h4 : ((a, 0) : ℝ × ℂ) = a • (1, 0) := by simp
    rw [h4, map_smul] at h
    exact (smul_eq_zero.1 h).resolve_left ha'
  have hcurve : ∀ i : Fin 4, HasDerivAt (fun s => oval η (s, w) i) 0 t := fun i => by
    have h5 := (hcoord i).comp_hasDerivAt t hline
    have h6 : ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).comp
        (fderiv ℝ (oval η) (t, w))) (1, 0) = 0 := by
      simp [h0]
    rwa [h6] at h5
  have hcos : cos t = 0 := by
    have h5 : HasDerivAt (fun s => √(width η w) * sin s) (√(width η w) * cos t) t :=
      (hasDerivAt_sin t).const_mul _
    exact (mul_eq_zero.1 (h5.unique (hcurve 1))).resolve_left (sqrt_pos.2 (width_pos hη w)).ne'
  have hs := abs_lt.1 (abs_slope_lt hη hη1 (t, w))
  have h6 : HasDerivAt (fun s => slope η (s, w)) (√(width η w / (4 * ridge η ^ 3)) * -sin t) t :=
    (hasDerivAt_cos t).const_mul √(width η w / (4 * ridge η ^ 3))
  have h7 := ((((((hasDerivAt_arcsin hs.1.ne' hs.2.ne).comp t h6).const_mul 2).const_add
    (2 * π)).div_const 3).cos).const_mul (2 * ridge η)
  have h8 := h7.unique (hcurve 0)
  have hα : 0 < sin (angle η (t, w)) := by
    have h9 := arcsin_lt_pi_div_two.2 hs.2
    have h10 := neg_pi_div_two_le_arcsin (slope η (t, w))
    have := pi_pos
    unfold angle
    exact sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hsin : sin t = 0 := by
    have h9 : 0 < 1 - slope η (t, w) ^ 2 := by nlinarith
    have h10 := (sqrt_pos.2 h9).ne'
    have h11 : √(width η w / (4 * ridge η ^ 3)) ≠ 0 :=
      (sqrt_pos.2 (div_pos (width_pos hη w) (by positivity))).ne'
    have h12 : 4 / 3 * ridge η * sin (angle η (t, w)) *
        (√(1 - slope η (t, w) ^ 2))⁻¹ * √(width η w / (4 * ridge η ^ 3)) * sin t = 0 := by
      rw [← h8, Function.comp_apply]
      unfold angle
      ring
    refine (mul_eq_zero.1 h12).resolve_left (mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ hα.ne')
      (inv_ne_zero h10)) h11)
    positivity
  have := sin_sq_add_cos_sq t
  rw [hsin, hcos] at this
  norm_num at this

/-- The solid torus lies on one side of the critical point of index one. -/
theorem oval_zero_lt (hη : 0 < η) (hη1 : η ≤ 1 / 4) (p : ℝ × ℂ) : oval η p 0 < √(η / 3) := by
  have h1 := ridge_pos hη
  have h3 := neg_pi_div_two_lt_arcsin.2 (abs_lt.1 (abs_slope_lt hη hη1 p)).1
  have h4 := arcsin_le_pi_div_two (slope η p)
  have h5 := pi_pos
  have h6 := cos_lt_cos_of_nonneg_of_le_pi (x := π / 3) (y := angle η p) (by linarith)
    (by unfold angle; linarith) (by unfold angle; linarith)
  rw [cos_pi_div_three] at h6
  show 2 * ridge η * cos (angle η p) < ridge η
  nlinarith

end Published5.Cerf.Oval
