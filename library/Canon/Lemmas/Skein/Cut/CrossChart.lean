/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Cut.CrossPictures
import Canon.Lemmas.Skein.HalfPlaneBall
import Canon.Lemmas.Skein.TangleSkeinStack
import Canon.Lemmas.Skein.GridAnalysis
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# The chart of a crossing at the boundary is an oriented ball

The chart `Skein.crossModel` of the crossing of two strands at the boundary of the thickened
half-plane sends the point with the plane coordinates `(p₀, p₁)`, `d = p₁ - p₀`, `s = p₀ + p₁`,
to the point `(11/8 - d / 16, twistCoord d s)` and keeps the heights.  This file shows that it
is injective, that it preserves the orientation, and that, followed by a chart `ψ × f` at the
boundary of an oriented surface, it is an oriented coordinate ball; and that it reads the
crossed strands `Skein.crossStrands` as the standard crossing of two ribbons.

## Main statements

* `Skein.twistCoord_eq_one_iff`, `Skein.twistCoord_eq_neg_one_iff`: the second coordinate of
  the chart is `± 1` exactly on the curves `s = ± smoothAbs d`.
* `Skein.strictMono_twistCoord`, `Skein.abs_twistCoord_lt`: it increases with `s` and stays in
  `(-√2, √2)`.
* `Skein.injective_crossHalfPlane`, `Skein.preserves_crossHalfPlane`: the plane chart is
  injective and preserves the orientation.
* `Skein.crossModel_mem_standardHalfBall`: the standard ball goes into the standard half-ball.
* `Skein.IsOrientedHalfDisc.isOrientedBall_crossModel`: the chart in a chart at the boundary of
  a surface is an oriented coordinate ball.
* `Skein.crossStrands_inter_image_crossModel`: in the chart, the crossed strands are the
  standard crossing of two ribbons.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

open HalfPlaneBand

/-! ### The second coordinate -/

/-- The second coordinate of the chart in terms of the rounded absolute value. -/
theorem twistCoord_eq (d s : ℝ) : twistCoord d s = √2 * s / √(s ^ 2 + smoothAbs d ^ 2) := by
  rw [twistCoord, sq (smoothAbs d), smoothAbs_mul_self]
  congr 2
  ring

/-- The second coordinate of the chart as the sine of an angle. -/
theorem twistCoord_eq_sin_arctan (d s : ℝ) :
    twistCoord d s = √2 * Real.sin (Real.arctan (s / smoothAbs d)) := by
  have ha := smoothAbs_pos d
  rw [Real.sin_arctan, twistCoord_eq]
  have h1 : 1 + (s / smoothAbs d) ^ 2 = (s ^ 2 + smoothAbs d ^ 2) / smoothAbs d ^ 2 := by
    field_simp
    ring
  rw [h1, Real.sqrt_div (by positivity), Real.sqrt_sq ha.le]
  field_simp

/-- The second coordinate of the chart increases strictly with its second variable. -/
theorem strictMono_twistCoord (d : ℝ) : StrictMono (twistCoord d) := by
  intro s s' hss
  rw [twistCoord_eq_sin_arctan, twistCoord_eq_sin_arctan]
  have ha := smoothAbs_pos d
  have h1 : s / smoothAbs d < s' / smoothAbs d := div_lt_div_of_pos_right hss ha
  have h2 := Real.arctan_strictMono h1
  have h3 := Real.strictMonoOn_sin
    ⟨(Real.neg_pi_div_two_lt_arctan _).le, (Real.arctan_lt_pi_div_two _).le⟩
    ⟨(Real.neg_pi_div_two_lt_arctan _).le, (Real.arctan_lt_pi_div_two _).le⟩ h2
  exact mul_lt_mul_of_pos_left h3 (by positivity)

/-- The second coordinate of the chart is odd in its second variable. -/
theorem twistCoord_neg (d s : ℝ) : twistCoord d (-s) = -twistCoord d s := by
  simp [twistCoord, neg_div]

/-- The second coordinate of the chart is even in its first variable. -/
theorem twistCoord_neg_left (d s : ℝ) : twistCoord (-d) s = twistCoord d s := by
  rw [twistCoord_eq, twistCoord_eq, smoothAbs_neg]

/-- The second coordinate of the chart is `1` on the curve `s = smoothAbs d`. -/
theorem twistCoord_smoothAbs (d : ℝ) : twistCoord d (smoothAbs d) = 1 := by
  have ha := smoothAbs_pos d
  rw [twistCoord_eq, ← two_mul, Real.sqrt_mul (by norm_num), Real.sqrt_sq ha.le]
  field_simp

/-- The second coordinate of the chart is `1` exactly on the curve `s = smoothAbs d`. -/
theorem twistCoord_eq_one_iff {d s : ℝ} : twistCoord d s = 1 ↔ s = smoothAbs d :=
  ⟨fun h => (strictMono_twistCoord d).injective (h.trans (twistCoord_smoothAbs d).symm),
    fun h => h ▸ twistCoord_smoothAbs d⟩

/-- The second coordinate of the chart is `-1` exactly on the curve `s = -smoothAbs d`. -/
theorem twistCoord_eq_neg_one_iff {d s : ℝ} : twistCoord d s = -1 ↔ s = -smoothAbs d := by
  constructor
  · intro h
    refine (strictMono_twistCoord d).injective ?_
    rw [twistCoord_neg, twistCoord_smoothAbs, h]
  · rintro rfl
    rw [twistCoord_neg, twistCoord_smoothAbs]

/-- The second coordinate of the chart lies strictly between `-√2` and `√2`. -/
theorem abs_twistCoord_lt (d s : ℝ) : |twistCoord d s| < √2 := by
  rw [twistCoord_eq_sin_arctan, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < √2)]
  have h : |Real.sin (Real.arctan (s / smoothAbs d))| < 1 := by
    rw [abs_lt]
    constructor
    · have := Real.strictMonoOn_sin ⟨le_rfl, by linarith [Real.pi_pos]⟩
        ⟨(Real.neg_pi_div_two_lt_arctan (s / smoothAbs d)).le,
          (Real.arctan_lt_pi_div_two _).le⟩ (Real.neg_pi_div_two_lt_arctan _)
      rwa [Real.sin_neg, Real.sin_pi_div_two] at this
    · have := Real.strictMonoOn_sin
        ⟨(Real.neg_pi_div_two_lt_arctan (s / smoothAbs d)).le,
          (Real.arctan_lt_pi_div_two _).le⟩ ⟨by linarith [Real.pi_pos], le_rfl⟩
          (Real.arctan_lt_pi_div_two _)
      rwa [Real.sin_pi_div_two] at this
  nlinarith [Real.sqrt_nonneg 2, Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]

/-- On the diagonal the second coordinate of the chart is `1` from `3/2` on. -/
theorem twistCoord_self_of_le {t : ℝ} (ht : 3 / 2 ≤ t) : twistCoord t t = 1 := by
  rw [twistCoord_eq_one_iff, smoothAbs_eq_abs_of_le (by rwa [abs_of_nonneg (by linarith)]),
    abs_of_nonneg (by linarith)]

/-- On the diagonal the second coordinate of the chart is `-1` up to `-3/2`. -/
theorem twistCoord_self_of_le_neg {t : ℝ} (ht : t ≤ -(3 / 2)) : twistCoord t t = -1 := by
  have h := twistCoord_self_of_le (t := -t) (by linarith)
  rw [twistCoord_neg_left, twistCoord_neg] at h
  linarith

/-- The square of the second coordinate of the chart is less than `2`. -/
theorem twistCoord_sq_lt_two (d s : ℝ) : twistCoord d s ^ 2 < 2 := by
  have h := abs_twistCoord_lt d s
  have h0 := abs_nonneg (twistCoord d s)
  have h2 : |twistCoord d s| ^ 2 < √2 ^ 2 := by gcongr
  rwa [sq_abs, Real.sq_sqrt (by norm_num)] at h2

/-- The second variable recovered from the second coordinate of the chart: the inverse of the
chart in its second variable. -/
theorem twistCoord_mul_smoothAbs_div_sqrt (d s : ℝ) :
    twistCoord d s * smoothAbs d / √(2 - twistCoord d s ^ 2) = s := by
  have ha := smoothAbs_pos d
  have hR : 0 < s ^ 2 + smoothAbs d ^ 2 := by positivity
  have h2 : 2 - twistCoord d s ^ 2 = 2 * smoothAbs d ^ 2 / (s ^ 2 + smoothAbs d ^ 2) := by
    rw [twistCoord_eq, div_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt hR.le]
    field_simp
    ring
  have h3 : √(2 - twistCoord d s ^ 2) = √2 * smoothAbs d / √(s ^ 2 + smoothAbs d ^ 2) := by
    rw [h2, Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num), Real.sqrt_sq ha.le]
  rw [h3, twistCoord_eq]
  have h4 := Real.sqrt_pos.2 hR
  field_simp

/-- The second coordinate of the chart, composed with smooth functions, is smooth. -/
theorem contDiff_twistCoord_comp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {D S : F → ℝ} (hD : ContDiff ℝ ∞ D) (hS : ContDiff ℝ ∞ S) :
    ContDiff ℝ ∞ fun x => twistCoord (D x) (S x) := by
  have he : (fun x => twistCoord (D x) (S x)) =
      fun x => √2 * S x / √(S x ^ 2 + smoothAbs (D x) ^ 2) :=
    funext fun x => twistCoord_eq _ _
  rw [he]
  have h1 : ContDiff ℝ ∞ fun x => S x ^ 2 + smoothAbs (D x) ^ 2 :=
    (hS.pow 2).add ((contDiff_smoothAbs.comp hD).pow 2)
  have hpos : ∀ x, 0 < S x ^ 2 + smoothAbs (D x) ^ 2 :=
    fun x => by have := smoothAbs_pos (D x); positivity
  have h2 := h1.sqrt fun x => (hpos x).ne'
  exact (contDiff_const.mul hS).div h2 fun x => (Real.sqrt_pos.2 (hpos x)).ne'

/-- The second coordinate of the chart is smooth in both variables. -/
theorem contDiff_twistCoord :
    ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 2) => twistCoord (q 1 - q 0) (q 0 + q 1) :=
  contDiff_twistCoord_comp (by fun_prop) (by fun_prop)

/-- The derivative of the second coordinate of the chart in the direction of its second
variable is positive. -/
theorem exists_hasDerivAt_twistCoord_pos (d s : ℝ) :
    ∃ y' : ℝ, 0 < y' ∧ HasDerivAt (fun t : ℝ => twistCoord d (s + 2 * t)) y' 0 := by
  have ha := smoothAbs_pos d
  have h1 : HasDerivAt (fun t : ℝ => (s + 2 * t) / smoothAbs d) (2 / smoothAbs d) 0 := by
    have := (((hasDerivAt_id (0 : ℝ)).const_mul 2).const_add s).div_const (smoothAbs d)
    simpa using this
  have h2 := (Real.hasDerivAt_arctan ((s + 2 * 0) / smoothAbs d)).comp 0 h1
  have h3 := ((Real.hasDerivAt_sin _).comp 0 h2).const_mul (√2)
  refine ⟨_, ?_, h3.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t =>
    twistCoord_eq_sin_arctan d (s + 2 * t))⟩
  have hcos := Real.cos_arctan_pos ((s + 2 * 0) / smoothAbs d)
  positivity

/-! ### The plane chart -/

/-- The compression of the first coordinate of the chart has positive values. -/
theorem scaledCompress_cross_pos (t : ℝ) : 0 < scaledCompress (11 / 8) (1 / 8) 1 t := by
  have h := abs_scaledCompress_sub_lt (m := 11 / 8) (w := 1 / 8) (ε := 1) (by norm_num)
    one_pos t
  rw [abs_lt] at h
  linarith [h.1]

/-- The first coordinate of a point of the plane chart. -/
theorem crossHalfPlane_val_zero (q : EuclideanSpace ℝ (Fin 2)) :
    (crossHalfPlane q).val 0 = scaledCompress (11 / 8) (1 / 8) 1 (11 / 8 + (q 0 - q 1) / 16) := by
  rw [crossHalfPlane, pt_val_zero, max_eq_left (scaledCompress_cross_pos _).le]

/-- The second coordinate of a point of the plane chart. -/
theorem crossHalfPlane_val_one (q : EuclideanSpace ℝ (Fin 2)) :
    (crossHalfPlane q).val 1 = twistCoord (q 1 - q 0) (q 0 + q 1) := by
  rw [crossHalfPlane, pt_val_one]

/-- The first coordinate of a point of the plane chart where `|q₁ - q₀| ≤ 6`. -/
theorem crossHalfPlane_val_zero_of_abs_le {q : EuclideanSpace ℝ (Fin 2)}
    (hq : |q 1 - q 0| ≤ 6) : (crossHalfPlane q).val 0 = 11 / 8 - (q 1 - q 0) / 16 := by
  rw [crossHalfPlane_val_zero, scaledCompress_of_abs_le (by norm_num) one_pos]
  · ring
  · rw [abs_le] at hq ⊢
    constructor <;> linarith [hq.1, hq.2]

/-- The plane chart is smooth. -/
theorem contMDiff_crossHalfPlane : ContMDiff (𝓡 2) (𝓡∂ 2) ∞ crossHalfPlane := by
  have h := contMDiffOn_pt (E' := EuclideanSpace ℝ (Fin 2)) (n := ∞) (T := univ)
    (x := fun q => scaledCompress (11 / 8) (1 / 8) 1 (11 / 8 + (q 0 - q 1) / 16))
    (y := fun q => twistCoord (q 1 - q 0) (q 0 + q 1))
    ((contDiff_scaledCompress _ _ _).comp (by fun_prop)).contDiffOn
    contDiff_twistCoord.contDiffOn (fun q _ => (scaledCompress_cross_pos _).le)
  exact contMDiffOn_univ.1 h

/-- The differential of the plane chart. -/
theorem mfderiv_crossHalfPlane (x : EuclideanSpace ℝ (Fin 2)) :
    mfderiv (𝓡 2) (𝓡∂ 2) crossHalfPlane x =
      planeMap
        ((deriv (scaledCompress (11 / 8) (1 / 8) 1) (11 / 8 + (x 0 - x 1) / 16) * (1 / 16)) •
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) - EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)))
        (fderiv ℝ (fun q : EuclideanSpace ℝ (Fin 2) => twistCoord (q 1 - q 0) (q 0 + q 1))
          x) := by
  have hin : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) => 11 / 8 + (q 0 - q 1) / 16)
      ((1 / 16 : ℝ) •
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) - EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)))
      x := by
    have h := (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.sub
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt (x := x)).const_mul
        (1 / 16 : ℝ)).const_add (11 / 8)
    refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun q => ?_)
    change 11 / 8 + (q 0 - q 1) / 16 = 11 / 8 + 1 / 16 * (q 0 - q 1)
    ring
  have hsc : HasDerivAt (scaledCompress (11 / 8) (1 / 8) 1)
      (deriv (scaledCompress (11 / 8) (1 / 8) 1) (11 / 8 + (x 0 - x 1) / 16))
      (11 / 8 + (x 0 - x 1) / 16) :=
    ((contDiff_scaledCompress _ _ _).differentiable (by simp) _).hasDerivAt
  have hx : HasFDerivWithinAt
      (fun q : EuclideanSpace ℝ (Fin 2) =>
        scaledCompress (11 / 8) (1 / 8) 1 (11 / 8 + (q 0 - q 1) / 16))
      ((deriv (scaledCompress (11 / 8) (1 / 8) 1) (11 / 8 + (x 0 - x 1) / 16) * (1 / 16)) •
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) - EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)))
      univ x := by
    have h := hsc.comp_hasFDerivAt x hin
    rw [smul_smul] at h
    exact h.hasFDerivWithinAt
  have hy : HasFDerivWithinAt
      (fun q : EuclideanSpace ℝ (Fin 2) => twistCoord (q 1 - q 0) (q 0 + q 1))
      (fderiv ℝ (fun q : EuclideanSpace ℝ (Fin 2) => twistCoord (q 1 - q 0) (q 0 + q 1)) x)
      univ x :=
    (contDiff_twistCoord.differentiable (by simp) x).hasFDerivAt.hasFDerivWithinAt
  have h := hasMFDerivWithinAt_pt (mem_univ x) hx hy
    (fun q _ => (scaledCompress_cross_pos _).le)
  exact (hasMFDerivWithinAt_univ.1 h).mfderiv

/-- The derivative of the second coordinate of the chart in the diagonal direction is
positive. -/
theorem fderiv_twistCoord_diag_pos (x : EuclideanSpace ℝ (Fin 2)) :
    0 < fderiv ℝ (fun q : EuclideanSpace ℝ (Fin 2) => twistCoord (q 1 - q 0) (q 0 + q 1)) x
      (EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1) := by
  obtain ⟨y', hy', hd⟩ := exists_hasDerivAt_twistCoord_pos (x 1 - x 0) (x 0 + x 1)
  have hg : HasFDerivAt
      (fun q : EuclideanSpace ℝ (Fin 2) => twistCoord (q 1 - q 0) (q 0 + q 1))
      (fderiv ℝ (fun q : EuclideanSpace ℝ (Fin 2) => twistCoord (q 1 - q 0) (q 0 + q 1)) x)
      (x + (0 : ℝ) • (EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1 :
        EuclideanSpace ℝ (Fin 2))) := by
    rw [zero_smul, add_zero]
    exact (contDiff_twistCoord.differentiable (by simp) x).hasFDerivAt
  have hline : HasDerivAt (fun t : ℝ => x + t • (EuclideanSpace.single 0 1 +
      EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 2)))
      (EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 2)) 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single 0 1 +
      EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 2))).const_add x
    simpa using this
  have hcomp := hg.comp_hasDerivAt 0 hline
  have heq : (fun t : ℝ => twistCoord (x 1 - x 0) (x 0 + x 1 + 2 * t)) =
      (fun q : EuclideanSpace ℝ (Fin 2) => twistCoord (q 1 - q 0) (q 0 + q 1)) ∘
        fun t : ℝ => x + t • (EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1 :
          EuclideanSpace ℝ (Fin 2)) := by
    funext t
    simp only [Function.comp_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    congr 1
    · simp
    · simp
      ring
  rw [heq] at hd
  rw [← hd.unique hcomp]
  exact hy'

/-- The plane chart preserves the orientation. -/
theorem preserves_crossHalfPlane :
    (Manifold.Orientation.euclidean 2).Preserves halfPlaneOrientation crossHalfPlane :=
  fun x => by
  refine Manifold.Orientation.preservesAt_of_det_mfderiv_pos rfl rfl
    (mfderiv_crossHalfPlane x) ?_
  have hd := deriv_scaledCompress_pos (m := 11 / 8) (w := 1 / 8) (ε := 1) (by norm_num)
    one_pos (11 / 8 + (x 0 - x 1) / 16)
  have hy := fderiv_twistCoord_diag_pos x
  rw [map_add] at hy
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, planeMap_apply_zero, planeMap_apply_one]
  rw [one_div] at hd
  have h := mul_pos (mul_pos hd (by norm_num : (0 : ℝ) < 16⁻¹)) hy
  rw [mul_add] at h
  linarith

/-- The plane chart is injective. -/
theorem injective_crossHalfPlane : Function.Injective crossHalfPlane := by
  intro q q' hqq
  have e0 := crossHalfPlane_val_zero q
  have e1 := crossHalfPlane_val_one q
  rw [hqq, crossHalfPlane_val_zero] at e0
  rw [hqq, crossHalfPlane_val_one] at e1
  have hd : q 1 - q 0 = q' 1 - q' 0 := by
    have := (strictMono_scaledCompress (m := 11 / 8) (w := 1 / 8) (ε := 1) (by norm_num)
      one_pos).injective e0
    linarith
  rw [hd] at e1
  have hs : q 0 + q 1 = q' 0 + q' 1 := ((strictMono_twistCoord _).injective e1).symm
  ext i
  fin_cases i
  · change q 0 = q' 0
    linarith
  · change q 1 = q' 1
    linarith

/-- In the square the difference of the coordinates is at most `6`. -/
theorem abs_sub_le_six_of_mem {q : EuclideanSpace ℝ (Fin 2)} (hq : ∀ i, |q i| ≤ 3) :
    |q 1 - q 0| ≤ 6 := by
  have h0 := abs_le.1 (hq 0)
  have h1 := abs_le.1 (hq 1)
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- The plane chart sends the square into the part `1 ≤ x₀ ≤ 7/4`, `|x₁| < √2` of the
half-plane. -/
theorem crossHalfPlane_mem {q : EuclideanSpace ℝ (Fin 2)} (hq : ∀ i, |q i| ≤ 3) :
    1 ≤ (crossHalfPlane q).val 0 ∧ (crossHalfPlane q).val 0 ≤ 7 / 4 ∧
      |(crossHalfPlane q).val 1| < √2 := by
  have h6 := abs_sub_le_six_of_mem hq
  rw [crossHalfPlane_val_zero_of_abs_le h6, crossHalfPlane_val_one]
  rw [abs_le] at h6
  exact ⟨by linarith, by linarith, abs_twistCoord_lt _ _⟩

/-- The plane chart sends the square into the standard half-disc. -/
theorem crossHalfPlane_mem_standardHalfDisc {q : EuclideanSpace ℝ (Fin 2)}
    (hq : ∀ i, |q i| ≤ 3) : crossHalfPlane q ∈ standardHalfDisc := by
  obtain ⟨h1, h2, h3⟩ := crossHalfPlane_mem hq
  have h4 : √2 < 3 := by
    nlinarith [Real.sqrt_nonneg 2, Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  exact Fin.forall_fin_two.2 ⟨abs_le.2 ⟨by linarith, by linarith⟩, by linarith⟩

/-! ### The ball -/

/-- The chart of the crossing sends the standard ball into the standard half-ball. -/
theorem crossModel_mem_standardHalfBall {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ standardBall) : crossModel p ∈ standardHalfBall := by
  refine ⟨crossHalfPlane_mem_standardHalfDisc (q := !₂[p 0, p 1]) ?_, abs_le.1 (hp 2)⟩
  exact Fin.forall_fin_two.2 ⟨hp 0, hp 1⟩

/-- The coordinates of a point of the chart of the crossing, for a point of the standard
ball. -/
theorem crossModel_val {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ standardBall) :
    (crossModel p).1.val 0 = 11 / 8 - (p 1 - p 0) / 16 ∧
      (crossModel p).1.val 1 = twistCoord (p 1 - p 0) (p 0 + p 1) ∧ (crossModel p).2 = p 2 := by
  have h6 : |(!₂[p 0, p 1] : EuclideanSpace ℝ (Fin 2)) 1 -
      (!₂[p 0, p 1] : EuclideanSpace ℝ (Fin 2)) 0| ≤ 6 :=
    abs_sub_le_six_of_mem (Fin.forall_fin_two.2 ⟨hp 0, hp 1⟩)
  exact ⟨crossHalfPlane_val_zero_of_abs_le h6, crossHalfPlane_val_one _, rfl⟩

/-- The chart of the crossing sends the standard ball into the standard half-ball. -/
theorem image_crossModel_standardBall_subset : crossModel '' standardBall ⊆ standardHalfBall := by
  rintro _ ⟨p, hp, rfl⟩
  exact crossModel_mem_standardHalfBall hp

/-- The chart of the crossing sends the upper ribbon of the standard crossing to the upper one
of the crossed strands: the point of parameters `(x, s)` goes to the point over
`x₀ = 11/8 + x / 16` on the graph of `Skein.crossUpperY`, at the height
`crossUpperZ x₀ + s / 4`. -/
theorem crossModel_overRibbon {x : ℝ} (hx : |x| ≤ 6) (s : ℝ) :
    crossModel (overRibbon (x, s)) =
      (pt (11 / 8 + x / 16) (crossUpperY (11 / 8 + x / 16)),
        crossUpperZ (11 / 8 + x / 16) + s / 4) := by
  rw [abs_le] at hx
  have h0 : (overRibbon (x, s)) 0 = x := by simp [overRibbon]
  have h1 : (overRibbon (x, s)) 1 = 0 := by simp [overRibbon]
  have h2 : (overRibbon (x, s)) 2 = hill x + s / 4 := by simp [overRibbon]
  have hsc : scaledCompress (11 / 8) (1 / 8) 1 (11 / 8 + (x - 0) / 16) = 11 / 8 + x / 16 := by
    rw [sub_zero]
    refine scaledCompress_of_abs_le (by norm_num) one_pos ?_
    rw [abs_le]
    constructor <;> linarith [hx.1, hx.2]
  have hst : Real.smoothTransition (1 - (11 / 8 + x / 16)) = 0 :=
    Real.smoothTransition.zero_of_nonpos (by linarith [hx.1])
  have h16 : 16 * (11 / 8 + x / 16) - 22 = x := by ring
  refine Prod.ext ?_ ?_
  · change crossHalfPlane !₂[(overRibbon (x, s)) 0, (overRibbon (x, s)) 1] = _
    rw [h0, h1, crossHalfPlane]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hsc, crossUpperY, h16, zero_sub, add_zero, twistCoord_neg_left]
  · change (overRibbon (x, s)) 2 = _
    rw [h2, crossUpperZ, hst, h16, zero_add]

/-- The chart of the crossing sends the lower ribbon of the standard crossing to the lower one
of the crossed strands: the point of parameters `(y, s)` goes to the point over
`x₀ = 11/8 - y / 16` on the graph of `Skein.crossLowerY`, at the height
`crossLowerZ x₀ + s / 4`. -/
theorem crossModel_underRibbon {y : ℝ} (hy : |y| ≤ 6) (s : ℝ) :
    crossModel (underRibbon (y, s)) =
      (pt (11 / 8 - y / 16) (crossLowerY (11 / 8 - y / 16)),
        crossLowerZ (11 / 8 - y / 16) + s / 4) := by
  rw [abs_le] at hy
  have h0 : (underRibbon (y, s)) 0 = 0 := by simp [underRibbon]
  have h1 : (underRibbon (y, s)) 1 = y := by simp [underRibbon]
  have h2 : (underRibbon (y, s)) 2 = -hill y + s / 4 := by simp [underRibbon]
  have hsc : scaledCompress (11 / 8) (1 / 8) 1 (11 / 8 + (0 - y) / 16) = 11 / 8 - y / 16 := by
    rw [zero_sub, neg_div, ← sub_eq_add_neg]
    refine scaledCompress_of_abs_le (by norm_num) one_pos ?_
    rw [abs_le]
    constructor <;> linarith [hy.1, hy.2]
  have h16 : 16 * (11 / 8 - y / 16) - 22 = -y := by ring
  have hhill : hill (-y) = hill y := by simp [hill]
  refine Prod.ext ?_ ?_
  · change crossHalfPlane !₂[(underRibbon (y, s)) 0, (underRibbon (y, s)) 1] = _
    rw [h0, h1, crossHalfPlane]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hsc, crossLowerY, h16, sub_zero, zero_add, twistCoord_neg_left, twistCoord_neg, neg_neg]
  · change (underRibbon (y, s)) 2 = _
    rw [h2, crossLowerZ, h16, hhill]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {o : Manifold.Orientation I S} {ψ : EuclideanHalfSpace 2 → S} {f : ℝ → ℝ}

/-- **The chart of the crossing is an oriented coordinate ball**: followed by a chart `ψ × f`
at the boundary of an oriented surface, the chart of the crossing is an oriented coordinate
ball of the thickened surface. -/
theorem IsOrientedHalfDisc.isOrientedBall_crossModel (hψ : IsOrientedHalfDisc o ψ)
    (hf : IsHeightChange f) :
    IsOrientedBall (thickenedOrientation o) fun p => Prod.map ψ f (crossModel p) := by
  have h1 : ContMDiff (𝓡 2) I ∞ (ψ ∘ crossHalfPlane) := hψ.1.comp contMDiff_crossHalfPlane
  have h2 : (Manifold.Orientation.euclidean 2).Preserves o (ψ ∘ crossHalfPlane) := fun x =>
    (hψ.2.1 _).comp (preserves_crossHalfPlane x) (hψ.1.mdifferentiableAt (by simp))
      (contMDiff_crossHalfPlane.mdifferentiableAt (by simp))
  have h3 : InjOn (ψ ∘ crossHalfPlane) {q | ∀ i, |q i| ≤ 3} := fun q hq q' hq' hqq =>
    injective_crossHalfPlane (hψ.2.2.1 (crossHalfPlane_mem_standardHalfDisc hq)
      (crossHalfPlane_mem_standardHalfDisc hq') hqq)
  exact TangleStack.isOrientedBall_push (isOrientedBall_surfaceChart h1 h2 h3) hf.1 hf.2

/-! ### The crossed strands in the chart -/

/-- A point of the chart of the crossing lies on the crossed strands exactly when it comes from
a point of the standard crossing of two ribbons. -/
theorem crossModel_mem_crossStrands_iff {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ standardBall) :
    crossModel p ∈ crossStrands ↔ p ∈ ribbonCrossing := by
  obtain ⟨e0, e1, e2⟩ := crossModel_val hp
  have h6 := abs_le.1 (abs_sub_le_six_of_mem (q := !₂[p 0, p 1])
    (Fin.forall_fin_two.2 ⟨hp 0, hp 1⟩))
  have h6' : p 1 - p 0 ≤ 6 := h6.2
  have hx : 16 * (crossModel p).1.val 0 - 22 = -(p 1 - p 0) := by
    rw [e0]
    ring
  have hst : Real.smoothTransition (1 - (crossModel p).1.val 0) = 0 :=
    Real.smoothTransition.zero_of_nonpos (by rw [e0]; linarith)
  have hU : (crossModel p).1.val 1 = crossUpperY ((crossModel p).1.val 0) ↔ p 1 = 0 := by
    rw [crossUpperY, hx, e1, twistCoord_neg_left]
    constructor
    · intro h
      have := (strictMono_twistCoord _).injective h
      linarith
    · intro h
      rw [h]
      congr 1
      ring
  have hL : (crossModel p).1.val 1 = crossLowerY ((crossModel p).1.val 0) ↔ p 0 = 0 := by
    rw [crossLowerY, hx, e1, twistCoord_neg_left, ← twistCoord_neg, neg_neg]
    constructor
    · intro h
      have := (strictMono_twistCoord _).injective h
      linarith
    · intro h
      rw [h]
      congr 1
      ring
  have hUZ : p 1 = 0 → crossUpperZ ((crossModel p).1.val 0) =
      Real.smoothTransition (1 - p 0 * p 0) := fun h => by
    rw [crossUpperZ, hst, hx, zero_add, hill, h]
    congr 1
    ring
  have hLZ : p 0 = 0 → crossLowerZ ((crossModel p).1.val 0) =
      -Real.smoothTransition (1 - p 1 * p 1) := fun h => by
    rw [crossLowerZ, hx, hill, h]
    congr 2
    ring
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · have h := hU.1 h1
      rw [hUZ h, e2] at h2
      exact Or.inl ⟨h, h2⟩
    · have h := hL.1 h1
      rw [hLZ h, e2, sub_neg_eq_add] at h2
      exact Or.inr ⟨h, h2⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · refine Or.inl ⟨hU.2 h1, ?_⟩
      rw [hUZ h1, e2]
      exact h2
    · refine Or.inr ⟨hL.2 h1, ?_⟩
      rw [hLZ h1, e2, sub_neg_eq_add]
      exact h2

/-- **In the chart of the crossing the crossed strands are the standard crossing of two
ribbons.** -/
theorem crossStrands_inter_image_crossModel :
    crossStrands ∩ crossModel '' standardBall = crossModel '' (ribbonCrossing ∩ standardBall) := by
  ext x
  constructor
  · rintro ⟨hx, p, hp, rfl⟩
    exact ⟨p, ⟨(crossModel_mem_crossStrands_iff hp).1 hx, hp⟩, rfl⟩
  · rintro ⟨p, ⟨hp, hp'⟩, rfl⟩
    exact ⟨(crossModel_mem_crossStrands_iff hp').2 hp, p, hp', rfl⟩

end Skein
