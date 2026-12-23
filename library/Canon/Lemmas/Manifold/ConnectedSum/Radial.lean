/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# Two radial diffeomorphisms of an inner product space

A radial map `x ↦ a (‖x‖²) • x` of an inner product space is smooth when the factor `a` is, and
two radial maps whose factors undo each other make a diffeomorphism.  This file gives two such
diffeomorphisms,

* `Manifold.radialStretch E`, the map `x ↦ (1 + ‖x‖⁴)^(1/4) • x`, and
* `Manifold.radialShrink E`, the map `x ↦ (1 + ‖x‖²)^(-1/4) • x`,

which fix the origin and satisfy `radialShrink (x / ‖x‖³) = radialStretch x / ‖radialStretch x‖²`
for `x ≠ 0` (`Manifold.radialShrink_cube_inv_smul`).  So a gluing of two punctured balls by the
map `x ↦ x / ‖x‖³` becomes, after these two changes of coordinates, the gluing by the inversion
`x ↦ x / ‖x‖²` in the unit sphere, and conversely.

The inverses are explicit: `y ↦ (2 / (1 + √(1 + 4 ‖y‖⁴)))^(1/4) • y` for the first and
`z ↦ ((‖z‖² + √(‖z‖⁴ + 4)) / 2)^(1/2) • z` for the second.
-/

open scoped ContDiff Manifold

noncomputable section

namespace Manifold

/-- The factor of the radial map `x ↦ (1 + ‖x‖⁴)^(1/4) • x`, as a function of `‖x‖²`. -/
def stretchFactor (t : ℝ) : ℝ := √(√(1 + t ^ 2))

/-- The factor of the inverse of the radial map with factor `stretchFactor`. -/
def stretchFactorInv (t : ℝ) : ℝ := √(√(2 / (1 + √(1 + 4 * t ^ 2))))

/-- The factor of the radial map `x ↦ (1 + ‖x‖²)^(-1/4) • x`, as a function of `‖x‖²`. -/
def shrinkFactor (t : ℝ) : ℝ := (√(√(1 + t)))⁻¹

/-- The factor of the inverse of the radial map with factor `shrinkFactor`. -/
def shrinkFactorInv (t : ℝ) : ℝ := √((t + √(t ^ 2 + 4)) / 2)

/-- The factor `stretchFactor` is positive. -/
theorem stretchFactor_pos (t : ℝ) : 0 < stretchFactor t :=
  Real.sqrt_pos.2 (Real.sqrt_pos.2 (by positivity))

/-- The factors `stretchFactor` and `stretchFactorInv` undo each other: the second radial map
after the first is the identity. -/
theorem stretchFactorInv_mul_stretchFactor (t : ℝ) :
    stretchFactorInv (stretchFactor t ^ 2 * t) * stretchFactor t = 1 := by
  have hs : stretchFactor t ^ 2 = √(1 + t ^ 2) := Real.sq_sqrt (Real.sqrt_nonneg _)
  have hs2 : √(1 + t ^ 2) ^ 2 = 1 + t ^ 2 := Real.sq_sqrt (by positivity)
  have h1 : 1 + 4 * (√(1 + t ^ 2) * t) ^ 2 = (1 + 2 * t ^ 2) ^ 2 := by
    rw [mul_pow, hs2]
    ring
  have h2 : 2 / (1 + √(1 + 4 * (√(1 + t ^ 2) * t) ^ 2)) = (1 + t ^ 2)⁻¹ := by
    rw [h1, Real.sqrt_sq (by positivity)]
    field_simp
    ring
  have h3 : stretchFactorInv (stretchFactor t ^ 2 * t) = (stretchFactor t)⁻¹ := by
    rw [hs, stretchFactorInv, h2, Real.sqrt_inv, Real.sqrt_inv, stretchFactor]
  rw [h3, inv_mul_cancel₀ (stretchFactor_pos t).ne']

/-- The factor `stretchFactorInv` is positive. -/
theorem stretchFactorInv_pos (t : ℝ) : 0 < stretchFactorInv t :=
  Real.sqrt_pos.2 (Real.sqrt_pos.2 (div_pos two_pos (by positivity)))

/-- The factors `stretchFactorInv` and `stretchFactor` undo each other: the first radial map
after the second is the identity. -/
theorem stretchFactor_mul_stretchFactorInv (t : ℝ) :
    stretchFactor (stretchFactorInv t ^ 2 * t) * stretchFactorInv t = 1 := by
  have hR : √(1 + 4 * t ^ 2) ^ 2 = 1 + 4 * t ^ 2 := Real.sq_sqrt (by positivity)
  have hR0 : 0 ≤ √(1 + 4 * t ^ 2) := Real.sqrt_nonneg _
  have hc : stretchFactorInv t ^ 2 = √(2 / (1 + √(1 + 4 * t ^ 2))) :=
    Real.sq_sqrt (Real.sqrt_nonneg _)
  have hc2 : √(2 / (1 + √(1 + 4 * t ^ 2))) ^ 2 = 2 / (1 + √(1 + 4 * t ^ 2)) :=
    Real.sq_sqrt (by positivity)
  have h1 : 1 + (√(2 / (1 + √(1 + 4 * t ^ 2))) * t) ^ 2 = (2 / (1 + √(1 + 4 * t ^ 2)))⁻¹ := by
    rw [mul_pow, hc2]
    field_simp
    nlinarith [hR]
  have h3 : stretchFactor (stretchFactorInv t ^ 2 * t) = (stretchFactorInv t)⁻¹ := by
    rw [hc, stretchFactor, h1, Real.sqrt_inv, Real.sqrt_inv, stretchFactorInv]
  rw [h3, inv_mul_cancel₀ (stretchFactorInv_pos t).ne']

/-- The factor `shrinkFactor` is positive at nonnegative numbers. -/
theorem shrinkFactor_pos {t : ℝ} (ht : 0 ≤ t) : 0 < shrinkFactor t :=
  inv_pos.2 (Real.sqrt_pos.2 (Real.sqrt_pos.2 (by positivity)))

/-- The factor `shrinkFactorInv` is positive at nonnegative numbers. -/
theorem shrinkFactorInv_pos {t : ℝ} (ht : 0 ≤ t) : 0 < shrinkFactorInv t :=
  Real.sqrt_pos.2 (div_pos (add_pos_of_nonneg_of_pos ht (Real.sqrt_pos.2 (by positivity)))
    two_pos)

/-- The factors `shrinkFactor` and `shrinkFactorInv` undo each other at nonnegative numbers: the
second radial map after the first is the identity. -/
theorem shrinkFactorInv_mul_shrinkFactor {t : ℝ} (ht : 0 ≤ t) :
    shrinkFactorInv (shrinkFactor t ^ 2 * t) * shrinkFactor t = 1 := by
  have hs0 : 0 < √(1 + t) := Real.sqrt_pos.2 (by positivity)
  have hs2 : √(1 + t) ^ 2 = 1 + t := Real.sq_sqrt (by positivity)
  have hp : shrinkFactor t ^ 2 = (√(1 + t))⁻¹ := by
    rw [shrinkFactor, inv_pow, Real.sq_sqrt (Real.sqrt_nonneg _)]
  have h1 : ((√(1 + t))⁻¹ * t) ^ 2 + 4 = ((t + 2) / √(1 + t)) ^ 2 := by
    rw [mul_pow, div_pow, inv_pow, hs2]
    field_simp
    ring
  have h2 : ((√(1 + t))⁻¹ * t + √(((√(1 + t))⁻¹ * t) ^ 2 + 4)) / 2 = √(1 + t) := by
    rw [h1, Real.sqrt_sq (by positivity)]
    field_simp
    nlinarith [hs2]
  have h3 : shrinkFactorInv (shrinkFactor t ^ 2 * t) = (shrinkFactor t)⁻¹ := by
    rw [hp, shrinkFactorInv, h2, shrinkFactor, inv_inv]
  rw [h3, inv_mul_cancel₀ (shrinkFactor_pos ht).ne']

/-- The factors `shrinkFactorInv` and `shrinkFactor` undo each other at nonnegative numbers: the
first radial map after the second is the identity. -/
theorem shrinkFactor_mul_shrinkFactorInv {t : ℝ} (ht : 0 ≤ t) :
    shrinkFactor (shrinkFactorInv t ^ 2 * t) * shrinkFactorInv t = 1 := by
  have hR : √(t ^ 2 + 4) ^ 2 = t ^ 2 + 4 := Real.sq_sqrt (by positivity)
  have hR0 : 0 < √(t ^ 2 + 4) := Real.sqrt_pos.2 (by positivity)
  have hμ : 0 < (t + √(t ^ 2 + 4)) / 2 := by positivity
  have hm : shrinkFactorInv t ^ 2 = (t + √(t ^ 2 + 4)) / 2 := Real.sq_sqrt hμ.le
  have h1 : 1 + (t + √(t ^ 2 + 4)) / 2 * t = ((t + √(t ^ 2 + 4)) / 2) ^ 2 := by
    nlinarith [hR]
  have h3 : shrinkFactor (shrinkFactorInv t ^ 2 * t) = (shrinkFactorInv t)⁻¹ := by
    rw [hm, shrinkFactor, h1, Real.sqrt_sq hμ.le, shrinkFactorInv]
  rw [h3, inv_mul_cancel₀ (shrinkFactorInv_pos ht).ne']

/-- The factor `stretchFactor` is smooth. -/
theorem contDiff_stretchFactor : ContDiff ℝ ∞ stretchFactor :=
  ((contDiff_const.add (contDiff_id.pow 2)).sqrt fun t => by positivity).sqrt
    fun t => (Real.sqrt_pos.2 (by positivity)).ne'

/-- The factor `stretchFactorInv` is smooth. -/
theorem contDiff_stretchFactorInv : ContDiff ℝ ∞ stretchFactorInv := by
  have h1 : ContDiff ℝ ∞ fun t : ℝ => √(1 + 4 * t ^ 2) :=
    (contDiff_const.add (contDiff_const.mul (contDiff_id.pow 2))).sqrt fun t => by positivity
  have h2 : ContDiff ℝ ∞ fun t : ℝ => 2 / (1 + √(1 + 4 * t ^ 2)) :=
    contDiff_const.div (contDiff_const.add h1) fun t => by positivity
  exact (h2.sqrt fun t => by positivity).sqrt fun t => (Real.sqrt_pos.2 (by positivity)).ne'

/-- The factor `shrinkFactor` is smooth at every nonnegative number. -/
theorem contDiffAt_shrinkFactor {t : ℝ} (ht : 0 ≤ t) : ContDiffAt ℝ ∞ shrinkFactor t :=
  (((contDiffAt_const.add contDiffAt_id).sqrt (by positivity)).sqrt
    (Real.sqrt_pos.2 (by positivity)).ne').inv
    (Real.sqrt_pos.2 (Real.sqrt_pos.2 (by positivity))).ne'

/-- The factor `shrinkFactorInv` is smooth. -/
theorem contDiff_shrinkFactorInv : ContDiff ℝ ∞ shrinkFactorInv := by
  have h1 : ContDiff ℝ ∞ fun t : ℝ => √(t ^ 2 + 4) :=
    ((contDiff_id.pow 2).add contDiff_const).sqrt fun t => by positivity
  refine ((contDiff_id.add h1).div_const 2).sqrt fun t => ?_
  have h2 : |t| < √(t ^ 2 + 4) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg t) (by linarith)
  have h3 := neg_abs_le t
  have : 0 < t + √(t ^ 2 + 4) := by linarith
  positivity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The radial map `x ↦ a (‖x‖²) • x` of an inner product space. -/
def radialMap (a : ℝ → ℝ) (x : E) : E := a (‖x‖ ^ 2) • x

/-- A radial map fixes the origin. -/
theorem radialMap_zero (a : ℝ → ℝ) : radialMap a (0 : E) = 0 :=
  smul_zero _

/-- A radial map is smooth when its factor is smooth at every nonnegative number. -/
theorem contDiff_radialMap {a : ℝ → ℝ} (ha : ∀ t, 0 ≤ t → ContDiffAt ℝ ∞ a t) :
    ContDiff ℝ ∞ (radialMap (E := E) a) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  exact ((ha _ (sq_nonneg ‖x‖)).comp x (contDiff_norm_sq ℝ).contDiffAt).smul contDiffAt_id

/-- The squared norm of the image of `x` under a radial map. -/
theorem norm_radialMap_sq (a : ℝ → ℝ) (x : E) :
    ‖radialMap a x‖ ^ 2 = a (‖x‖ ^ 2) ^ 2 * ‖x‖ ^ 2 := by
  rw [radialMap, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]

/-- The composite of two radial maps is a radial map. -/
theorem radialMap_radialMap (a b : ℝ → ℝ) (x : E) :
    radialMap b (radialMap a x) = (b (a (‖x‖ ^ 2) ^ 2 * ‖x‖ ^ 2) * a (‖x‖ ^ 2)) • x := by
  rw [radialMap, norm_radialMap_sq, radialMap, smul_smul]

/-- Two radial maps with smooth factors that undo each other, as a diffeomorphism. -/
def radialDiffeomorph (a b : ℝ → ℝ) (ha : ∀ t, 0 ≤ t → ContDiffAt ℝ ∞ a t)
    (hb : ∀ t, 0 ≤ t → ContDiffAt ℝ ∞ b t) (hab : ∀ t, 0 ≤ t → b (a t ^ 2 * t) * a t = 1)
    (hba : ∀ t, 0 ≤ t → a (b t ^ 2 * t) * b t = 1) : Diffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) E E ∞ where
  toFun := radialMap a
  invFun := radialMap b
  left_inv x := by rw [radialMap_radialMap, hab _ (sq_nonneg _), one_smul]
  right_inv x := by rw [radialMap_radialMap, hba _ (sq_nonneg _), one_smul]
  contMDiff_toFun := (contDiff_radialMap ha).contMDiff
  contMDiff_invFun := (contDiff_radialMap hb).contMDiff

variable (E) in
/-- The radial diffeomorphism `x ↦ (1 + ‖x‖⁴)^(1/4) • x`: close to the identity near the origin
and to `x ↦ ‖x‖ • x` far from it. -/
def radialStretch : Diffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) E E ∞ :=
  radialDiffeomorph stretchFactor stretchFactorInv (fun _ _ => contDiff_stretchFactor.contDiffAt)
    (fun _ _ => contDiff_stretchFactorInv.contDiffAt)
    (fun t _ => stretchFactorInv_mul_stretchFactor t)
    (fun t _ => stretchFactor_mul_stretchFactorInv t)

variable (E) in
/-- The radial diffeomorphism `x ↦ (1 + ‖x‖²)^(-1/4) • x`: close to the identity near the origin
and to `x ↦ ‖x‖^(-1/2) • x` far from it. -/
def radialShrink : Diffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) E E ∞ :=
  radialDiffeomorph shrinkFactor shrinkFactorInv (fun _ ht => contDiffAt_shrinkFactor ht)
    (fun _ _ => contDiff_shrinkFactorInv.contDiffAt)
    (fun _ ht => shrinkFactorInv_mul_shrinkFactor ht)
    (fun _ ht => shrinkFactor_mul_shrinkFactorInv ht)

/-- The diffeomorphism `radialStretch E` fixes the origin. -/
theorem radialStretch_zero : radialStretch E 0 = 0 :=
  radialMap_zero _

/-- The diffeomorphism `radialShrink E` fixes the origin. -/
theorem radialShrink_zero : radialShrink E 0 = 0 :=
  radialMap_zero _

/-- The inverse of `radialStretch E` fixes the origin. -/
theorem radialStretch_symm_zero : (radialStretch E).symm 0 = 0 :=
  radialMap_zero _

/-- The inverse of `radialShrink E` fixes the origin. -/
theorem radialShrink_symm_zero : (radialShrink E).symm 0 = 0 :=
  radialMap_zero _

/-- The two radial diffeomorphisms turn the map `x ↦ x / ‖x‖³` into the inversion
`x ↦ x / ‖x‖²` in the unit sphere. -/
theorem radialShrink_cube_inv_smul {x : E} (hx : x ≠ 0) :
    radialShrink E ((‖x‖ ^ 3)⁻¹ • x) = (‖radialStretch E x‖ ^ 2)⁻¹ • radialStretch E x := by
  have hr : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hq := stretchFactor_pos (‖x‖ ^ 2)
  change radialMap shrinkFactor ((‖x‖ ^ 3)⁻¹ • x) =
    (‖radialMap stretchFactor x‖ ^ 2)⁻¹ • radialMap stretchFactor x
  rw [norm_radialMap_sq, radialMap, radialMap, smul_smul, smul_smul, norm_smul, norm_inv,
    norm_pow, norm_norm]
  congr 1
  have h1 : ((‖x‖ ^ 3)⁻¹ * ‖x‖) ^ 2 = (‖x‖ ^ 4)⁻¹ := by
    field_simp
  have h2 : ∀ r : ℝ, 0 < r → √(√(1 + (r ^ 4)⁻¹)) * r = stretchFactor (r ^ 2) := by
    intro r hr
    have h3 : √(√(r ^ 4)) = r := by
      rw [show r ^ 4 = (r ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity), Real.sqrt_sq hr.le]
    calc √(√(1 + (r ^ 4)⁻¹)) * r = √(√(1 + (r ^ 4)⁻¹)) * √(√(r ^ 4)) := by rw [h3]
      _ = √(√((1 + (r ^ 4)⁻¹) * r ^ 4)) := by
        rw [← Real.sqrt_mul (Real.sqrt_nonneg _), ← Real.sqrt_mul (by positivity)]
      _ = stretchFactor (r ^ 2) := by
        rw [stretchFactor]
        congr 2
        field_simp
        ring
  rw [h1, shrinkFactor, ← h2 _ hr]
  field_simp

/-- The inverses of the two radial diffeomorphisms turn the inversion `x ↦ x / ‖x‖²` in the
unit sphere into the map `x ↦ x / ‖x‖³`. -/
theorem radialShrink_symm_sq_inv_smul {y : E} (hy : y ≠ 0) :
    (radialShrink E).symm ((‖y‖ ^ 2)⁻¹ • y) =
      (‖(radialStretch E).symm y‖ ^ 3)⁻¹ • (radialStretch E).symm y := by
  have hx : (radialStretch E).symm y ≠ 0 := fun h => hy <| by
    have h' := congrArg (radialStretch E) h
    rwa [Diffeomorph.apply_symm_apply, radialStretch_zero] at h'
  have hinj : Function.Injective (radialShrink E) := (radialShrink E).injective
  rw [← hinj.eq_iff, Diffeomorph.apply_symm_apply, radialShrink_cube_inv_smul hx,
    Diffeomorph.apply_symm_apply]

end Manifold
