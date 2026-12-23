/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Other.Proofs.Lemmas.Analysis.SlitEnds
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

/-!
# Plane coordinates on the plane with two slits

The plane is sent onto the open disc and on to the plane without the two slits, so that the unit
circle goes to the preimage circle of radius `c`, directly or mirrored.

## Main declarations

* `slitCoord`: the coordinates;
* `norm_slitMap_symm_slitCoord_le_iff`, `circlePlace_slitCoord`: discs and places in them.
-/

open Metric Set Function OpenPartialHomeomorph
open scoped ContDiff

noncomputable section

namespace Complex

/-- The scaling that sends the unit circle to the circle of radius `c` in the ball. -/
def ballScale (c : ℝ) : ℝ := c / √(1 - c ^ 2)

/-- Coordinates of the whole plane on the plane with two slits, direct for `ε = 1` and mirrored
for `ε = -1`. -/
def slitCoord (c ε : ℝ) (z : ℝ × ℝ) : ℂ :=
  slitMap (univUnitBall (ballScale c • equivRealProdCLM.symm (ε * z.1, z.2)))

/-- The inverse of `slitCoord`. -/
def slitUncoord (c ε : ℝ) (w : ℂ) : ℝ × ℝ :=
  let v := equivRealProdCLM ((ballScale c)⁻¹ • univUnitBall.symm (slitMap.symm w))
  (ε * v.1, v.2)

variable {c c' ε : ℝ}

/-- The plane with two slits avoids their endpoints. -/
theorem doubleSlitPlane_subset_compl : doubleSlitPlane ⊆ ({-1, 1}ᶜ : Set ℂ) := fun z hz h => by
  rcases h with rfl | rfl <;> simp [mem_doubleSlitPlane] at hz

theorem ballScale_pos (hc : 0 < c) (hc1 : c < 1) : 0 < ballScale c :=
  div_pos hc (Real.sqrt_pos.2 (by nlinarith))

theorem ballScale_nonneg (hc : 0 ≤ c) : 0 ≤ ballScale c :=
  div_nonneg hc (Real.sqrt_nonneg _)

theorem ballScale_sq (hc1 : c ^ 2 < 1) : ballScale c ^ 2 = c ^ 2 / (1 - c ^ 2) := by
  rw [ballScale, div_pow, Real.sq_sqrt (by linarith)]

private theorem norm_univUnitBall_sq (v : ℂ) :
    ‖univUnitBall v‖ ^ 2 = ‖v‖ ^ 2 / (1 + ‖v‖ ^ 2) := by
  rw [univUnitBall_apply, norm_smul, mul_pow, norm_inv, inv_pow, Real.norm_eq_abs, sq_abs,
    Real.sq_sqrt (by positivity)]
  ring

private theorem univUnitBall_mem (v : ℂ) : univUnitBall v ∈ slitMap.source := by
  rw [slitMap_source]
  exact univUnitBall.map_source (mem_univ v)

theorem slitCoord_mem (c ε : ℝ) (z : ℝ × ℝ) : slitCoord c ε z ∈ doubleSlitPlane :=
  slitMap.map_source (univUnitBall_mem _)

theorem slitMap_symm_slitCoord (c ε : ℝ) (z : ℝ × ℝ) :
    slitMap.symm (slitCoord c ε z) =
      univUnitBall (ballScale c • equivRealProdCLM.symm (ε * z.1, z.2)) :=
  slitMap.left_inv (univUnitBall_mem _)

theorem slitUncoord_slitCoord (hc : 0 < c) (hc1 : c < 1) (hε : ε ^ 2 = 1) (z : ℝ × ℝ) :
    slitUncoord c ε (slitCoord c ε z) = z := by
  rw [slitUncoord, slitMap_symm_slitCoord, univUnitBall.left_inv (mem_univ _),
    inv_smul_smul₀ (ballScale_pos hc hc1).ne', ContinuousLinearEquiv.apply_symm_apply]
  ext
  · show ε * (ε * z.1) = z.1
    rw [← mul_assoc, ← sq, hε, one_mul]
  · rfl

theorem slitCoord_slitUncoord (hc : 0 < c) (hc1 : c < 1) (hε : ε ^ 2 = 1) {w : ℂ}
    (hw : w ∈ doubleSlitPlane) : slitCoord c ε (slitUncoord c ε w) = w := by
  simp only [slitUncoord, slitCoord]
  rw [← mul_assoc, ← sq, hε, one_mul, Prod.mk.eta, ContinuousLinearEquiv.symm_apply_apply,
    smul_inv_smul₀ (ballScale_pos hc hc1).ne',
    univUnitBall.right_inv (slitMap.map_target hw : slitMap.symm w ∈ ball (0 : ℂ) 1),
    slitMap.right_inv hw]

theorem contDiff_slitCoord (c ε : ℝ) : ContDiff ℝ ∞ (slitCoord c ε) :=
  contDiffOn_slitMap.comp_contDiff
    (contDiff_univUnitBall.comp ((equivRealProdCLM.symm.contDiff.comp
      ((contDiff_const.mul contDiff_fst).prodMk contDiff_snd)).const_smul (ballScale c)))
    fun _ => univUnitBall_mem _

theorem contDiffOn_slitUncoord (c ε : ℝ) : ContDiffOn ℝ ∞ (slitUncoord c ε) doubleSlitPlane := by
  have h : ContDiffOn ℝ ∞
      (fun w => equivRealProdCLM ((ballScale c)⁻¹ • univUnitBall.symm (slitMap.symm w)))
      doubleSlitPlane :=
    equivRealProdCLM.contDiff.comp_contDiffOn
      ((contDiffOn_univUnitBall_symm.comp contDiffOn_slitMap_symm fun _ hw =>
        slitMap.map_target hw).const_smul _)
  exact (contDiffOn_const.mul (contDiff_fst.comp_contDiffOn h)).prodMk
    (contDiff_snd.comp_contDiffOn h)

theorem injective_slitCoord (hc : 0 < c) (hc1 : c < 1) (hε : ε ^ 2 = 1) :
    Injective (slitCoord c ε) :=
  Function.LeftInverse.injective (slitUncoord_slitCoord hc hc1 hε)

theorem injective_fderiv_slitCoord (hc : 0 < c) (hc1 : c < 1) (hε : ε ^ 2 = 1) (z : ℝ × ℝ) :
    Injective (fderiv ℝ (slitCoord c ε) z) := by
  have hd := ((contDiff_slitCoord c ε).differentiable (by simp) z).hasFDerivAt
  have hu := (((contDiffOn_slitUncoord c ε).differentiableOn (by simp)).differentiableAt
    (isOpen_doubleSlitPlane.mem_nhds (slitCoord_mem c ε z))).hasFDerivAt
  have h := (hu.comp z hd).unique ((hasFDerivAt_id z).congr_of_eventuallyEq
    (Filter.Eventually.of_forall (slitUncoord_slitCoord hc hc1 hε)))
  intro v w e
  have := congrArg (fderiv ℝ (slitUncoord c ε) (slitCoord c ε z)) e
  rwa [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply, h] at this

private theorem norm_equiv_sq (hε : ε ^ 2 = 1) (z : ℝ × ℝ) :
    ‖equivRealProdCLM.symm (ε * z.1, z.2)‖ ^ 2 = z.1 ^ 2 + z.2 ^ 2 := by
  rw [← normSq_eq_norm_sq, normSq_apply]
  simp only [equivRealProdCLM_symm_apply_re, equivRealProdCLM_symm_apply_im]
  linear_combination z.1 ^ 2 * hε

/-- The squared modulus of the preimage of a point. -/
theorem norm_slitMap_symm_slitCoord_sq (c : ℝ) (hε : ε ^ 2 = 1) (z : ℝ × ℝ) :
    ‖slitMap.symm (slitCoord c ε z)‖ ^ 2 =
      ballScale c ^ 2 * (z.1 ^ 2 + z.2 ^ 2) / (1 + ballScale c ^ 2 * (z.1 ^ 2 + z.2 ^ 2)) := by
  rw [slitMap_symm_slitCoord, norm_univUnitBall_sq, norm_smul, mul_pow, norm_equiv_sq hε,
    Real.norm_eq_abs, sq_abs]

/-- The points inside the circle of radius `c'` are a round disc in the coordinates. -/
theorem norm_slitMap_symm_slitCoord_le_iff (hc : 0 < c) (hc1 : c < 1) (hc' : 0 ≤ c')
    (hc'1 : c' < 1) (hε : ε ^ 2 = 1) (z : ℝ × ℝ) :
    (‖slitMap.symm (slitCoord c ε z)‖ ≤ c' ↔
      z.1 ^ 2 + z.2 ^ 2 ≤ (ballScale c' / ballScale c) ^ 2) ∧
    (‖slitMap.symm (slitCoord c ε z)‖ = c' ↔
      z.1 ^ 2 + z.2 ^ 2 = (ballScale c' / ballScale c) ^ 2) := by
  have hs := pow_pos (ballScale_pos hc hc1) 2
  have h' : 0 < 1 - c' ^ 2 := by nlinarith
  rw [div_pow, ballScale_sq (c := c') (by nlinarith), le_div_iff₀ hs, eq_div_iff hs.ne',
    ← abs_norm (slitMap.symm _), ← abs_of_nonneg hc', ← sq_le_sq,
    abs_norm, ← sq_eq_sq₀ (norm_nonneg _) (abs_nonneg c'), sq_abs,
    norm_slitMap_symm_slitCoord_sq c hε]
  set S := z.1 ^ 2 + z.2 ^ 2
  have hd : 0 < 1 + ballScale c ^ 2 * S := by positivity
  rw [div_le_iff₀ hd, div_eq_iff hd.ne', le_div_iff₀ h', eq_div_iff h'.ne']
  constructor <;> constructor <;> intro <;> linarith

/-- The unit circle of the coordinates lies over the circle of radius `c`. -/
theorem norm_slitMap_symm_slitCoord_eq_iff (hc : 0 < c) (hc1 : c < 1) (hε : ε ^ 2 = 1)
    (z : ℝ × ℝ) : ‖slitMap.symm (slitCoord c ε z)‖ = c ↔ z.1 ^ 2 + z.2 ^ 2 = 1 := by
  rw [(norm_slitMap_symm_slitCoord_le_iff hc hc1 hc.le hc1 hε z).2,
    div_self (ballScale_pos hc hc1).ne', one_pow]

/-- On the unit circle the place is the place of the point of the plane, up to the mirror. -/
theorem circlePlace_slitCoord (hc : 0 < c) (hc1 : c < 1) (hε : ε ^ 2 = 1) {z : ℝ × ℝ}
    (hz : z.1 ^ 2 + z.2 ^ 2 = 1) :
    circlePlace (slitMap.symm (slitCoord c ε z)) = ε * (z.1 / (1 + z.2)) := by
  set v := equivRealProdCLM.symm (ε * z.1, z.2) with hv
  have hn : ‖v‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, norm_equiv_sq hε, hz, one_pow]
  rw [slitMap_symm_slitCoord, univUnitBall_apply, ← hv, smul_smul]
  set k := (√(1 + ‖ballScale c • v‖ ^ 2))⁻¹ * ballScale c
  have hk : 0 < k := mul_pos (inv_pos.2 (Real.sqrt_pos.2 (by positivity))) (ballScale_pos hc hc1)
  rw [circlePlace, norm_smul, hn, mul_one, smul_re, smul_im, Real.norm_of_nonneg hk.le,
    smul_eq_mul, smul_eq_mul, show k + k * v.im = k * (1 + v.im) by ring,
    mul_div_mul_left _ _ hk.ne', mul_div_assoc']
  simp [hv]

end Complex
