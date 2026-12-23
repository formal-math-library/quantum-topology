/-
The two internal discs of the multiplication 1-tangle cannot be exchanged.
-/
import Canon.Lemmas.Planar.MultiplicationTangle
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# The internal discs of the multiplication tangle cannot be exchanged

An orientation-preserving diffeomorphism of the plane that keeps the strings and the black region
of the multiplication `1`-tangle does not exchange its two internal discs.  Along the middle
string, which lies on the imaginary axis, such a map would have to go downwards somewhere, while
the black side, on the right, forces it to go upwards everywhere.

* `PlanarAlgebra.MulPicture.det_eq_re_im`: the determinant of a real-linear map of the plane.
* `PlanarAlgebra.MulPicture.not_exchange`: no such diffeomorphism exists.
* `PlanarAlgebra.MulPicture.not_equiv_swap`: the multiplication tangle is not equivalent to the
  multiplication tangle with its internal discs exchanged.
-/

open Set Complex Metric PlanarCurve Filter Topology
open scoped ContDiff Real

namespace PlanarAlgebra.MulPicture

/-- The determinant of a real-linear map of the plane, from the images of `1` and `i`. -/
theorem det_eq_re_im (L : ℂ →ₗ[ℝ] ℂ) :
    LinearMap.det L = (L 1).re * (L I).im - (L I).re * (L 1).im := by
  rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, Complex.coe_basisOneI_repr, Complex.coe_basisOneI]

/-- An orientation-preserving diffeomorphism of the plane that keeps the strings and the black
region of the multiplication tangle does not exchange its two internal discs: along the middle
string it would reverse the direction, and then carry the black side to the white side. -/
theorem not_exchange {φ : ℂ ≃ₜ ℂ} (hφ : IsOrientedDiffeo φ)
    (hsupp : φ '' mulCurves.support ⊆ mulCurves.support)
    (hblack : φ '' mulSide 1 ⊆ mulSide 1)
    (h12 : φ '' closedBall (axisPt (1 / 2)) (1 / 4) ⊆ closedBall (axisPt (-1 / 2)) (1 / 4))
    (h21 : φ '' closedBall (axisPt (-1 / 2)) (1 / 4) ⊆ closedBall (axisPt (1 / 2)) (1 / 4)) :
    False := by
  have hdiff : Differentiable ℝ φ := hφ.1.differentiable (by simp)
  have hre : ∀ y ∈ Icc (-1 / 4 : ℝ) (1 / 4), (φ (axisPt y)).re = 0 := by
    intro y hy
    have hmem : axisPt y ∈ mulCurves.support :=
      (mem_mulCurves_support _).2 ⟨axisPt_re y, 1, by simpa [axisPt_im, mulBot, mulTop] using hy⟩
    exact ((mem_mulCurves_support _).1 (hsupp ⟨_, hmem, rfl⟩)).1
  have hderiv : ∀ y : ℝ,
      HasDerivAt (fun y : ℝ => φ (axisPt y)) (fderiv ℝ φ (axisPt y) I) y := by
    intro y
    have h1 : HasDerivAt axisPt I y := by
      have h := ((hasDerivAt_id y).ofReal_comp).mul_const I
      simp only [id, ofReal_one, one_mul] at h
      exact h
    exact (hdiff (axisPt y)).hasFDerivAt.comp_hasDerivAt y h1
  have hreI : ∀ y ∈ Ioo (-1 / 4 : ℝ) (1 / 4), (fderiv ℝ φ (axisPt y) I).re = 0 := by
    intro y hy
    have h1 : HasDerivAt (fun y : ℝ => (φ (axisPt y)).re) (fderiv ℝ φ (axisPt y) I).re y :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt y (hderiv y)
    have h2 : HasDerivAt (fun y : ℝ => (φ (axisPt y)).re) 0 y := by
      refine (hasDerivAt_const y (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds hy.1 hy.2] with t ht
      exact hre t ⟨ht.1.le, ht.2.le⟩
    exact h1.unique h2
  have hre1 : ∀ y ∈ Ioo (-1 / 4 : ℝ) (1 / 4), 0 ≤ (fderiv ℝ φ (axisPt y) 1).re := by
    intro y hy
    have h1 : HasDerivAt (fun ε : ℝ => axisPt y + (ε : ℂ)) 1 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp).const_add (axisPt y)
    have h2 : HasDerivAt (fun ε : ℝ => φ (axisPt y + (ε : ℂ))) (fderiv ℝ φ (axisPt y) 1) 0 := by
      have hp : axisPt y + ((0 : ℝ) : ℂ) = axisPt y := by simp
      have hφ' : HasFDerivAt φ (fderiv ℝ φ (axisPt y)) (axisPt y + ((0 : ℝ) : ℂ)) := by
        rw [hp]
        exact (hdiff (axisPt y)).hasFDerivAt
      exact hφ'.comp_hasDerivAt 0 h1
    have h3 : HasDerivAt (fun ε : ℝ => (φ (axisPt y + (ε : ℂ))).re)
        (fderiv ℝ φ (axisPt y) 1).re 0 :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 h2
    refine ge_of_tendsto (HasDerivAt.tendsto_slope_zero_right h3) ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with t ht
    have hmem : axisPt y + (t : ℂ) ∈ mulSide 1 := by
      simp only [mulSide, mem_ofPred_eq, add_re, add_im, axisPt_re, axisPt_im, ofReal_re,
        ofReal_im, zero_add, add_zero, one_mul]
      refine ⟨?_, ht.1, ?_, ?_⟩ <;> nlinarith [hy.1, hy.2, ht.1, ht.2]
    have hpos := (hblack ⟨_, hmem, rfl⟩).2.1
    have h0 : (φ (axisPt y + ((0 : ℝ) : ℂ))).re = 0 := by
      simpa using hre y ⟨hy.1.le, hy.2.le⟩
    simp only [zero_add, smul_eq_mul]
    rw [h0, sub_zero]
    exact mul_nonneg (inv_nonneg.2 ht.1.le) (by linarith)
  have hgpos : ∀ y ∈ Ioo (-1 / 4 : ℝ) (1 / 4), 0 < (fderiv ℝ φ (axisPt y) I).im := by
    intro y hy
    have hdet := hφ.2.2 (axisPt y)
    rw [det_eq_re_im] at hdet
    simp only [ContinuousLinearMap.coe_coe] at hdet
    rw [hreI y hy, zero_mul, sub_zero] at hdet
    have h1 := hre1 y hy
    by_contra h
    push Not at h
    nlinarith [mul_nonpos_of_nonneg_of_nonpos h1 h]
  have hmono : StrictMonoOn (fun y : ℝ => (φ (axisPt y)).im) (Icc (-1 / 4 : ℝ) (1 / 4)) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    · exact fun y _ => ((Complex.imCLM.hasFDerivAt.comp_hasDerivAt y
        (hderiv y)).continuousAt).continuousWithinAt
    · intro y hy
      rw [interior_Icc] at hy
      have h : HasDerivAt (fun y : ℝ => (φ (axisPt y)).im) (fderiv ℝ φ (axisPt y) I).im y :=
        Complex.imCLM.hasFDerivAt.comp_hasDerivAt y (hderiv y)
      rw [h.deriv]
      exact hgpos y hy
  have hlt := hmono (left_mem_Icc.2 (by norm_num)) (right_mem_Icc.2 (by norm_num))
    (show (-1 / 4 : ℝ) < 1 / 4 by norm_num)
  have hA : (φ (axisPt (1 / 4))).im ≤ -1 / 4 := by
    have hmem : axisPt (1 / 4) ∈ closedBall (axisPt (1 / 2)) (1 / 4) := by
      rw [mem_closedBall, dist_axisPt]
      norm_num [abs_le]
    have h := h12 ⟨_, hmem, rfl⟩
    rw [mem_closedBall, dist_eq_norm] at h
    have him := (Complex.abs_im_le_norm (φ (axisPt (1 / 4)) - axisPt (-1 / 2))).trans h
    rw [sub_im, axisPt_im, abs_le] at him
    linarith [him.2]
  have hB : 1 / 4 ≤ (φ (axisPt (-1 / 4))).im := by
    have hmem : axisPt (-1 / 4) ∈ closedBall (axisPt (-1 / 2)) (1 / 4) := by
      rw [mem_closedBall, dist_axisPt]
      norm_num [abs_le]
    have h := h21 ⟨_, hmem, rfl⟩
    rw [mem_closedBall, dist_eq_norm] at h
    have him := (Complex.abs_im_le_norm (φ (axisPt (-1 / 4)) - axisPt (1 / 2))).trans h
    rw [sub_im, axisPt_im, abs_le] at him
    linarith [him.1]
  simp only at hlt
  linarith

/-- The multiplication tangle is not equivalent to the multiplication tangle with its two
internal discs exchanged. -/
theorem not_equiv_swap : ¬mulTangle.Equiv mulTangleSwap := by
  rintro ⟨φ, hφ, -, -, hdisc, hsupp, hblack⟩
  have h1 := (hdisc 1 1 rfl).1
  have h2 := (hdisc 2 2 rfl).1
  have e1 : mulTangle.diagram.disc 1 = closedBall (axisPt (1 / 2)) (1 / 4) :=
    mulChart_image_closedBall_succ 0
  have e2 : mulTangle.diagram.disc 2 = closedBall (axisPt (-1 / 2)) (1 / 4) :=
    mulChart_image_closedBall_succ 1
  have s1 : mulTangleSwap.diagram.disc 1 = mulTangle.diagram.disc 2 := rfl
  have s2 : mulTangleSwap.diagram.disc 2 = mulTangle.diagram.disc 1 := rfl
  rw [s1, e1, e2] at h1
  rw [s2, e1, e2] at h2
  exact not_exchange hφ hsupp.subset hblack.subset h1.subset h2.subset

end PlanarAlgebra.MulPicture
