/-
General position of plane curves by a vertical motion.
-/
import Canon.Lemmas.FurtherNotions.PlanarIsotopy.GeneralPosition

/-!
# General position of plane curves

A plane curve with vertical ends becomes a drawing, whose extrema are nondegenerate and have
different heights, when its points are moved vertically.  The motion is given by the height `g z` of
the point that is moved to `z`, a smooth function which increases along vertical lines.

## Main results

* `PlaneTangle.exists_isDrawing_vertical`.
-/

open Set FurtherNotions.PlanarIsotopy
open scoped ContDiff

noncomputable section

namespace PlaneTangle

/-- The height of the point that a vertical motion carries to `z` increases along vertical lines. -/
theorem fderiv_im_symm_pos {s t r : ℝ} {φ : ℂ ≃ₜ ℂ} (hφ : IsVerticalMotion s t r φ) (z : ℂ) :
    0 < fderiv ℝ (fun z => (φ.symm z).im) z Complex.I := by
  have h := (isOrientedDiffeo_iff.1 hφ.isOrientedDiffeo).symm
  have hd := (h.contDiff.differentiable (by simp) z).hasFDerivAt
  have him : fderiv ℝ (fun z => (φ.symm z).im) z Complex.I = (fderiv ℝ φ.symm z Complex.I).im :=
    DFunLike.congr_fun (Complex.imCLM.hasFDerivAt.comp z hd).fderiv Complex.I
  have hre : ∀ w, (fderiv ℝ φ.symm z w).re = w.re := fun w => by
    have h1 : (fun z => (φ.symm z).re) = Complex.reCLM := funext fun z => by
      conv_rhs => rw [← φ.apply_symm_apply z]
      exact (hφ.re_apply _).symm
    have h2 := (Complex.reCLM.hasFDerivAt.comp z hd).unique
      (h1 ▸ Complex.reCLM.hasFDerivAt (x := z))
    exact DFunLike.congr_fun h2 w
  have hdet := h.det_pos z
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix Complex.basisOneI,
    Matrix.det_fin_two] at hdet
  simpa [LinearMap.toMatrix_apply, hre, him] using hdet

/-- **General position by a vertical motion.** -/
theorem exists_isDrawing_vertical {S : Set ℂ} {A B : Set ℝ} (hS : IsClosed S)
    (hr : ∀ z ∈ S, |z.re| < 1 / 2) (hA : ∀ z : ℂ, z.im ≤ 0 → (z ∈ S ↔ z.re ∈ A))
    (hB : ∀ z : ℂ, 1 ≤ z.im → (z ∈ S ↔ z.re ∈ B)) (hc : ∀ z ∈ S, IsCurveAt S z)
    (X : Empty → ShadedPlanar.Colour) (v : Empty → ℂ) :
    ∃ (g : ℂ → ℝ) (w : List (ShadedPlanar.Slice Empty)), ContDiff ℝ ∞ g ∧
      (∀ z, 0 < fderiv ℝ g z Complex.I) ∧
      (∃ C, IsCompact C ∧ C ⊆ {z | |z.re| < 1 / 2 ∧ 0 < z.im ∧ z.im < 1} ∧ ∀ z ∉ C, g z = z.im) ∧
      IsDrawing X v 0 1 (1 / 2) A w B {z | (⟨z.re, g z⟩ : ℂ) ∈ S} := by
  obtain ⟨w, φ, hφ, -, h, -⟩ := exists_isDrawing_image (X := X) (v := v) hS hr hA hB
    (fun i => i.elim) (fun i => i.elim) fun z hz => .inr (hc z hz)
  obtain ⟨C, hC, hCO, hφC⟩ := hφ.exists_isCompact
  refine ⟨fun z => (φ.symm z).im, w,
    Complex.imCLM.contDiff.comp (isOrientedDiffeo_iff.1 hφ.isOrientedDiffeo).contDiff_symm,
    fderiv_im_symm_pos hφ,
    ⟨C, hC, hCO, fun z hz => congrArg Complex.im (φ.symm_apply_eq.2 (hφC z hz).symm)⟩, ?_⟩
  convert h using 1
  ext z
  have h1 : φ.symm z = ⟨z.re, (φ.symm z).im⟩ := Complex.ext (by
    conv_rhs => rw [← φ.apply_symm_apply z]
    exact (hφ.re_apply _).symm) rfl
  rw [mem_ofPred_eq, ← h1, φ.image_eq_preimage_symm]
  rfl

end PlaneTangle
