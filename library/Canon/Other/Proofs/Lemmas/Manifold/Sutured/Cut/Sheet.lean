import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Cut
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# The values of a sheet map

A sheet map has values on the unit circle over the piece, so there it is determined by its
imaginary part and the sign of its real part. A diffeomorphism fixing a neighbourhood of the
outside of the piece carries a sheet to one.

## Main results

* `Canon.Sutured.Piece.IsSheet.contMDiff_im`
* `Canon.Sutured.Piece.IsSheet.eq_one_of_im_eq_zero`
* `Canon.Sutured.Piece.IsSheet.comp_symm`
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.Sutured.Piece.IsSheet

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {P : Piece N} {φ : N → ℂ}

/-- The imaginary part of a sheet map is smooth. -/
theorem contMDiff_im (hφ : P.IsSheet φ) :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => (φ y).im :=
  Complex.imCLM.contDiff.contMDiff.comp hφ.contMDiff

/-- On the piece the value is one where the imaginary part is zero and the real part is not
negative. -/
theorem eq_one_of_im_eq_zero (hφ : P.IsSheet φ) {x : N} (hx : 0 ≤ P.height x)
    (hi : (φ x).im = 0) (hr : 0 ≤ (φ x).re) : φ x = 1 := by
  have h : (φ x).re * (φ x).re + (φ x).im * (φ x).im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hφ.norm_eq_one x hx, one_pow]
  refine Complex.ext ?_ hi
  rw [hi] at h
  simp only [Complex.one_re]
  nlinarith

/-- A diffeomorphism fixing a neighbourhood of the closed outside of the piece carries a sheet to
one. -/
theorem comp_symm (hφ : P.IsSheet φ) (Θ : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N) {U : Set N} (hU : IsOpen U)
    (hsub : {x | P.height x ≤ 0} ⊆ U) (hfix : ∀ x ∈ U, Θ x = x) :
    P.IsSheet (φ ∘ Θ.symm) := by
  have hfix' : ∀ x ∈ U, Θ.symm x = x := fun x hx =>
    (congrArg Θ.symm (hfix x hx).symm).trans (Θ.symm_apply_apply x)
  have hev : ∀ x ∈ P.edge, (φ ∘ Θ.symm) =ᶠ[𝓝 x] φ := fun x hx =>
    eventually_of_mem (hU.mem_nhds (hsub (le_of_eq hx))) fun y hy => congrArg φ (hfix' y hy)
  have himev : ∀ x ∈ P.edge, (fun y => ((φ ∘ Θ.symm) y).im) =ᶠ[𝓝 x] fun y => (φ y).im :=
    fun x hx => (hev x hx).mono fun y hy => congrArg Complex.im hy
  have hside : ∀ x, 0 ≤ P.height x → 0 ≤ P.height (Θ.symm x) := fun x hx => by
    by_contra! hlt
    have h := hfix _ (hsub hlt.le)
    rw [Θ.apply_symm_apply] at h
    rw [← h] at hlt
    exact hlt.not_ge hx
  have hone : ∀ x ∈ P.edge, φ (Θ.symm x) = φ x := fun x hx => (hev x hx).self_of_nhds
  refine ⟨hφ.contMDiff.comp Θ.symm.contMDiff, fun x hx => hφ.norm_eq_one _ (hside x hx),
    fun x hx h1 h0 => hφ.regular _ (hside x hx) h1 ?_, fun x hx h1 => ?_, fun x hx hs h1 => ?_,
    fun x hx => ?_⟩
  · refine ContinuousLinearMap.ext fun w => ?_
    obtain ⟨u, rfl⟩ := (Θ.symm.mfderivToContinuousLinearEquiv (by simp) x).surjective w
    have hc : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) ((fun y => (φ y).im) ∘ Θ.symm) x u = 0 :=
      (DFunLike.congr_fun h0 u).trans rfl
    rw [mfderiv_comp_apply x ((hφ.contMDiff_im _).mdifferentiableAt (by simp))
      ((Θ.symm.contMDiff x).mdifferentiableAt (by simp))] at hc
    exact hc.trans rfl
  · rw [((EventuallyEq.refl _ P.height).prodMk (himev x hx)).mfderiv_eq]
    exact hφ.transverse x hx ((hone x hx).symm.trans h1)
  · rw [((EventuallyEq.refl _ P.height).prodMk
      ((EventuallyEq.refl _ P.sign).prodMk (himev x hx))).mfderiv_eq]
    exact hφ.transverse_sutures x hx hs ((hone x hx).symm.trans h1)
  · show φ (Θ.symm x) ≠ 1
    rw [hone x (P.filled_subset hx).1]
    exact hφ.ne_one_of_filled x hx

end Canon.Sutured.Piece.IsSheet
