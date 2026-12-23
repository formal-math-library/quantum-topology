/-
Weak derivatives along explicit frames of the space of triples of real numbers.
-/
import Canon.Manifold.FrameSobolev
import Canon.Lemmas.Manifold.FrameVolumeModel
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# Weak derivatives in the flat model and in a frame with divergence

For the coordinate frame `Manifold.stdFrame` of `Fin 3 → ℝ` the volume is Lebesgue measure, the
derivative along the `i`-th field is the partial derivative and the divergences vanish, so the
relation `Manifold.IsWeakFrameDeriv` is the classical one: `g` is a weak `i`-th partial
derivative of `f`.  Functions of class `C¹` have their partial derivatives as weak derivatives,
by integration by parts, and smooth functions with compact support lie in all the Sobolev
classes `Manifold.MemFrameL2Sobolev`.

The same holds for the frame `Manifold.expFrame`, whose first field has divergence `-1`: there
the divergence term of the relation is needed.

## Main results

* `Manifold.isWeakFrameDeriv_stdFrame_iff`
* `Manifold.isWeakFrameDeriv_stdFrame_of_contDiff`
* `Manifold.memFrameL2Sobolev_stdFrame_of_contDiff`
* `Manifold.isWeakFrameDeriv_expFrame`
-/

open scoped Manifold ContDiff Topology
open MeasureTheory Set

noncomputable section

namespace Manifold

section Triples

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

variable [CompleteSpace V]

/-- **The classical notion back.**  For the coordinate frame of `Fin 3 → ℝ` the function `g` is
a weak derivative of `f` along the `i`-th field if and only if, for every smooth real function
`w` with compact support, `w • g` and `∂ᵢ w • f` are integrable for Lebesgue measure and the
integral of `w • g` is minus the integral of `∂ᵢ w • f`. -/
theorem isWeakFrameDeriv_stdFrame_iff {i : Fin 3} {f g : (Fin 3 → ℝ) → V} :
    IsWeakFrameDeriv isLocalFrameOn_stdFrame i f g ↔
      ∀ w : (Fin 3 → ℝ) → ℝ, ContDiff ℝ ∞ w → HasCompactSupport w →
        Integrable (fun x => w x • g x) ∧
          Integrable (fun x => fderiv ℝ w x (Pi.single i 1) • f x) ∧
          ∫ x, w x • g x = -∫ x, fderiv ℝ w x (Pi.single i 1) • f x := by
  unfold IsWeakFrameDeriv
  simp only [frameVolume_stdFrame, frameDeriv_stdFrame_apply, frameDivergence_stdFrame_eq_zero,
    zero_mul, add_zero, contMDiff_iff_contDiff]

/-- **Classical derivatives are weak derivatives.**  A function of class `C¹` on `Fin 3 → ℝ`
has its `i`-th partial derivative as a weak derivative along the `i`-th field of the coordinate
frame: integration by parts. -/
theorem isWeakFrameDeriv_stdFrame_of_contDiff {f : (Fin 3 → ℝ) → V} (hf : ContDiff ℝ 1 f)
    (i : Fin 3) :
    IsWeakFrameDeriv isLocalFrameOn_stdFrame i f fun x => fderiv ℝ f x (Pi.single i 1) := by
  rw [isWeakFrameDeriv_stdFrame_iff]
  intro w hw hc
  have hwc : Continuous w := hw.continuous
  have hfc : Continuous f := hf.continuous
  have hf' : Continuous fun x => fderiv ℝ f x (Pi.single i 1) :=
    (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hw' : Continuous fun x => fderiv ℝ w x (Pi.single i 1) :=
    (hw.continuous_fderiv (by simp)).clm_apply continuous_const
  have h1 : Integrable fun x => w x • fderiv ℝ f x (Pi.single i 1) :=
    (hwc.smul hf').integrable_of_hasCompactSupport hc.smul_right
  have h2 : Integrable fun x => fderiv ℝ w x (Pi.single i 1) • f x :=
    (hw'.smul hfc).integrable_of_hasCompactSupport
      (hc.fderiv_apply (𝕜 := ℝ) (Pi.single i 1)).smul_right
  have h3 : Integrable fun x => w x • f x :=
    (hwc.smul hfc).integrable_of_hasCompactSupport hc.smul_right
  refine ⟨h1, h2, ?_⟩
  exact integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable h2 h1 h3
    (fun x _ => (hw.differentiable (by simp)).differentiableAt)
    (fun x _ => (hf.differentiable one_ne_zero).differentiableAt)

/-- Smooth functions with compact support on `Fin 3 → ℝ` lie in the Sobolev class `L²_k` of the
coordinate frame, for every `k`. -/
theorem memFrameL2Sobolev_stdFrame_of_contDiff (k : ℕ) {f : (Fin 3 → ℝ) → V}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    MemFrameL2Sobolev isLocalFrameOn_stdFrame k f := by
  induction k generalizing f with
  | zero =>
    show MemLp f 2 (frameVolume stdFrame)
    rw [frameVolume_stdFrame]
    exact hf.continuous.memLp_of_hasCompactSupport hc
  | succ k ih =>
    refine ⟨?_, fun i x => fderiv ℝ f x (Pi.single i 1), fun i => ⟨?_, ?_⟩⟩
    · rw [frameVolume_stdFrame]
      exact hf.continuous.memLp_of_hasCompactSupport hc
    · exact isWeakFrameDeriv_stdFrame_of_contDiff (hf.of_le (by simp)) i
    · exact ih ((hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const)
        (hc.fderiv_apply (𝕜 := ℝ) (Pi.single i 1))

/-- **Classical derivatives are weak derivatives, in a frame with divergence.**  For the frame
`∂/∂(x 0), exp (x 0) ∂/∂(x 1), ∂/∂(x 2)` of `Fin 3 → ℝ`, whose first field has divergence
`-1`, a continuously differentiable function has its derivative along each frame field as weak
derivative. -/
theorem isWeakFrameDeriv_expFrame {f : (Fin 3 → ℝ) → V} (hf : ContDiff ℝ 1 f) (i : Fin 3) :
    IsWeakFrameDeriv isLocalFrameOn_expFrame i f (frameDeriv expFrame i f) := fun _ hw hc =>
  integral_smul_frameDeriv_expFrame ((contMDiff_iff_contDiff.mp hw).of_le (by simp)) hc hf i

end Triples

end Manifold
