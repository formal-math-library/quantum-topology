/-
The changes of the metric and of one-forms along a path of data are smooth.
-/
import Canon.Lemmas.MonopoleFloer.Levels.Slow
import Canon.Lemmas.MonopoleFloer.Levels.TimeDerivative

/-!
# The changes along a path of data

The changes of the metric and of one-forms along a smooth path of data depend smoothly on the time
and the point.

## Main results

* `FurtherProofs.MonopoleKnot.DataPath.contMDiff_strain`: the metrics.
* `FurtherProofs.MonopoleKnot.DataPath.contMDiff_formSpeed`: the one-forms.
-/

open scoped ContDiff Manifold Matrix
open Manifold SeibergWitten

noncomputable section

namespace FurtherProofs.MonopoleKnot.DataPath

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] (P : DataPath Y)

private theorem frameMatrix_inv (s : ℝ) (y : Y) :
    frameMatrix (P.isLocalFrameOn s) (P.frame 0) y =
      (frameMatrix (P.isLocalFrameOn 0) (P.frame s) y)⁻¹ := by
  refine (Matrix.inv_eq_left_inv ?_).symm
  rw [P.frameMatrix_mul, frameMatrix_self]

private theorem contMDiff_inv (i j : Fin 3) : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞ fun p : ℝ × Y =>
    frameMatrix (P.isLocalFrameOn p.1) (P.frame 0) p.2 i j := by
  simp only [P.frameMatrix_inv]
  exact contMDiff_inv_frameMatrix_family (P.isLocalFrameOn 0) P.isLocalFrameOn P.contMDiff_frame i j

/-- **The change of the metric** is smooth. -/
theorem contMDiff_strain (i j : Fin 3) :
    ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞ fun p : ℝ × Y => P.strain p.1 p.2 i j := by
  have h1 (i j : Fin 3) : IsSmoothFunctionFamily fun s y =>
      frameMatrix (P.isLocalFrameOn 0) (P.frame s) y i j := P.contMDiff_frame i j
  have h2 (i j : Fin 3) (p : ℝ × Y) :
      deriv (fun s => frameMatrix (P.isLocalFrameOn p.1) (P.frame s) p.2 i j) p.1 =
        ∑ k, deriv (fun s => frameMatrix (P.isLocalFrameOn 0) (P.frame s) p.2 i k) p.1 *
          frameMatrix (P.isLocalFrameOn p.1) (P.frame 0) p.2 k j := by
    refine HasDerivAt.deriv ((HasDerivAt.fun_sum (u := Finset.univ) fun k _ =>
      (((h1 i k).differentiableAt p.2 p.1).hasDerivAt.mul_const _)).congr_of_eventuallyEq
        (.of_forall fun s => ?_))
    exact (congrFun₂ (P.frameMatrix_mul p.1 0 s p.2) i j).symm
  have h3 (i j : Fin 3) : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞ fun p : ℝ × Y =>
      deriv (fun s => frameMatrix (P.isLocalFrameOn p.1) (P.frame s) p.2 i j) p.1 := by
    simp only [h2]
    exact .sum fun k _ => (h1 i k).deriv.mul (P.contMDiff_inv k j)
  exact ((h3 i j).add (h3 j i)).div_const 2

/-- **The change of one-forms** is smooth. -/
theorem contMDiff_formSpeed {l : ℝ → Y → Fin 3 → ℝ}
    (hl : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => l p.1 p.2) :
    ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => P.formSpeed l p.1 p.2 := by
  have h1 (k : Fin 3) : IsSmoothFunctionFamily fun s y =>
      ∑ j, frameMatrix (P.isLocalFrameOn s) (P.frame 0) y k j * l s y j :=
    ContMDiff.sum (t := Finset.univ) fun j _ =>
      (P.contMDiff_inv k j).mul (contMDiff_pi_space.1 hl j)
  have h2 (k : Fin 3) (p : ℝ × Y) : P.formSpeed l p.1 p.2 k =
      ∑ i, frameMatrix (P.isLocalFrameOn 0) (P.frame p.1) p.2 k i * deriv
        (fun s => ∑ j, frameMatrix (P.isLocalFrameOn s) (P.frame 0) p.2 i j * l s p.2 j) p.1 := by
    refine HasDerivAt.deriv ((HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
      (((h1 i).differentiableAt p.2 p.1).hasDerivAt.const_mul _)).congr_of_eventuallyEq
        (.of_forall fun s => ?_))
    change (frameMatrix (P.isLocalFrameOn s) (P.frame p.1) p.2 *ᵥ l s p.2) k = _
    rw [← P.frameMatrix_mul s 0 p.1 p.2, ← Matrix.mulVec_mulVec]
    rfl
  refine contMDiff_pi_space.2 fun k => ?_
  simp only [h2]
  exact .sum fun i _ => (P.contMDiff_frame k i).mul (h1 i).deriv

end FurtherProofs.MonopoleKnot.DataPath
