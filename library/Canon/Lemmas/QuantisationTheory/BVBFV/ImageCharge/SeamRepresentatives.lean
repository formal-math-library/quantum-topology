/-
Forms pulled back along a collar of a seam.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.ImageCharge.SeamGerm

/-!
# Representatives pulled back from a seam

A retraction `p` onto a seam gives, through a local diffeomorphism of a piece to the glued
manifold, a collar of the seam in the piece.  A form pulled back along this collar is near the
seam pulled back from the seam by `p`.

## Main results

* `QuantisationTheory.BVBFV.pullback_eq_of_eventuallyEq_seam`
-/

open Set Filter Function
open scoped Manifold ContDiff Topology
open Manifold BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n : ℕ} {P Q : PolarisedManifold n} {W : Set P.M}
  {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin n)) S] {p : P.M → S}

/-- Where two maps to the boundary agree, a pull-back by the first is the pull-back by the second,
in two steps. -/
theorem pullback_eq_of_eventuallyEq_seam {f : Q.M → P.M}
    (hf : ContMDiff (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) ∞ f) {κ : S → Q.N}
    (hκ : ContMDiff (𝓡 n) (𝓡 n) ∞ κ) (hWo : IsOpen W)
    (hp : ContMDiffOn (𝓡∂ (n + 1)) (𝓡 n) ∞ p W) {c : Q.M → Q.M} {y : Q.M} (hy : f y ∈ W)
    (hc : c =ᶠ[𝓝 y] Q.incl ∘ κ ∘ p ∘ f) {k : ℕ}
    (η : (x : Q.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin k]→L[ℝ] ℝ) :
    pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) c η y = pullback (𝓡∂ (n + 1)) (𝓡 n) (p ∘ f)
      (pullback (𝓡 n) (𝓡∂ (n + 1)) (Q.incl ∘ κ) η) y := by
  refine Eq.trans ?_ (Manifold.BoundaryKernel.pullback_comp_apply
    ((Q.smooth_incl.comp hκ).mdifferentiableAt (by simp))
    (((hp.contMDiffAt (hWo.mem_nhds hy)).comp y hf.contMDiffAt).mdifferentiableAt (by simp)) η)
  refine ContinuousAlternatingMap.ext fun v => ?_
  rw [pullback_apply, pullback_apply, hc.mfderiv_eq]
  exact congrArg (fun x : Q.M => (show EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin k]→L[ℝ] ℝ from η x)
    fun i => mfderiv (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (Q.incl ∘ κ ∘ p ∘ f) y (v i)) hc.self_of_nhds

end QuantisationTheory.BVBFV
