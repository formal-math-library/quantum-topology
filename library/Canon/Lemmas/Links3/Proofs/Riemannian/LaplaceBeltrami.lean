import Canon.Lemmas.Links3.Proofs.Riemannian.Coordinates
import Canon.Lemmas.Riemannian.Global.Defs
import Canon.Published3.Riemannian.LaplaceBeltrami

/-!
# The Laplacian of a function on a Riemannian manifold

## Main results

* `Published3.Links.LaplaceBeltrami.lap_eq`: the Laplacian of the proofs is the official
  Laplace–Beltrami operator on functions of class `C²`.
-/

open scoped Manifold ContDiff
open Bundle Riemannian

namespace Published3.Links.LaplaceBeltrami

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]
  (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x))

/-- **Laplacian.** On a function of class `C²` at the point the two Laplacians are equal. -/
theorem lap_eq {f : M → ℝ} {x : M} (hf : ContMDiffAt (𝓡 n) 𝓘(ℝ, ℝ) 2 f x) :
    Global.lap g f x = Published3.Riemannian.laplaceBeltrami g f x := by
  have h : ContDiffAt ℝ 2 (f ∘ (chartAt (EuclideanSpace ℝ (Fin n)) x).symm) (Global.chartPt x) := by
    simpa [contDiffWithinAt_univ, chartAt_self_eq, Function.comp_def, Global.chartPt] using
      (contMDiffAt_iff.1 hf).2
  exact Coordinates.lap_eq _ ((h.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp))

end Published3.Links.LaplaceBeltrami
