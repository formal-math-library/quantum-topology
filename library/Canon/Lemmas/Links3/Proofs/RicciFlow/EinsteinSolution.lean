import Canon.Lemmas.Riemannian.ConstantCurvatureRicci
import Canon.Published3.RicciFlow.EinsteinSolution

/-!
# The Ricci flow of a metric of constant curvature

The homothetic family of the proofs is the official Einstein solution for the constant
`(n - 1) κ`, which belongs to a metric of constant curvature `κ`.

## Main results

* `Published3.Links.homotheticFlow_eq_einsteinSolution`
-/

open Bundle
open scoped Manifold ContDiff

namespace Published3.Links

/-- **Metrics of constant curvature.** The homothetic family of a metric on an `n`-manifold with the
curvature `κ` is the Einstein solution; the constant of this Einstein metric is `(n - 1) κ`. -/
theorem homotheticFlow_eq_einsteinSolution {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    {g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M => TangentSpace (𝓡 n) x)} {κ : ℝ}
    (hg : _root_.Riemannian.HasConstantCurvature g κ) :
    _root_.Riemannian.homotheticFlow g κ =
      RicciFlow.einsteinSolution g fun _ => hg.ricciTensor_eq _ :=
  funext fun t => congrArg (_root_.Riemannian.scaleMetric g) (by ring)

end Published3.Links
