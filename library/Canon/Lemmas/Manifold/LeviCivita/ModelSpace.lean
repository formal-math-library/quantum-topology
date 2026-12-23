/-
The Levi-Civita derivative of a metric on Euclidean space, read in the identity chart.
-/
import Canon.Lemmas.Manifold.CoordinateMetric
import Canon.Manifold.LeviCivita

/-!
# The Levi-Civita derivative on Euclidean space

* `Manifold.leviCivita_coordinateMetric`: for the metric of a family `G` of forms on `ℝⁿ` the
  derivative is `D_v Y + Γ_G(v, Y)`.
-/

open Bundle Module Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold

variable {n : ℕ}

/-- On Euclidean space a vector field read in the chart at a point is the field. -/
theorem leviCivita.chartField_modelSpace (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : chartField f x = f := by
  funext z
  have h : (extChartAt (𝓡 n) x).symm z = z := by simp [chartAt_self_eq]
  simp only [chartField, h]
  exact Manifold.tangentCoordChange_euclidean z x z (f z)

/-- On Euclidean space a metric read in the chart at a point is the metric. -/
theorem leviCivita.chartMetric_modelSpace
    (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : EuclideanSpace ℝ (Fin n) => TangentSpace (𝓡 n) x))
    (x : EuclideanSpace ℝ (Fin n)) : chartMetric g x = g.inner := by
  funext z
  have h : (extChartAt (𝓡 n) x).symm z = z := by simp [chartAt_self_eq]
  ext a b
  show g.inner ((extChartAt (𝓡 n) x).symm z)
      (tangentCoordChange (𝓡 n) x ((extChartAt (𝓡 n) x).symm z) ((extChartAt (𝓡 n) x).symm z) a)
      (tangentCoordChange (𝓡 n) x ((extChartAt (𝓡 n) x).symm z) ((extChartAt (𝓡 n) x).symm z) b) =
    g.inner z a b
  rw [h]
  exact congrArg₂ (fun u w => g.inner z u w) (tangentCoordChange_euclidean x z z a)
    (tangentCoordChange_euclidean x z z b)

/-- On Euclidean space the Levi-Civita derivative of a field is the directional derivative plus
the Christoffel symbol of the family of forms. -/
theorem leviCivita_coordinateMetric
    {G : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    (hc : ContDiff ℝ ∞ G) (hs : ∀ z u v, G z u v = G z v u) (hp : ∀ z u, u ≠ 0 → 0 < G z u u)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x v : EuclideanSpace ℝ (Fin n)) :
    leviCivita (coordinateMetric hc hs hp) f x v =
      fderiv ℝ f x v + Riemannian.christoffel G x v (f x) := by
  have hx : extChartAt (𝓡 n) x x = x := by simp [chartAt_self_eq]
  show fderiv ℝ (leviCivita.chartField f x) (extChartAt (𝓡 n) x x) v +
    Riemannian.christoffel (leviCivita.chartMetric (coordinateMetric hc hs hp) x)
      (extChartAt (𝓡 n) x x) v (f x) = _
  rw [leviCivita.chartField_modelSpace, leviCivita.chartMetric_modelSpace, hx,
    show (coordinateMetric hc hs hp).inner = G from funext (coordinateMetric_inner hc hs hp)]

end Manifold
