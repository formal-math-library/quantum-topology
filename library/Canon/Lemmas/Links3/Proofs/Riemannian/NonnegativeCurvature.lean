import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.Basic
import Canon.Published3.Riemannian.SectionalCurvatureIn

/-!
# Non-negative sectional curvature

The theory of the `κ`-solutions has its own condition that all sectional curvatures of a metric
are non-negative.  It is the official bound for the sectional curvatures, on the whole manifold,
by the half-line `[0, ∞)`.

## Main result

* `Published3.Links.NonnegativeCurvature.hasNonnegSectionalCurvature_iff`
-/

open scoped Manifold ContDiff

namespace Published3.Links.NonnegativeCurvature

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]

/-- The sectional curvatures are non-negative in the sense of the `κ`-solutions exactly when the
official sectional curvatures lie in `[0, ∞)` at every point of the manifold. -/
theorem hasNonnegSectionalCurvature_iff (g : Bundle.ContMDiffRiemannianMetric (𝓡 n) ∞
    (EuclideanSpace ℝ (Fin n)) (fun x : M => TangentSpace (𝓡 n) x)) :
    _root_.Riemannian.KappaSolutions.HasNonnegSectionalCurvature g ↔
      Riemannian.SectionalCurvatureIn g Set.univ (Set.Ici 0) :=
  ⟨fun h x _ u v huv => h x u v huv, fun h x u v huv => h x (Set.mem_univ x) u v huv⟩

end Published3.Links.NonnegativeCurvature
