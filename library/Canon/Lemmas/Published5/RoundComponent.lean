/-
Metrics of constant positive curvature are round.
-/
import Canon.Lemmas.Published5.CloseMetrics
import Canon.Lemmas.Riemannian.ConstantCurvatureTensors
import Canon.Published5.RicciSurgery.SectionalCurvatures

/-!
# Metrics of constant positive curvature are round

* `Published5.exists_isCloseOn_of_hasConstantCurvature`: a metric of constant positive curvature is,
  after scaling, within every `ε` of a metric of constant curvature one, namely equal to it.
-/

open scoped Manifold ContDiff
open Riemannian Riemannian.AdmitsCompleteMetricWithCurvatureIn

namespace Published5

/-- A metric of constant positive curvature is, after scaling, within every `ε` of a metric of
constant curvature one. -/
theorem exists_isCloseOn_of_hasConstantCurvature {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {g : RicciSurgery.RiemannianMetric 3 M} {κ ε : ℝ} (hg : HasConstantCurvature g κ) (hκ : 0 < κ)
    (hε : 0 < ε) (U : Set M) : ∃ k : RicciSurgery.RiemannianMetric 3 M,
      (∀ y ∈ U, RicciSurgery.sectionalCurvatures k y ⊆ {1}) ∧
        ∃ c ∈ Set.Ioi (0 : ℝ), ∀ e ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M, e.source ⊆ U →
          RicciSurgery.IsCloseOn ε (chartMetric k.inner e) (fun y => c • chartMetric g.inner e y)
            e.target := by
  refine ⟨scaleMetric g κ, fun y _ => ?_, κ, hκ, fun e _ _ => isCloseOn_of_eqOn hε e.open_target
    fun y _ => chartMetric_scaleMetric hκ e y⟩
  rintro _ ⟨v, w, hvw, rfl⟩
  exact ((hg.scaleMetric hκ).at_chartAt y v w hvw).trans (div_self hκ.ne')

end Published5
