import Canon.Lemmas.TopologicalTheories.InstantonFloer.GaugeOrthogonal

/-!
# The covariant derivative of a smooth imaginary function

* `FarTopology.InstantonClosed.Casson.isConnection_covDeriv_of_smooth`: the covariant derivative
  of an imaginary function is a form of a connection.
* `FarTopology.InstantonClosed.Casson.starCovCurl_covDeriv_eq_lie`: the covariant curl of an
  infinitesimal gauge transformation is the bracket with the curvature.
-/

noncomputable section

open InstantonFloer.Closed MeasureTheory Metric Set Filter
open scoped Manifold ContDiff Quaternion Topology

namespace FarTopology.InstantonClosed.Casson

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o} {A : Form M}
  {γ : M → ℍ[ℝ]} (hA : IsConnection A) (hγ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ γ)
  (hre : ∀ x, (γ x).re = 0)

include hA hγ hre

/-- The covariant derivative of an imaginary function is a form of a connection. -/
theorem isConnection_covDeriv_of_smooth : IsConnection (covDeriv e A γ) := by
  obtain ⟨g, hgG, hgs, -, hv, -⟩ := exists_gauge_path (e := e) hA hγ hre
  exact hv ▸ isConnection_formVelocity hgs
    (fun s => isConnection_gaugeTransform e (hgG s) hA) 0

/-- **The covariant curl of an infinitesimal gauge transformation** is the bracket with the
curvature. -/
theorem starCovCurl_covDeriv_eq_lie (a : Fin 3) (x : M) :
    starCovCurl e A (covDeriv e A γ) a x = ⁅starCurvature e A a x, γ x⁆ := by
  obtain ⟨g, hgG, hgs, hgA, hv, hg0, hgd⟩ := exists_gauge_path (e := e) hA hγ hre
  have h1 := hasDerivAt_starCurvature (e := e) hgs 0 a x
  simp only [hgA, hv] at h1
  obtain ⟨L, hL⟩ := exists_clm_eq_star
  have hs : HasDerivAt (fun s => star (g s x)) (star (γ x)) 0 := by
    simp only [← hL]
    exact L.hasFDerivAt.comp_hasDerivAt 0 (hgd x)
  have h2 := (hs.mul_const (starCurvature e A a x)).fun_mul (hgd x)
  refine (h1.unique (h2.congr_of_eventuallyEq (.of_forall fun s => ?_))).trans ?_
  · exact starCurvature_gaugeTransform e (hgG s) hA a x
  · simp [congrFun hg0 x, Quaternion.star_eq_neg.2 (hre x), Ring.lie_def]
    abel

end FarTopology.InstantonClosed.Casson

end
