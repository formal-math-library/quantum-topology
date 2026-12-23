/-
The geodesics on a manifold of the proofs are the published ones.
-/
import Canon.Lemmas.Links3.Riemannian.Geodesic
import Canon.Lemmas.Riemannian.Geodesic.Segment
import Canon.Published3.Riemannian.GeodesicAt

/-!
# Geodesics on a manifold

* `Published3.Riemannian.isGeodesicAt_iff`: `Riemannian.IsGeodesicAt` and
  `Published3.Riemannian.IsGeodesicAt` say the same.
* `Published3.Riemannian.isUnitGeodesicAt_iff`: so do `Riemannian.IsUnitGeodesicAt` and
  `Published3.Riemannian.IsUnitSpeedGeodesicAt`.
* `Published3.Riemannian.IsGeodesicAt.mdifferentiableAt`: geodesics are differentiable.
-/

open Bundle Set Filter
open scoped Manifold ContDiff Topology

namespace Published3.Riemannian

open _root_.Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M => TangentSpace 𝓘(ℝ, E) x)}
  {γ : ℝ → M} {t : ℝ}

/-- The geodesics of the proofs are the published ones. -/
theorem isGeodesicAt_iff : _root_.Riemannian.IsGeodesicAt g γ t ↔ IsGeodesicAt g γ t := by
  constructor
  · rintro ⟨e, he, s, ht, hm, h⟩
    exact ⟨e, he, s, ht, hm, (isGeodesicOn_iff.1 h).2⟩
  · rintro ⟨e, he, s, ht, hm, h⟩
    exact ⟨e, he, s, ht, hm, isGeodesicOn_iff.2 ⟨fun r hr => e.map_source (hm hr), h⟩⟩

/-- Geodesics are differentiable. -/
theorem IsGeodesicAt.mdifferentiableAt (h : IsGeodesicAt g γ t) :
    MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ, E) γ t := by
  obtain ⟨e, he, s, ht, hm, h⟩ := h
  have h1 : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ, E) (e.symm ∘ (e ∘ γ)) t :=
    (mdifferentiableAt_atlas_symm he (e.map_source (hm ht))).comp t
      (h.isParallelAlong_deriv t ht).1.mdifferentiableAt
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [h.isOpen.mem_nhds ht] with r hr using (e.left_inv (hm hr)).symm

/-- The velocity of a curve read in a chart. -/
theorem deriv_chart_comp (hγ : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ, E) γ t)
    {e : OpenPartialHomeomorph M E} (he : e ∈ atlas E M) (ht : γ t ∈ e.source) :
    deriv (e ∘ γ) t =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e (γ t) (mfderiv 𝓘(ℝ) 𝓘(ℝ, E) γ t (1 : ℝ)) := by
  have h := mfderiv_comp t (mdifferentiableAt_atlas (I := 𝓘(ℝ, E)) he ht) hγ
  rw [mfderiv_eq_fderiv] at h
  exact congrArg (fun L : ℝ →L[ℝ] E => L 1) h

/-- The square of the speed of a geodesic, read in a chart. -/
theorem IsGeodesicAt.chartMetric_deriv (h : IsGeodesicAt g γ t) {e : OpenPartialHomeomorph M E}
    (he : e ∈ atlas E M) (ht : γ t ∈ e.source) :
    chartMetric g.inner e (e (γ t)) (deriv (e ∘ γ) t) (deriv (e ∘ γ) t) =
      g.inner (γ t) (mfderiv 𝓘(ℝ) 𝓘(ℝ, E) γ t (1 : ℝ)) (mfderiv 𝓘(ℝ) 𝓘(ℝ, E) γ t (1 : ℝ)) := by
  rw [deriv_chart_comp h.mdifferentiableAt he ht]
  exact _root_.Riemannian.chartMetric_apply_mfderiv g he ht _ _

/-- The unit geodesics of the proofs are the geodesics of unit speed. -/
theorem isUnitGeodesicAt_iff :
    _root_.Riemannian.IsUnitGeodesicAt g γ t ↔ IsUnitSpeedGeodesicAt g γ t := by
  constructor
  · rintro ⟨h, h1⟩
    have h' := isGeodesicAt_iff.1 h
    refine ⟨h', ?_⟩
    rw [← h'.chartMetric_deriv (chart_mem_atlas E (γ t)) (mem_chart_source E (γ t))]
    exact h1 _ (chart_mem_atlas E (γ t)) (mem_chart_source E (γ t))
  · rintro ⟨h, h1⟩
    exact ⟨isGeodesicAt_iff.2 h, fun e he ht => (h.chartMetric_deriv he ht).trans h1⟩

end Published3.Riemannian
