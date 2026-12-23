/-
Geodesics of a Riemannian manifold with the same initial velocity agree.
-/
import Canon.Lemmas.Links3.Riemannian.GeodesicAt

/-!
# Uniqueness of geodesics

* `Published3.Riemannian.IsGeodesicAt.eqOn`: two geodesics of a Hausdorff manifold that have the
  same velocity at one time agree.
* `Published3.Riemannian.IsGeodesicAt.comp_mul`: a geodesic run at another constant speed.
-/

open Bundle Set Filter
open scoped Manifold ContDiff Topology

namespace Published3.Riemannian

open _root_.Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)
open _root_.Riemannian (isMetricOn_chartMetric)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M => TangentSpace 𝓘(ℝ, E) x)}
  {γ γ' : ℝ → M} {t : ℝ}

/-- A geodesic near a time is a geodesic near all times close to it. -/
theorem IsGeodesicAt.eventually (h : IsGeodesicAt g γ t) : ∀ᶠ s in 𝓝 t, IsGeodesicAt g γ s := by
  obtain ⟨e, he, s, hs, hm, h⟩ := h
  filter_upwards [h.isOpen.mem_nhds hs] with r hr using ⟨e, he, s, hr, hm, h⟩

variable [FiniteDimensional ℝ E]

/-- Two geodesics near a time, with the same chart, on an open interval. -/
theorem IsGeodesicAt.exists_ball (h : IsGeodesicAt g γ t) (h' : IsGeodesicAt g γ' t)
    (he : γ t = γ' t) : ∃ ε > 0, MapsTo γ (Metric.ball t ε) (chartAt E (γ t)).source ∧
      MapsTo γ' (Metric.ball t ε) (chartAt E (γ t)).source ∧
      _root_.Riemannian.IsGeodesicOn (chartMetric g.inner (chartAt E (γ t)))
        (chartAt E (γ t)).target (chartAt E (γ t) ∘ γ) (Metric.ball t ε) ∧
      _root_.Riemannian.IsGeodesicOn (chartMetric g.inner (chartAt E (γ t)))
        (chartAt E (γ t)).target (chartAt E (γ t) ∘ γ') (Metric.ball t ε) := by
  have hs := (chartAt E (γ t)).open_source.mem_nhds (mem_chart_source E (γ t))
  have key : ∀ δ : ℝ → M, IsGeodesicAt g δ t → δ t = γ t → ∀ᶠ s in 𝓝 t,
      IsGeodesicAt g δ s ∧ δ s ∈ (chartAt E (γ t)).source := fun δ hδ hδt =>
    hδ.eventually.and (hδ.mdifferentiableAt.continuousAt.preimage_mem_nhds (hδt ▸ hs))
  obtain ⟨ε, hε, hsub⟩ := Metric.eventually_nhds_iff_ball.1 ((key γ h rfl).and (key γ' h' he.symm))
  refine ⟨ε, hε, fun s hs => (hsub s hs).1.2, fun s hs => (hsub s hs).2.2, ?_, ?_⟩
  · exact _root_.Riemannian.IsGeodesicAt.isGeodesicOn_chart Metric.isOpen_ball
      (fun s hs => isGeodesicAt_iff.2 (hsub s hs).1.1) (chart_mem_atlas E (γ t))
      fun s hs => (hsub s hs).1.2
  · exact _root_.Riemannian.IsGeodesicAt.isGeodesicOn_chart Metric.isOpen_ball
      (fun s hs => isGeodesicAt_iff.2 (hsub s hs).2.1) (chart_mem_atlas E (γ t))
      fun s hs => (hsub s hs).2.2

/-- Two geodesics that have the same velocity at a time agree near it. -/
theorem IsGeodesicAt.eventuallyEq (h : IsGeodesicAt g γ t) (h' : IsGeodesicAt g γ' t)
    (he : γ t = γ' t) (hv : (mfderiv 𝓘(ℝ) 𝓘(ℝ, E) γ t (1 : ℝ) : E) =
      mfderiv 𝓘(ℝ) 𝓘(ℝ, E) γ' t (1 : ℝ)) : γ =ᶠ[𝓝 t] γ' := by
  obtain ⟨ε, hε, hm, hm', hJ, hJ'⟩ := h.exists_ball h' he
  have ht := Metric.mem_ball_self (x := t) hε
  have hcongr : ∀ x x' : M, x = x' → ∀ v v' : E, v = v' →
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E (γ t)) x v : E) =
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E (γ t)) x' v' := by
    rintro x _ rfl v _ rfl
    rfl
  have hE := hJ.eqOn_of_eq hJ' (isMetricOn_chartMetric g (chart_mem_atlas E (γ t)))
    (convex_ball t ε).isPreconnected ht (congrArg (chartAt E (γ t)) he) (by
      rw [deriv_chart_comp h.mdifferentiableAt (chart_mem_atlas E (γ t)) (hm ht),
        deriv_chart_comp h'.mdifferentiableAt (chart_mem_atlas E (γ t)) (hm' ht)]
      exact hcongr _ _ he _ _ hv)
  filter_upwards [Metric.ball_mem_nhds t hε] with s hs
  exact (chartAt E (γ t)).injOn (hm hs) (hm' hs) (hE hs)

/-- **Uniqueness of geodesics.** Two geodesics of a Hausdorff manifold over the same interval that
have the same velocity at one time agree. -/
theorem IsGeodesicAt.eqOn [T2Space M] {J : Set ℝ} (hJ : IsPreconnected J)
    (h : ∀ s ∈ J, IsGeodesicAt g γ s) (h' : ∀ s ∈ J, IsGeodesicAt g γ' s) (ht : t ∈ J)
    (he : γ t = γ' t) (hv : (mfderiv 𝓘(ℝ) 𝓘(ℝ, E) γ t (1 : ℝ) : E) =
      mfderiv 𝓘(ℝ) 𝓘(ℝ, E) γ' t (1 : ℝ)) : EqOn γ γ' J := by
  have hsub : J ⊆ {s | γ =ᶠ[𝓝 s] γ'} := by
    refine hJ.subset_of_closure_inter_subset isOpen_setOfPred_eventually_nhds
      ⟨t, ht, (h t ht).eventuallyEq (h' t ht) he hv⟩ ?_
    rintro s ⟨hcl, hs⟩
    have hne : (𝓝[{s | γ =ᶠ[𝓝 s] γ'}] s).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hcl
    have hes : γ s = γ' s := by
      refine tendsto_nhds_unique_of_eventuallyEq
        ((h s hs).mdifferentiableAt.continuousAt.continuousWithinAt (s := {s | γ =ᶠ[𝓝 s] γ'}))
        (h' s hs).mdifferentiableAt.continuousAt.continuousWithinAt ?_
      filter_upwards [self_mem_nhdsWithin] with r hr using Filter.EventuallyEq.eq_of_nhds hr
    obtain ⟨ε, hε, hm, hm', hB, hB'⟩ := (h s hs).exists_ball (h' s hs) hes
    obtain ⟨r, hr, hrB⟩ := Metric.mem_closure_iff.1 hcl ε hε
    have hrB' : r ∈ Metric.ball s ε := by rwa [Metric.mem_ball, dist_comm]
    have hE := hB.eqOn_of_eq hB' (isMetricOn_chartMetric g (chart_mem_atlas E (γ s)))
      (convex_ball s ε).isPreconnected hrB' (congrArg (chartAt E (γ s)) hr.eq_of_nhds)
      (hr.fun_comp (chartAt E (γ s))).deriv_eq
    change γ =ᶠ[𝓝 s] γ'
    filter_upwards [Metric.ball_mem_nhds s hε] with u hu
    exact (chartAt E (γ s)).injOn (hm hu) (hm' hu) (hE hu)
  exact fun s hs => (hsub hs).eq_of_nhds

/-- A geodesic run at another constant speed is a geodesic. -/
theorem IsGeodesicAt.comp_mul {a : ℝ} (h : IsGeodesicAt g γ (a * t)) :
    IsGeodesicAt g (fun s => γ (a * s)) t := by
  obtain ⟨e, he, s, hs, hm, h⟩ := h
  have h' := ((isGeodesicOn_iff.2 ⟨fun r hr => e.map_source (hm hr), h⟩).comp_mul a).1
  exact ⟨e, he, _, hs, fun r hr => hm hr, (isGeodesicOn_iff.1 h').2⟩

omit [IsManifold 𝓘(ℝ, E) ∞ M] [FiniteDimensional ℝ E] in
/-- The velocity of a curve run at another constant speed. -/
theorem mfderiv_comp_mul {a : ℝ} (h : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ, E) γ (a * t)) :
    (mfderiv 𝓘(ℝ) 𝓘(ℝ, E) (fun s => γ (a * s)) t (1 : ℝ) : E) =
      a • (mfderiv 𝓘(ℝ) 𝓘(ℝ, E) γ (a * t) (1 : ℝ) : E) := by
  have h1 : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ) (fun s : ℝ => a * s) t (a • ContinuousLinearMap.id ℝ ℝ) :=
    ((hasFDerivAt_id t).const_mul a).hasMFDerivAt
  have h2 := (h.hasMFDerivAt.comp t h1).mfderiv
  refine (congrArg (fun L : ℝ →L[ℝ] E => L 1) h2).trans ?_
  exact (map_smul (mfderiv 𝓘(ℝ) 𝓘(ℝ, E) γ (a * t) : ℝ →L[ℝ] E) a 1)

end Published3.Riemannian
