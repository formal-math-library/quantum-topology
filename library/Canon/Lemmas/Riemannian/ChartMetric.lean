/-
The coordinate expressions of a Riemannian metric in the charts of an atlas.
-/
import Canon.Lemmas.Riemannian.CurvatureTensor
import Canon.Lemmas.Riemannian.LocalModels

/-!
# The coordinate expressions of a Riemannian metric

* `Riemannian.isMetricOn_chartMetric`: in a chart of the atlas a smooth Riemannian metric is a
  metric in coordinates.
* `Riemannian.chartMetric_apply_mfderiv`: the metric at a point of a chart, read in the chart.
-/

open Bundle
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

namespace Riemannian

open AdmitsCompleteMetricWithCurvatureIn (chartMetric)

/-- A family of continuous linear maps out of a finite-dimensional space is smooth at a point if
all its applications are. -/
theorem contDiffAt_clm_apply {D V F : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : D → V →L[ℝ] F} {x : D}
    (h : ∀ v, ContDiffAt ℝ ∞ (fun y => f y v) x) : ContDiffAt ℝ ∞ f x := by
  let e₁ := ContinuousLinearEquiv.ofFinrankEq
    (Module.finrank_fin_fun ℝ (n := Module.finrank ℝ V)).symm
  let e₂ := (e₁.arrowCongr (1 : F ≃L[ℝ] F)).trans (ContinuousLinearEquiv.piRing _)
  rw [← Function.id_comp f, ← e₂.symm_comp_self]
  exact e₂.symm.contDiff.contDiffAt.comp x (contDiffAt_pi.2 fun i => h _)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {e : OpenPartialHomeomorph M E}

/-- A transition map between a chart of the atlas and a preferred chart is smooth. -/
theorem contDiffAt_chartAt_comp_symm (he : e ∈ atlas E M) (x₀ : M) {y : E} (hy : y ∈ e.target)
    (hx : e.symm y ∈ (chartAt E x₀).source) :
    ContDiffAt ℝ ∞ (chartAt E x₀ ∘ e.symm) y :=
  contMDiffAt_iff_contDiffAt.1 <|
    (contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas x₀) hx).comp y <|
      (contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas he)).contMDiffAt
        (e.open_target.mem_nhds hy)

variable (g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M => TangentSpace 𝓘(ℝ, E) x))

/-- The coordinate expression of a metric in a chart of the atlas, pulled back to the point. -/
theorem chartMetric_apply_mfderiv (he : e ∈ atlas E M) {x : M} (hx : x ∈ e.source)
    (v w : TangentSpace 𝓘(ℝ, E) x) :
    chartMetric g.inner e (e x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e x v)
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e x w) = g.inner x v w := by
  have hG : ∀ x' : M, x' = x → ∀ a b : E, g.inner x' a b = g.inner x a b := by
    rintro _ rfl a b
    rfl
  have h := (mdifferentiable_of_mem_atlas (I := 𝓘(ℝ, E)) he).symm_comp_deriv hx
  let A : E →L[ℝ] E := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm (e x)
  let B : E →L[ℝ] E := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e x
  have hAB : A.comp B = ContinuousLinearMap.id ℝ E := h
  have key : ∀ a : E, A (B a) = a := fun a => congrArg (fun L : E →L[ℝ] E => L a) hAB
  calc chartMetric g.inner e (e x) (B v) (B w)
      = g.inner (e.symm (e x)) (A (B v)) (A (B w)) := rfl
    _ = g.inner x (A (B v)) (A (B w)) := hG _ (e.left_inv hx) _ _
    _ = g.inner x v w := by rw [key v, key w]

/-- The coordinate expression of a smooth metric in a chart of the atlas is smooth. -/
theorem contDiffOn_chartMetric [FiniteDimensional ℝ E] (he : e ∈ atlas E M) :
    ContDiffOn ℝ ∞ (chartMetric g.inner e) e.target := by
  intro y₀ hy₀
  refine ContDiffAt.contDiffWithinAt ?_
  set x₀ := e.symm y₀ with hx₀
  set h : M → E →L[ℝ] E →L[ℝ] ℝ := fun p =>
    (trivializationAt (E →L[ℝ] E →L[ℝ] ℝ)
      (fun x : M => TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ) x₀
        ⟨p, g.inner p⟩).2 with hh
  have hhs : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ) ∞ h x₀ :=
    (Bundle.contMDiffAt_section x₀).1 (g.contMDiff x₀)
  have hhe : ContDiffAt ℝ ∞ (fun y => h (e.symm y)) y₀ :=
    contMDiffAt_iff_contDiffAt.1 <| hhs.comp y₀ <|
      (contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas he)).contMDiffAt
        (e.open_target.mem_nhds hy₀)
  have hτ := contDiffAt_chartAt_comp_symm he x₀ hy₀ (mem_chart_source E x₀)
  have hτ' : ContDiffAt ℝ ∞ (fderiv ℝ (chartAt E x₀ ∘ e.symm)) y₀ :=
    hτ.fderiv_right (m := ∞) (by simp)
  refine (contDiffAt_clm_apply fun u => contDiffAt_clm_apply fun v =>
    (hhe.clm_apply (hτ'.clm_apply contDiffAt_const)).clm_apply
      (hτ'.clm_apply contDiffAt_const) : ContDiffAt ℝ ∞ (fun y => (h (e.symm y)).bilinearComp
        (fderiv ℝ (chartAt E x₀ ∘ e.symm) y) (fderiv ℝ (chartAt E x₀ ∘ e.symm) y)) y₀)
    |>.congr_of_eventuallyEq ?_
  filter_upwards [e.open_target.mem_nhds hy₀, (e.symm.continuousAt (by simpa using hy₀))
    ((chartAt E x₀).open_source.mem_nhds (mem_chart_source E x₀))] with y hy hyx
  ext u v
  set p := e.symm y with hp
  have hA : fderiv ℝ (chartAt E p ∘ e.symm) y =
      ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).symmL ℝ p).comp
        (fderiv ℝ (chartAt E x₀ ∘ e.symm) y) := by
    have hS : (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).symmL ℝ p =
        fderiv ℝ (chartAt E p ∘ (chartAt E x₀).symm) (chartAt E x₀ p) := by
      rw [TangentBundle.symmL_trivializationAt_eq_core hyx, tangentBundleCore_coordChange_achart]
      simp only [modelWithCornersSelf_coe, Set.range_id, fderivWithin_univ]
      rfl
    rw [hS]
    have h1 : DifferentiableAt ℝ (chartAt E p ∘ (chartAt E x₀).symm) (chartAt E x₀ p) :=
      (contDiffAt_chartAt_comp_symm (chart_mem_atlas E x₀) p ((chartAt E x₀).map_source hyx)
        (by rw [(chartAt E x₀).left_inv hyx]; exact mem_chart_source E p)).differentiableAt
        (by simp)
    have h2 : DifferentiableAt ℝ (chartAt E x₀ ∘ e.symm) y :=
      (contDiffAt_chartAt_comp_symm he x₀ hy hyx).differentiableAt (by simp)
    refine Eq.trans (Filter.EventuallyEq.fderiv_eq ?_) (fderiv_comp y (g := chartAt E p ∘
      (chartAt E x₀).symm) (f := chartAt E x₀ ∘ e.symm) h1 h2)
    filter_upwards [(e.symm.continuousAt (by simpa using hy))
      ((chartAt E x₀).open_source.mem_nhds hyx)] with z hz
    exact congrArg (chartAt E p) ((chartAt E x₀).left_inv hz).symm
  refine Eq.trans ?_ (LocalModels.trivializationAt_bilin_apply hyx (g.inner p) _ _).symm
  let D : E →L[ℝ] E := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm y
  let S : E →L[ℝ] E := (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).symmL ℝ p
  let τ : E →L[ℝ] E := fderiv ℝ (chartAt E x₀ ∘ e.symm) y
  have hm : D = S.comp τ := (LocalModels.mfderiv_symm_eq_fderiv he hy).trans hA
  have key : ∀ a : E, D a = S (τ a) := fun a => congrArg (fun L : E →L[ℝ] E => L a) hm
  calc chartMetric g.inner e y u v = g.inner p (D u) (D v) := rfl
    _ = g.inner p (S (τ u)) (S (τ v)) := by rw [key u, key v]

/-- **In a chart of the atlas a Riemannian metric is a metric in coordinates.** -/
theorem isMetricOn_chartMetric [FiniteDimensional ℝ E] (he : e ∈ atlas E M) :
    IsMetricOn (chartMetric g.inner e) e.target where
  isOpen := e.open_target
  contDiffOn := contDiffOn_chartMetric g he
  symm y u v := g.symm (e.symm y) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm y u)
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm y v)
  pos y hy u hu := by
    let A : E →L[ℝ] E := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm y
    let B : E →L[ℝ] E := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e (e.symm y)
    have hBA : B.comp A = ContinuousLinearMap.id ℝ E :=
      (mdifferentiable_of_mem_atlas (I := 𝓘(ℝ, E)) he).comp_symm_deriv hy
    have h1 : B (A u) = u := congrArg (fun L : E →L[ℝ] E => L u) hBA
    have h2 : A u ≠ 0 := fun h0 => hu (h1.symm.trans ((congrArg B h0).trans (map_zero B)))
    show 0 < g.inner (e.symm y) (A u) (A u)
    exact g.pos (e.symm y) (A u) h2

end Riemannian
