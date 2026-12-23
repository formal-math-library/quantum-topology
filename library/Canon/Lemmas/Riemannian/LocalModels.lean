/-
A Riemannian manifold from local models: charts with smooth transition maps and compatible metrics
in coordinates.
-/
import Canon.Riemannian.Complete
import Canon.Riemannian.Curvature
import Canon.Riemannian.Pinched
import Mathlib.Geometry.Manifold.Riemannian.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Tactic

/-!
# A Riemannian manifold from local models

A smooth manifold with a Riemannian metric is often given by local models: charts of a space `X`
with values in a normed space `E`, whose transition maps are smooth, and on the target of each
chart a metric in coordinates, such that the transition maps are isometries between these
metrics. This file turns such data into the objects of Mathlib: a `ChartedSpace`, the smooth
structure, and a smooth Riemannian metric on the tangent bundle whose coordinate expression
(`Riemannian.AdmitsCompleteMetricWithCurvatureIn.chartMetric`) in each of the given charts is
the given metric in coordinates.

## Main definitions

* `Riemannian.LocalModels.IsLocalMetric g`: `g` assigns to every chart of the atlas of a manifold
  a metric in coordinates on its target, compatibly with the transition maps.
* `Riemannian.LocalModels.metric hg`: the smooth Riemannian metric of the manifold whose
  expression in each chart of the atlas is the one given by `g`.
* `Riemannian.LocalModels.chartedSpace φ hφ`: the atlas made of a family `φ` of charts that
  cover the space.

## Main results

* `Riemannian.LocalModels.exists_pos_mul_sq_le`,
  `Riemannian.LocalModels.isVonNBounded_setOf_lt_one`:
  a positive definite form on a finite-dimensional space dominates a multiple of the square of
  the norm, so its unit ball is bounded.
* `Riemannian.LocalModels.sectionalCurvature_congr`: the sectional curvature of a metric in
  coordinates at a point depends only on the germ of the metric at the point.
* `Riemannian.LocalModels.IsLocalMetric.chartMetric_metric`: in a chart of the atlas the
  coordinate expression of the metric is the given one.
* `Riemannian.LocalModels.IsLocalMetric.sectionalCurvature_chartMetric`: so are its sectional
  curvatures.
* `Riemannian.LocalModels.chartMetric_chartAt`,
  `Riemannian.LocalModels.mfderiv_eq_fderiv_comp_symm`:
  a metric and the derivative of a function at a point, read in the preferred chart at the point.
* `Riemannian.LocalModels.isManifold_chartedSpace`: a family of charts with smooth transition maps
  makes the space a smooth manifold.
* `Riemannian.LocalModels.exists_metric`: a family of charts with smooth transition maps and
  compatible metrics in coordinates comes from an atlas, a smooth structure and a smooth
  Riemannian metric.
* `Riemannian.LocalModels.admits`: such a family on a Hausdorff second countable space is a
  witness of `Riemannian.AdmitsCompleteMetricWithCurvatureIn` as soon as the local metrics have
  their sectional curvatures in the given set and the metric that they define is complete.
-/

open scoped Manifold ContDiff Topology
open Bundle
open Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)

namespace Riemannian

namespace LocalModels

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ### Positive definite forms in finite dimension -/

/-- A positive definite continuous bilinear form on a finite-dimensional space is bounded below
by a positive multiple of the square of the norm. -/
theorem exists_pos_mul_sq_le [FiniteDimensional ℝ E] (B : E →L[ℝ] E →L[ℝ] ℝ)
    (hB : ∀ u, u ≠ 0 → 0 < B u u) : ∃ c > 0, ∀ u, c * ‖u‖ ^ 2 ≤ B u u := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · exact ⟨1, one_pos, fun u => by simp [Subsingleton.elim u 0]⟩
  have hcomp : IsCompact (Metric.sphere (0 : E) 1) := isCompact_sphere 0 1
  have hne : (Metric.sphere (0 : E) 1).Nonempty := NormedSpace.sphere_nonempty.2 zero_le_one
  have hcont : ContinuousOn (fun u : E => B u u) (Metric.sphere (0 : E) 1) :=
    (B.continuous₂.comp (continuous_id.prodMk continuous_id)).continuousOn
  obtain ⟨u₀, hu₀, hmin⟩ := hcomp.exists_isMinOn hne hcont
  have hu₀0 : u₀ ≠ 0 := by
    intro h
    rw [h] at hu₀
    simp at hu₀
  refine ⟨B u₀ u₀, hB u₀ hu₀0, fun u => ?_⟩
  rcases eq_or_ne u 0 with rfl | hu
  · simp
  have hn : 0 < ‖u‖ := norm_pos_iff.2 hu
  have hmem : ‖u‖⁻¹ • u ∈ Metric.sphere (0 : E) 1 := by
    simp [norm_smul, hn.ne']
  have h1 : B u₀ u₀ ≤ B (‖u‖⁻¹ • u) (‖u‖⁻¹ • u) := isMinOn_iff.1 hmin _ hmem
  have h3 : B (‖u‖⁻¹ • u) (‖u‖⁻¹ • u) = ‖u‖⁻¹ * (‖u‖⁻¹ * B u u) := by
    simp [map_smul, smul_eq_mul]
  rw [h3] at h1
  have h2 : B u u = ‖u‖ ^ 2 * (‖u‖⁻¹ * (‖u‖⁻¹ * B u u)) := by
    field_simp
  rw [h2, mul_comm]
  exact mul_le_mul_of_nonneg_left h1 (sq_nonneg _)

/-- The unit ball of a positive definite continuous bilinear form on a finite-dimensional space
is bounded. -/
theorem isVonNBounded_setOf_lt_one [FiniteDimensional ℝ E] (B : E →L[ℝ] E →L[ℝ] ℝ)
    (hB : ∀ u, u ≠ 0 → 0 < B u u) : Bornology.IsVonNBounded ℝ {u : E | B u u < 1} := by
  obtain ⟨c, hc, h⟩ := exists_pos_mul_sq_le B hB
  refine (NormedSpace.isVonNBounded_ball ℝ E (c⁻¹ + 1)).subset fun u hu => ?_
  rw [Set.mem_ofPred_eq] at hu
  rw [Metric.mem_ball, dist_zero_right]
  have h1 : c * ‖u‖ ^ 2 < 1 := (h u).trans_lt hu
  have h2 : ‖u‖ ^ 2 < c⁻¹ := by
    rw [← one_div, lt_div_iff₀ hc]
    linarith
  nlinarith [norm_nonneg u, inv_pos.2 hc]

/-! ### The curvature depends on the germ of the metric -/

/-- The Christoffel symbols at a point depend only on the germ of the metric at the point. -/
theorem christoffel_congr {g g' : E → E →L[ℝ] E →L[ℝ] ℝ} {y : E} (h : g =ᶠ[𝓝 y] g') (u v : E) :
    christoffel g y u v = christoffel g' y u v := by
  unfold christoffel christoffelLower
  rw [h.fderiv_eq, h.eq_of_nhds]

/-- The curvature tensor at a point depends only on the germ of the metric at the point. -/
theorem curvature_congr {g g' : E → E →L[ℝ] E →L[ℝ] ℝ} {y : E} (h : g =ᶠ[𝓝 y] g')
    (u v w : E) : curvature g y u v w = curvature g' y u v w := by
  have hΓ : ∀ v w, (fun z => christoffel g z v w) =ᶠ[𝓝 y] fun z => christoffel g' z v w :=
    fun v w => (eventually_eventually_nhds.2 h).mono fun z hz => christoffel_congr hz v w
  unfold curvature
  rw [(hΓ v w).fderiv_eq, (hΓ u w).fderiv_eq]
  simp only [christoffel_congr h]

/-- The sectional curvature at a point depends only on the germ of the metric at the point. -/
theorem sectionalCurvature_congr {g g' : E → E →L[ℝ] E →L[ℝ] ℝ} {y : E} (h : g =ᶠ[𝓝 y] g')
    (u v : E) : sectionalCurvature g y u v = sectionalCurvature g' y u v := by
  unfold sectionalCurvature
  rw [curvature_congr h, h.eq_of_nhds]

/-! ### Metrics given in the charts of an atlas -/

section Metric

variable {X : Type*} [TopologicalSpace X] [ChartedSpace E X]

/-- In the trivialization at `x₀` of the bundle of bilinear forms on the tangent spaces, a form
`B` at a point `x` of the chart at `x₀` reads `(u, v) ↦ B (A u, A v)`, with `A` the inverse of the
trivialization of the tangent bundle. -/
theorem trivializationAt_bilin_apply [IsManifold 𝓘(ℝ, E) ∞ X] {x₀ x : X}
    (hx : x ∈ (chartAt E x₀).source)
    (B : TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ) (u v : E) :
    (trivializationAt (E →L[ℝ] E →L[ℝ] ℝ)
      (fun x : X => TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ) x₀
        ⟨x, B⟩).2 u v =
      B ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).symmL ℝ x u)
        ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).symmL ℝ x v) := by
  have hb : x ∈ (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).baseSet := by
    simpa using hx
  simp only [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates,
    ContinuousLinearMap.comp_apply]
  have hb' : x ∈ (trivializationAt (E →L[ℝ] ℝ)
      (fun x : X => TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ) x₀).baseSet := by
    rw [hom_trivializationAt_baseSet]
    exact ⟨hb, Set.mem_univ _⟩
  rw [Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) _ hb']
  simp only [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates,
    ContinuousLinearMap.comp_apply]
  exact congrArg (fun L : ℝ →L[ℝ] ℝ => L _)
    (Bundle.Trivial.continuousLinearMapAt_trivialization ℝ X ℝ x)

/-- The function `g` assigns to every chart `e` of the atlas of `X` a metric in coordinates on
the target of `e`: a smooth family `g e` of symmetric positive definite bilinear forms, such that
every transition map between two charts of the atlas is an isometry between the two metrics. -/
structure IsLocalMetric (g : OpenPartialHomeomorph X E → E → E →L[ℝ] E →L[ℝ] ℝ) : Prop where
  contDiffOn : ∀ e ∈ atlas E X, ContDiffOn ℝ ∞ (g e) e.target
  symm : ∀ e ∈ atlas E X, ∀ y ∈ e.target, ∀ u v, g e y u v = g e y v u
  pos : ∀ e ∈ atlas E X, ∀ y ∈ e.target, ∀ u, u ≠ 0 → 0 < g e y u u
  compat : ∀ e ∈ atlas E X, ∀ e' ∈ atlas E X, ∀ x ∈ e.source, x ∈ e'.source → ∀ u v,
    g e (e x) u v =
      g e' (e' x) (fderiv ℝ (e' ∘ e.symm) (e x) u) (fderiv ℝ (e' ∘ e.symm) (e x) v)

variable {g : OpenPartialHomeomorph X E → E → E →L[ℝ] E →L[ℝ] ℝ}

/-- The derivative of the inverse of a chart of the atlas, read in the preferred chart at the
image point, is the derivative of the transition map. -/
theorem mfderiv_symm_eq_fderiv [IsManifold 𝓘(ℝ, E) ∞ X] {e : OpenPartialHomeomorph X E}
    (he : e ∈ atlas E X) {y : E} (hy : y ∈ e.target) :
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm y : E →L[ℝ] E) =
      fderiv ℝ (chartAt E (e.symm y) ∘ e.symm) y := by
  have hc : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ e.symm y :=
    (contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas he)).contMDiffAt
      (e.open_target.mem_nhds hy)
  have hd : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm y :=
    hc.mdifferentiableAt (by simp)
  rw [hd.mfderiv]
  simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_symm,
    PartialEquiv.refl_coe, Function.comp_id, modelWithCornersSelf_coe, Set.range_id,
    fderivWithin_univ, id_eq]
  rfl

/-- In the preferred chart at a point, the coordinate expression of a field of bilinear forms on
the tangent spaces is, at the image of the point, the form at the point. -/
theorem chartMetric_chartAt [IsManifold 𝓘(ℝ, E) ∞ X]
    (G : (x : X) → TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ) (x : X) :
    chartMetric G (chartAt E x) (chartAt E x x) = G x := by
  have hy : chartAt E x x ∈ (chartAt E x).target :=
    (chartAt E x).map_source (mem_chart_source E x)
  have hx : (chartAt E x).symm (chartAt E x x) = x :=
    (chartAt E x).left_inv (mem_chart_source E x)
  have hA : (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E x).symm (chartAt E x x) : E →L[ℝ] E) =
      ContinuousLinearMap.id ℝ E := by
    rw [mfderiv_symm_eq_fderiv (chart_mem_atlas E x) hy, hx]
    have : (chartAt E x ∘ (chartAt E x).symm) =ᶠ[𝓝 (chartAt E x x)] id := by
      filter_upwards [(chartAt E x).open_target.mem_nhds hy] with z hz
      exact (chartAt E x).right_inv hz
    rw [this.fderiv_eq]
    exact fderiv_id
  have hG : ∀ x' : X, x' = x → ∀ a b : E, G x' a b = G x a b := by
    rintro _ rfl a b
    rfl
  ext u v
  unfold chartMetric
  refine (hG _ hx _ _).trans ?_
  exact congrArg₂ (fun a b : E => G x a b) (congrArg (fun A : E →L[ℝ] E => A u) hA)
    (congrArg (fun A : E →L[ℝ] E => A v) hA)

/-- The derivative at a point of a function on a manifold with values in a normed space is the
derivative of its expression in the preferred chart at the point. -/
theorem mfderiv_eq_fderiv_comp_symm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : X → F} {x : X} (hf : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, F) f x) :
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f x : E →L[ℝ] F) =
      fderiv ℝ (f ∘ (chartAt E x).symm) (chartAt E x x) := by
  rw [hf.mfderiv]
  simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
    modelWithCornersSelf_coe, Set.range_id, fderivWithin_univ, Function.id_comp]
  rfl

/-- The metric of a manifold whose expression in each chart of the atlas is given by `g`: on the
tangent space at `x`, which is the model space in the coordinates of the preferred chart at `x`,
the inner product is the value at `x` of the metric of that chart. -/
noncomputable def metric [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ X] (hg : IsLocalMetric g) :
    ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ, E) x) where
  inner x := g (chartAt E x) (chartAt E x x)
  symm x v w := hg.symm _ (chart_mem_atlas E x) _ ((chartAt E x).map_source (mem_chart_source E x))
    v w
  pos x v hv := hg.pos _ (chart_mem_atlas E x) _
    ((chartAt E x).map_source (mem_chart_source E x)) v hv
  isVonNBounded x := isVonNBounded_setOf_lt_one (g (chartAt E x) (chartAt E x x))
    (hg.pos _ (chart_mem_atlas E x) _ ((chartAt E x).map_source (mem_chart_source E x)))
  contMDiff := by
    intro p₀
    refine (Bundle.contMDiffAt_section p₀).2 ?_
    have h1 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ) ∞
        (fun p : X => g (chartAt E p₀) (chartAt E p₀ p)) p₀ := by
      have hc : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (chartAt E p₀) p₀ :=
        contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas p₀)
          (mem_chart_source E p₀)
      have hg' : ContDiffAt ℝ ∞ (g (chartAt E p₀)) (chartAt E p₀ p₀) :=
        (hg.contDiffOn _ (chart_mem_atlas E p₀)).contDiffAt
          ((chartAt E p₀).open_target.mem_nhds ((chartAt E p₀).map_source (mem_chart_source E p₀)))
      exact hg'.contMDiffAt.comp p₀ hc
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [(chartAt E p₀).open_source.mem_nhds (mem_chart_source E p₀)] with p hp
    ext u v
    refine (trivializationAt_bilin_apply hp _ u v).trans ?_
    have hA : (trivializationAt E (TangentSpace 𝓘(ℝ, E)) p₀).symmL ℝ p =
        fderiv ℝ (chartAt E p ∘ (chartAt E p₀).symm) (chartAt E p₀ p) := by
      rw [TangentBundle.symmL_trivializationAt_eq_core hp, tangentBundleCore_coordChange_achart]
      simp only [modelWithCornersSelf_coe, Set.range_id, fderivWithin_univ]
      rfl
    rw [hA]
    exact (hg.compat _ (chart_mem_atlas E p₀) _ (chart_mem_atlas E p) p hp
      (mem_chart_source E p) u v).symm

/-- In a chart of the atlas the coordinate expression of the metric is the metric of the
chart. -/
theorem IsLocalMetric.chartMetric_metric [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ X]
    (hg : IsLocalMetric g) {e : OpenPartialHomeomorph X E} (he : e ∈ atlas E X) {y : E}
    (hy : y ∈ e.target) : chartMetric (metric hg).inner e y = g e y := by
  ext u v
  have h1 := hg.compat e he _ (chart_mem_atlas E (e.symm y)) (e.symm y) (e.map_target hy)
    (mem_chart_source E (e.symm y)) u v
  rw [e.right_inv hy] at h1
  rw [h1]
  unfold chartMetric
  simp only [mfderiv_symm_eq_fderiv he hy]
  rfl

/-- In a chart of the atlas the sectional curvatures of the coordinate expression of the metric
are those of the metric of the chart. -/
theorem IsLocalMetric.sectionalCurvature_chartMetric [FiniteDimensional ℝ E]
    [IsManifold 𝓘(ℝ, E) ∞ X] (hg : IsLocalMetric g) {e : OpenPartialHomeomorph X E}
    (he : e ∈ atlas E X) {y : E} (hy : y ∈ e.target) (u v : E) :
    sectionalCurvature (chartMetric (metric hg).inner e) y u v = sectionalCurvature (g e) y u v :=
  sectionalCurvature_congr
    (Filter.eventually_of_mem (e.open_target.mem_nhds hy) fun _ hz => hg.chartMetric_metric he hz)
    u v

/-- The inner product of the metric at a point, read in any chart of the atlas around the point:
the tangent vectors are carried to the chart by the derivative of the transition map from the
preferred chart at the point. -/
theorem IsLocalMetric.metric_inner_apply [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ X]
    (hg : IsLocalMetric g) {e : OpenPartialHomeomorph X E} (he : e ∈ atlas E X) {x : X}
    (hx : x ∈ e.source) (u v : E) :
    (metric hg).inner x u v =
      g e (e x) (fderiv ℝ (e ∘ (chartAt E x).symm) (chartAt E x x) u)
        (fderiv ℝ (e ∘ (chartAt E x).symm) (chartAt E x x) v) :=
  hg.compat _ (chart_mem_atlas E x) e he x (mem_chart_source E x) hx u v

end Metric

/-! ### The atlas of a family of charts -/

section Atlas

variable {X : Type*} [TopologicalSpace X] {ι : Type*}

/-- The atlas of `X` made of a family `φ` of charts whose sources cover `X`; the preferred chart
at a point is one of the charts of the family around it. -/
@[reducible] noncomputable def chartedSpace (φ : ι → OpenPartialHomeomorph X E)
    (hφ : ∀ x, ∃ i, x ∈ (φ i).source) : ChartedSpace E X where
  atlas := Set.range φ
  chartAt x := φ (hφ x).choose
  mem_chart_source x := (hφ x).choose_spec
  chart_mem_atlas _ := Set.mem_range_self _

/-- A family of charts that cover `X`, with smooth transition maps, makes `X` a smooth
manifold. -/
theorem isManifold_chartedSpace (φ : ι → OpenPartialHomeomorph X E)
    (hφ : ∀ x, ∃ i, x ∈ (φ i).source)
    (hs : ∀ i j, ContDiffOn ℝ ∞ ((φ i).symm ≫ₕ φ j) ((φ i).symm ≫ₕ φ j).source) :
    @IsManifold ℝ _ E _ _ E _ 𝓘(ℝ, E) ∞ X _ (chartedSpace φ hφ) := by
  let _ := chartedSpace φ hφ
  refine isManifold_of_contDiffOn 𝓘(ℝ, E) ∞ X ?_
  rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩
  simpa using hs i j

/-- **A Riemannian manifold from local models.** Let `φ` be a family of charts of a space `X`
with values in a finite-dimensional normed space, whose sources cover `X` and whose transition
maps are smooth, and let `g i` be a metric in coordinates on the target of `φ i`, smooth,
symmetric and positive definite, such that the transition maps are isometries between these
metrics. Then `X` has an atlas, made of the charts `φ i`, a smooth structure and a smooth
Riemannian metric whose coordinate expression in the chart `φ i` is `g i`. -/
theorem exists_metric [FiniteDimensional ℝ E] (φ : ι → OpenPartialHomeomorph X E)
    (g : ι → E → E →L[ℝ] E →L[ℝ] ℝ) (hφ : ∀ x, ∃ i, x ∈ (φ i).source)
    (hs : ∀ i j, ContDiffOn ℝ ∞ ((φ i).symm ≫ₕ φ j) ((φ i).symm ≫ₕ φ j).source)
    (hg : ∀ i, ContDiffOn ℝ ∞ (g i) (φ i).target)
    (hsymm : ∀ i, ∀ y ∈ (φ i).target, ∀ u v, g i y u v = g i y v u)
    (hpos : ∀ i, ∀ y ∈ (φ i).target, ∀ u, u ≠ 0 → 0 < g i y u u)
    (hcompat : ∀ i j, ∀ x ∈ (φ i).source, x ∈ (φ j).source → ∀ u v,
      g i (φ i x) u v =
        g j (φ j x) (fderiv ℝ (φ j ∘ (φ i).symm) (φ i x) u)
          (fderiv ℝ (φ j ∘ (φ i).symm) (φ i x) v)) :
    ∃ (_ : ChartedSpace E X) (_ : IsManifold 𝓘(ℝ, E) ∞ X)
      (G : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ, E) x)),
      atlas E X = Set.range φ ∧
        ∀ i, ∀ y ∈ (φ i).target, chartMetric G.inner (φ i) y = g i y := by
  let cs : ChartedSpace E X := chartedSpace φ hφ
  have m : IsManifold 𝓘(ℝ, E) ∞ X := isManifold_chartedSpace φ hφ hs
  -- the metric of a chart: that of any index of the chart
  classical
  let g' : OpenPartialHomeomorph X E → E → E →L[ℝ] E →L[ℝ] ℝ := fun e =>
    if h : ∃ i, φ i = e then g h.choose else 0
  have hg'eq : ∀ i, ∀ y ∈ (φ i).target, g' (φ i) y = g i y := by
    intro i y hy
    have h : ∃ j, φ j = φ i := ⟨i, rfl⟩
    have hj : φ h.choose = φ i := h.choose_spec
    have hx : (φ i).symm y ∈ (φ i).source := (φ i).map_target hy
    have hx' : (φ i).symm y ∈ (φ h.choose).source := by rw [hj]; exact hx
    have h1 := hcompat h.choose i ((φ i).symm y) hx' hx
    have hy' : φ h.choose ((φ i).symm y) = y := by rw [hj]; exact (φ i).right_inv hy
    have hid : fderiv ℝ (φ i ∘ (φ h.choose).symm) y = ContinuousLinearMap.id ℝ E := by
      have : (φ i ∘ (φ h.choose).symm) =ᶠ[𝓝 y] id := by
        filter_upwards [(φ i).open_target.mem_nhds hy] with z hz
        rw [hj]
        exact (φ i).right_inv hz
      rw [this.fderiv_eq]
      exact fderiv_id
    ext u v
    have h2 := h1 u v
    rw [hy', hid, (φ i).right_inv hy] at h2
    simp only [g', dif_pos h]
    exact h2
  have hloc : IsLocalMetric g' := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro _ ⟨i, rfl⟩
      exact (hg i).congr fun y hy => hg'eq i y hy
    · rintro _ ⟨i, rfl⟩ y hy u v
      rw [hg'eq i y hy]
      exact hsymm i y hy u v
    · rintro _ ⟨i, rfl⟩ y hy u hu
      rw [hg'eq i y hy]
      exact hpos i y hy u hu
    · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ x hx hx' u v
      rw [hg'eq i _ ((φ i).map_source hx), hg'eq j _ ((φ j).map_source hx')]
      exact hcompat i j x hx hx' u v
  refine ⟨cs, m, metric hloc, rfl, fun i y hy => ?_⟩
  rw [hloc.chartMetric_metric (Set.mem_range_self i) hy, hg'eq i y hy]

end Atlas

/-! ### Witnesses of complete metrics with prescribed curvatures -/

/-- A Hausdorff second countable space with a family of charts with values in `ℝⁿ`, whose
transition maps are smooth, and compatible metrics in coordinates whose sectional curvatures lie
in `K`, admits a complete metric with curvatures in `K` as soon as every smooth Riemannian metric
of `X` that has these coordinate expressions is complete. -/
theorem admits {n : ℕ} {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    {ι : Type*} (φ : ι → OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin n)))
    (g : ι → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (hφ : ∀ x, ∃ i, x ∈ (φ i).source)
    (hs : ∀ i j, ContDiffOn ℝ ∞ ((φ i).symm ≫ₕ φ j) ((φ i).symm ≫ₕ φ j).source)
    (hg : ∀ i, ContDiffOn ℝ ∞ (g i) (φ i).target)
    (hsymm : ∀ i, ∀ y ∈ (φ i).target, ∀ u v, g i y u v = g i y v u)
    (hpos : ∀ i, ∀ y ∈ (φ i).target, ∀ u, u ≠ 0 → 0 < g i y u u)
    (hcompat : ∀ i j, ∀ x ∈ (φ i).source, x ∈ (φ j).source → ∀ u v,
      g i (φ i x) u v =
        g j (φ j x) (fderiv ℝ (φ j ∘ (φ i).symm) (φ i x) u)
          (fderiv ℝ (φ j ∘ (φ i).symm) (φ i x) v))
    {K : Set ℝ}
    (hK : ∀ i, ∀ y ∈ (φ i).target, ∀ u v, LinearIndependent ℝ ![u, v] →
      sectionalCurvature (g i) y u v ∈ K)
    (hcomplete : ∀ (_ : ChartedSpace (EuclideanSpace ℝ (Fin n)) X) (_ : IsManifold (𝓡 n) ∞ X)
      (G : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
        (fun x : X => TangentSpace (𝓡 n) x)),
      atlas (EuclideanSpace ℝ (Fin n)) X = Set.range φ →
      (∀ i, ∀ y ∈ (φ i).target, chartMetric G.inner (φ i) y = g i y) → IsComplete G) :
    AdmitsCompleteMetricWithCurvatureIn n X K := by
  obtain ⟨cs, m, G, hatlas, hG⟩ := exists_metric φ g hφ hs hg hsymm hpos hcompat
  refine ⟨inferInstance, inferInstance, cs, m, G, hcomplete cs m G hatlas hG, ?_⟩
  intro e he y hy u v huv
  rw [hatlas] at he
  obtain ⟨i, rfl⟩ := he
  have h : chartMetric G.inner (φ i) =ᶠ[𝓝 y] g i :=
    Filter.eventually_of_mem ((φ i).open_target.mem_nhds hy) fun z hz => hG i z hz
  rw [sectionalCurvature_congr h]
  exact hK i y hy u v huv

end LocalModels

end Riemannian
