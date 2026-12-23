/-
Riemannian manifolds given by local parametrisations with compatible metrics.
-/
import Canon.Lemmas.Riemannian.LocalModels
import Canon.Lemmas.Topology.LocalHomeomorphCountable

/-!
# Local parametrisations with compatible metrics

A Riemannian manifold is often at hand as a space `X` covered by the images of maps
`param a : ℝⁿ → X`, each a local homeomorphism on an open domain `dom a` that carries a metric
`metric a` in coordinates, such that wherever two of these maps meet one passes from one to the
other by a smooth change of parameters that carries the first metric to the second. The
parametrisations need not be injective: coverings and quotient maps are allowed.

* `Riemannian.ParamAtlas n X`: such a family of parametrisations of `X`.
* `Riemannian.ParamAtlas.chart`: the charts of `X` that the family gives, the local inverses of
  the parametrisations; their transition maps are smooth
  (`Riemannian.ParamAtlas.contDiffOn_chart_symm_trans`) and are isometries between the metrics
  (`Riemannian.ParamAtlas.metric_compat`).
* `Riemannian.ParamAtlas.secondCountableTopology`: countably many parametrisations cover a second
  countable space.
-/

open scoped Manifold ContDiff Topology

namespace Riemannian

/-- Local parametrisations of a space by open subsets of `ℝⁿ`, with a metric in each, compatible
under smooth changes of parameter. -/
structure ParamAtlas (n : ℕ) (X : Type*) [TopologicalSpace X] where
  /-- The index type of the parametrisations. -/
  ι : Type
  /-- The domain of each parametrisation. -/
  dom : ι → Set (EuclideanSpace ℝ (Fin n))
  /-- The parametrisations. -/
  param : ι → EuclideanSpace ℝ (Fin n) → X
  /-- The metric in each parameter domain. -/
  metric : ι → EuclideanSpace ℝ (Fin n) →
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ
  isOpen_dom : ∀ a, IsOpen (dom a)
  isLocalHomeomorphOn : ∀ a, IsLocalHomeomorphOn (param a) (dom a)
  cover : ∀ x, ∃ a, ∃ y ∈ dom a, param a y = x
  contDiffOn_metric : ∀ a, ContDiffOn ℝ ∞ (metric a) (dom a)
  symm : ∀ a, ∀ y ∈ dom a, ∀ u v, metric a y u v = metric a y v u
  pos : ∀ a, ∀ y ∈ dom a, ∀ u, u ≠ 0 → 0 < metric a y u u
  transition : ∀ a b, ∀ y ∈ dom a, ∀ y' ∈ dom b, param a y = param b y' →
    ∃ τ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
      ContDiffAt ℝ ∞ τ y ∧ τ y = y' ∧ (∀ᶠ z in 𝓝 y, param b (τ z) = param a z) ∧
      ∀ᶠ z in 𝓝 y, ∀ u v, metric a z u v = metric b (τ z) (fderiv ℝ τ z u) (fderiv ℝ τ z v)

namespace ParamAtlas

variable {n : ℕ} {X : Type*} [TopologicalSpace X] (P : ParamAtlas n X)

/-! ### The charts -/

/-- The index type of the charts given by the parametrisations: a parametrisation and a point of
its domain. -/
def Index : Type :=
  Σ a : P.ι, P.dom a

/-- The chart of `X` around the image of a point `y` of the domain of a parametrisation: the
inverse of the parametrisation on a neighbourhood of `y` in the domain that the parametrisation
maps homeomorphically onto an open set. -/
noncomputable def chart (j : P.Index) : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin n)) :=
  ((P.isLocalHomeomorphOn j.1 j.2 j.2.2).choose.restrOpen (P.dom j.1) (P.isOpen_dom j.1)).symm

/-- The inverse of a chart is its parametrisation. -/
theorem coe_chart_symm (j : P.Index) : ⇑(P.chart j).symm = P.param j.1 :=
  (P.isLocalHomeomorphOn j.1 j.2 j.2.2).choose_spec.2.symm

/-- The target of the chart `P.chart j` lies in the domain of its parametrisation. -/
theorem chart_target_subset (j : P.Index) : (P.chart j).target ⊆ P.dom j.1 :=
  fun _ h => h.2

/-- The point of the index `j` lies in the target of the chart `P.chart j`. -/
theorem mem_chart_target (j : P.Index) :
    (j.2 : EuclideanSpace ℝ (Fin n)) ∈ (P.chart j).target :=
  ⟨(P.isLocalHomeomorphOn j.1 j.2 j.2.2).choose_spec.1, j.2.2⟩

/-- The parametrisation maps the target of the chart `P.chart j` into its source. -/
theorem param_mem_chart_source (j : P.Index) {w : EuclideanSpace ℝ (Fin n)}
    (hw : w ∈ (P.chart j).target) : P.param j.1 w ∈ (P.chart j).source := by
  rw [← P.coe_chart_symm j]
  exact (P.chart j).map_target hw

/-- On the target of the chart `P.chart j` the chart is a left inverse of the parametrisation. -/
theorem chart_param (j : P.Index) {w : EuclideanSpace ℝ (Fin n)}
    (hw : w ∈ (P.chart j).target) : P.chart j (P.param j.1 w) = w := by
  rw [← P.coe_chart_symm j]
  exact (P.chart j).right_inv hw

/-- On the source of the chart `P.chart j` the parametrisation is a left inverse of the chart. -/
theorem param_chart (j : P.Index) {x : X} (hx : x ∈ (P.chart j).source) :
    P.param j.1 (P.chart j x) = x := by
  rw [← P.coe_chart_symm j]
  exact (P.chart j).left_inv hx

/-- The charts cover the space. -/
theorem exists_mem_chart_source (x : X) : ∃ j, x ∈ (P.chart j).source := by
  obtain ⟨a, y, hy, rfl⟩ := P.cover x
  exact ⟨⟨a, y, hy⟩, P.param_mem_chart_source _ (P.mem_chart_target _)⟩

/-- Near a point of its domain, the transition map between two charts is a smooth change of
parameters that carries the metric of the first parametrisation to that of the second. -/
theorem exists_transition (i j : P.Index) {w : EuclideanSpace ℝ (Fin n)}
    (hw : w ∈ (P.chart i).target) (hw' : P.param i.1 w ∈ (P.chart j).source) :
    ∃ τ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n), ContDiffAt ℝ ∞ τ w ∧
      (P.chart j ∘ P.param i.1) =ᶠ[𝓝 w] τ ∧
      ∀ u v, P.metric i.1 w u v = P.metric j.1 (τ w) (fderiv ℝ τ w u) (fderiv ℝ τ w v) := by
  have hw2 : P.chart j (P.param i.1 w) ∈ (P.chart j).target := (P.chart j).map_source hw'
  obtain ⟨τ, hτ, hτw, hτp, hτg⟩ := P.transition i.1 j.1 w (P.chart_target_subset i hw) _
    (P.chart_target_subset j hw2) (P.param_chart j hw').symm
  refine ⟨τ, hτ, ?_, hτg.self_of_nhds⟩
  have h1 : ∀ᶠ z in 𝓝 w, τ z ∈ (P.chart j).target :=
    hτ.continuousAt.eventually_mem ((P.chart j).open_target.mem_nhds (hτw ▸ hw2))
  filter_upwards [h1, hτp] with z hz hz'
  rw [Function.comp_apply, ← hz', P.chart_param j hz]

/-- The transition maps between the charts are smooth. -/
theorem contDiffOn_chart_symm_trans (i j : P.Index) :
    ContDiffOn ℝ ∞ ((P.chart i).symm ≫ₕ P.chart j) ((P.chart i).symm ≫ₕ P.chart j).source := by
  intro w hw
  have hw1 : w ∈ (P.chart i).target := hw.1
  have hw2 : P.param i.1 w ∈ (P.chart j).source := by
    have h : (P.chart i).symm w ∈ (P.chart j).source := hw.2
    rwa [P.coe_chart_symm] at h
  obtain ⟨τ, hτ, hτe, -⟩ := P.exists_transition i j hw1 hw2
  have hcoe : ⇑((P.chart i).symm ≫ₕ P.chart j) = P.chart j ∘ P.param i.1 := by
    rw [OpenPartialHomeomorph.coe_trans, P.coe_chart_symm]
  rw [hcoe]
  exact (hτ.congr_of_eventuallyEq hτe).contDiffWithinAt

/-- The transition maps between the charts are isometries between the metrics of the
parametrisations. -/
theorem metric_compat (i j : P.Index) {x : X} (hx : x ∈ (P.chart i).source)
    (hx' : x ∈ (P.chart j).source) (u v : EuclideanSpace ℝ (Fin n)) :
    P.metric i.1 (P.chart i x) u v =
      P.metric j.1 (P.chart j x) (fderiv ℝ (P.chart j ∘ (P.chart i).symm) (P.chart i x) u)
        (fderiv ℝ (P.chart j ∘ (P.chart i).symm) (P.chart i x) v) := by
  have hw : P.chart i x ∈ (P.chart i).target := (P.chart i).map_source hx
  have hxw : P.param i.1 (P.chart i x) = x := P.param_chart i hx
  obtain ⟨τ, -, hτe, hτg⟩ := P.exists_transition i j hw (hxw.symm ▸ hx')
  have hτw : τ (P.chart i x) = P.chart j x := by
    rw [← hτe.self_of_nhds, Function.comp_apply, hxw]
  rw [P.coe_chart_symm, hτe.fderiv_eq, ← hτw]
  exact hτg u v

/-! ### Second countability -/

/-- A space with countably many parametrisations is second countable. -/
theorem secondCountableTopology [Countable P.ι] : SecondCountableTopology X :=
  TopologicalSpace.secondCountableTopology_of_countable_isLocalHomeomorphOn P.param P.dom
    P.isOpen_dom P.isLocalHomeomorphOn P.cover

end ParamAtlas

end Riemannian
