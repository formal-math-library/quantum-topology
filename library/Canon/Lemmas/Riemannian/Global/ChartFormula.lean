/-
Scalar curvature, gradient and Laplacian in an arbitrary chart of the atlas.
-/
import Canon.Lemmas.Riemannian.Coordinate.Transform
import Canon.Lemmas.Riemannian.Global.Defs

/-!
# The functions of a metric in any chart

* `Riemannian.Global.scal_eq`, `gradInner_eq`, `lap_eq`: the values at a point may be computed in
  any chart of the atlas around it.
* `Riemannian.Global.contMDiff_scal`, `contMDiff_gradInner`, `contMDiff_lap`.
-/

open scoped Manifold ContDiff Topology
open Bundle Filter
open Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)

namespace Riemannian

namespace Global

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]
  (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x))
  {e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))} {x : M} {f h : M → ℝ}

/-- A function of class `C^k` on the manifold is of class `C^k` in the coordinates of a chart of
the atlas. -/
theorem contDiffAt_comp_symm {k : ℕ∞ω} (hk : k ≤ ∞) (he : e ∈ atlas (EuclideanSpace ℝ (Fin n)) M)
    (hx : x ∈ e.source) (hf : ContMDiffAt (𝓡 n) 𝓘(ℝ, ℝ) k f x) :
    ContDiffAt ℝ k (f ∘ e.symm) (e x) := by
  have hs : ContMDiffAt (𝓡 n) (𝓡 n) k e.symm (e x) :=
    (((contMDiffOn_symm_of_mem_maximalAtlas (n := ∞) (IsManifold.subset_maximalAtlas he)).of_le
      hk).contMDiffAt (e.open_target.mem_nhds (e.map_source hx)))
  exact contMDiffAt_iff_contDiffAt.1 ((e.left_inv hx).symm ▸ hf |>.comp (e x) hs)

/-- A function of class `C^∞` on the manifold is smooth on the target of a chart of the atlas. -/
theorem contDiffOn_comp_symm (he : e ∈ atlas (EuclideanSpace ℝ (Fin n)) M)
    (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) : ContDiffOn ℝ ∞ (f ∘ e.symm) e.target := fun y hy => by
  have h := contDiffAt_comp_symm (k := ∞) le_rfl he (e.map_target hy) (hf _)
  rw [e.right_inv hy] at h
  exact h.contDiffWithinAt

/-- The data of the transition from the preferred chart at a point to another chart around it. -/
theorem transition_data (he : e ∈ atlas (EuclideanSpace ℝ (Fin n)) M) (hx : x ∈ e.source) :
    IsMetricOn (chartG g x) (chartAt (EuclideanSpace ℝ (Fin n)) x).target ∧
      IsMetricOn (chartMetric g.inner e) e.target ∧
      chartPt x ∈ (chartAt (EuclideanSpace ℝ (Fin n)) x).target ∧
      (e ∘ (chartAt (EuclideanSpace ℝ (Fin n)) x).symm) (chartPt x) = e x ∧
      ContDiffAt ℝ ∞ (e ∘ (chartAt (EuclideanSpace ℝ (Fin n)) x).symm) (chartPt x) ∧
      PullsBackNear (chartG g x) (chartMetric g.inner e)
        (e ∘ (chartAt (EuclideanSpace ℝ (Fin n)) x).symm) (chartPt x) := by
  have hc := chart_mem_atlas (EuclideanSpace ℝ (Fin n)) x
  have hy := (chartAt (EuclideanSpace ℝ (Fin n)) x).map_source (mem_chart_source _ x)
  have hl : (chartAt (EuclideanSpace ℝ (Fin n)) x).symm (chartPt x) ∈ e.source := by
    rw [chartPt, (chartAt _ x).left_inv (mem_chart_source _ x)]
    exact hx
  exact ⟨isMetricOn_chartMetric g hc, isMetricOn_chartMetric g he, hy,
    (transition_chartAt he hx).1, contDiffAt_transition hc he hy hl,
    pullsBackNear_chartMetric g hc he hy hl⟩

omit [IsManifold (𝓡 n) ∞ M] in
/-- Read in the preferred chart, a function is its reading in another chart composed with the
transition map. -/
theorem comp_symm_eventuallyEq (hx : x ∈ e.source) (f : M → ℝ) :
    f ∘ (chartAt (EuclideanSpace ℝ (Fin n)) x).symm =ᶠ[𝓝 (chartPt x)]
      (f ∘ e.symm) ∘ (e ∘ (chartAt (EuclideanSpace ℝ (Fin n)) x).symm) := by
  set c := chartAt (EuclideanSpace ℝ (Fin n)) x
  have hy : chartPt x ∈ c.target := c.map_source (mem_chart_source _ x)
  have hl : c.symm (chartPt x) ∈ e.source := by
    rw [chartPt, c.left_inv (mem_chart_source _ x)]
    exact hx
  filter_upwards [(c.symm.continuousAt hy).preimage_mem_nhds (e.open_source.mem_nhds hl)]
    with z hz
  simp only [Function.comp_apply]
  rw [e.left_inv hz]

/-- **The scalar curvature may be computed in any chart of the atlas.** -/
theorem scal_eq (he : e ∈ atlas (EuclideanSpace ℝ (Fin n)) M) (hx : x ∈ e.source) :
    scal g x = Coord.scal (chartMetric g.inner e) (e x) := by
  obtain ⟨hm, hm', hy, h0, hτ, hp⟩ := transition_data g he hx
  have h := Coord.scal_pullback hm hm' hy (by rw [h0]; exact e.map_source hx)
    (hτ.of_le (WithTop.coe_le_coe.2 le_top)) hp
  rw [h0] at h
  exact h

/-- **The inner product of differentials may be computed in any chart of the atlas.** -/
theorem gradInner_eq (he : e ∈ atlas (EuclideanSpace ℝ (Fin n)) M) (hx : x ∈ e.source)
    (hf : ContMDiffAt (𝓡 n) 𝓘(ℝ, ℝ) 1 f x) (hh : ContMDiffAt (𝓡 n) 𝓘(ℝ, ℝ) 1 h x) :
    gradInner g f h x = Coord.gradInner (chartMetric g.inner e) (f ∘ e.symm) (h ∘ e.symm) (e x) := by
  obtain ⟨hm, -, hy, h0, hτ, hp⟩ := transition_data g he hx
  have h1 : (1 : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.2 le_top
  have h := Coord.gradInner_pullback hm hy (hτ.differentiableAt (by simp)) hp
    (by rw [h0]; exact (contDiffAt_comp_symm h1 he hx hf).differentiableAt one_ne_zero)
    (by rw [h0]; exact (contDiffAt_comp_symm h1 he hx hh).differentiableAt one_ne_zero)
    (comp_symm_eventuallyEq hx f) (comp_symm_eventuallyEq hx h)
  rw [h0] at h
  exact h

/-- **The Laplacian may be computed in any chart of the atlas.** -/
theorem lap_eq (he : e ∈ atlas (EuclideanSpace ℝ (Fin n)) M) (hx : x ∈ e.source)
    (hf : ContMDiffAt (𝓡 n) 𝓘(ℝ, ℝ) 2 f x) :
    lap g f x = Coord.lap (chartMetric g.inner e) (f ∘ e.symm) (e x) := by
  obtain ⟨hm, hm', hy, h0, hτ, hp⟩ := transition_data g he hx
  have h := Coord.lap_pullback hm hm' hy (by rw [h0]; exact e.map_source hx)
    (hτ.of_le (WithTop.coe_le_coe.2 le_top)) hp
    (by rw [h0]; exact contDiffAt_comp_symm (WithTop.coe_le_coe.2 le_top) he hx hf)
    (comp_symm_eventuallyEq hx f)
  rw [h0] at h
  exact h

/-- A function that near each point is a smooth function of the coordinates is smooth. -/
theorem contMDiff_of_chart
    (F : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin n) → ℝ)
    (hF : ∀ e ∈ atlas (EuclideanSpace ℝ (Fin n)) M, ContDiffOn ℝ ∞ (F e) e.target)
    (hf : ∀ e ∈ atlas (EuclideanSpace ℝ (Fin n)) M, ∀ x ∈ e.source, f x = F e (e x)) :
    ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f := fun x => by
  set c := chartAt (EuclideanSpace ℝ (Fin n)) x
  have hc := chart_mem_atlas (EuclideanSpace ℝ (Fin n)) x
  have h1 : ContMDiffAt (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun z => F c (c z)) x :=
    (contMDiffAt_iff_contDiffAt.2 ((hF c hc).contDiffAt
      (c.open_target.mem_nhds (c.map_source (mem_chart_source _ x))))).comp x
      (contMDiffAt_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hc) (mem_chart_source _ x))
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [c.open_source.mem_nhds (mem_chart_source _ x)] with z hz
  exact hf c hc z hz

/-- The scalar curvature is smooth. -/
theorem contMDiff_scal : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (scal g) :=
  contMDiff_of_chart (fun e => Coord.scal (chartMetric g.inner e))
    (fun _ he => Coord.contDiffOn_scal (isMetricOn_chartMetric g he))
    fun _ he _ hx => scal_eq g he hx

/-- The inner product of the differentials of smooth functions is smooth. -/
theorem contMDiff_gradInner (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f)
    (hh : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ h) : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (gradInner g f h) :=
  contMDiff_of_chart (fun e => Coord.gradInner (chartMetric g.inner e) (f ∘ e.symm) (h ∘ e.symm))
    (fun _ he => Coord.contDiffOn_gradInner (isMetricOn_chartMetric g he)
      (contDiffOn_comp_symm he hf) (contDiffOn_comp_symm he hh))
    fun _ he x hx => gradInner_eq g he hx ((hf x).of_le (WithTop.coe_le_coe.2 le_top))
      ((hh x).of_le (WithTop.coe_le_coe.2 le_top))

/-- The Laplacian of a smooth function is smooth. -/
theorem contMDiff_lap (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) :
    ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (lap g f) :=
  contMDiff_of_chart (fun e => Coord.lap (chartMetric g.inner e) (f ∘ e.symm))
    (fun _ he => Coord.contDiffOn_lap (isMetricOn_chartMetric g he) (contDiffOn_comp_symm he hf))
    fun _ he x hx => lap_eq g he hx ((hf x).of_le (WithTop.coe_le_coe.2 le_top))

end Global

end Riemannian
