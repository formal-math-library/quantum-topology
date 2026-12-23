/-
The functions and the volume of a metric under an isometry between open sets.
-/
import Canon.Lemmas.Riemannian.Global.LocalComparison

/-!
# Isometries between open sets

Let the partial homeomorphism `Φ` be smooth both ways and carry `g` to `h`.

* `Riemannian.Global.scal_comp_eq`, `gradInner_comp_eq`: scalar curvature and `|df|²` correspond.
* `Riemannian.Global.map_restrict_volumeMeasure`: the volume measures correspond.
* `Riemannian.Global.setIntegral_target_eq`: so do integrals of continuous functions.
-/

open scoped Manifold ContDiff Topology
open Bundle MeasureTheory Set Filter
open Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)

namespace Riemannian.Global

variable {n : ℕ}
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N]
  {g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)}
  {h : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : N => TangentSpace (𝓡 n) x)}
  {Φ : OpenPartialHomeomorph M N}

/-- An isometry between open sets, read in the preferred charts at a point and its image. -/
theorem localIsometry_chart_data (hΦ : ContMDiffOn (𝓡 n) (𝓡 n) ∞ Φ Φ.source)
    (hiso : ∀ x ∈ Φ.source, ∀ v w, h.inner (Φ x) (mfderiv (𝓡 n) (𝓡 n) Φ x v)
      (mfderiv (𝓡 n) (𝓡 n) Φ x w) = g.inner x v w) {x : M} (hx : x ∈ Φ.source) :
    (chartAt (EuclideanSpace ℝ (Fin n)) (Φ x) ∘ Φ ∘ (chartAt (EuclideanSpace ℝ (Fin n)) x).symm)
        (chartPt x) = chartPt (Φ x) ∧
      ContDiffAt ℝ ∞ (chartAt (EuclideanSpace ℝ (Fin n)) (Φ x) ∘ Φ ∘
        (chartAt (EuclideanSpace ℝ (Fin n)) x).symm) (chartPt x) ∧
      PullsBackNear (chartG g x) (chartG h (Φ x)) (chartAt (EuclideanSpace ℝ (Fin n)) (Φ x) ∘ Φ ∘
        (chartAt (EuclideanSpace ℝ (Fin n)) x).symm) (chartPt x) := by
  have hl : (chartAt (EuclideanSpace ℝ (Fin n)) x).symm (chartPt x) = x :=
    (chartAt _ x).left_inv (mem_chart_source _ x)
  have h1 : (chartAt (EuclideanSpace ℝ (Fin n)) (Φ x) ∘ Φ ∘
      (chartAt (EuclideanSpace ℝ (Fin n)) x).symm) (chartPt x) = chartPt (Φ x) := by
    simp only [Function.comp_apply, hl]
    rfl
  obtain ⟨h2, h3⟩ := pullsBackNear_chartMetric_comap g.inner h.inner (f := Φ)
    (chart_mem_atlas (EuclideanSpace ℝ (Fin n)) x)
    (chart_mem_atlas (EuclideanSpace ℝ (Fin n)) (Φ x))
    ((chartAt (EuclideanSpace ℝ (Fin n)) x).map_source (mem_chart_source _ x))
    (by rw [show chartAt (EuclideanSpace ℝ (Fin n)) x x = chartPt x from rfl, hl]
        exact mem_chart_source _ _)
    Φ.open_source
    (by rw [show chartAt (EuclideanSpace ℝ (Fin n)) x x = chartPt x from rfl, hl]; exact hx)
    hΦ fun z hz v w => (hiso z hz v w).symm
  exact ⟨h1, h2, h3⟩

/-- Scalar curvature is preserved by isometries between open sets. -/
theorem scal_comp_eq (hΦ : ContMDiffOn (𝓡 n) (𝓡 n) ∞ Φ Φ.source)
    (hiso : ∀ x ∈ Φ.source, ∀ v w, h.inner (Φ x) (mfderiv (𝓡 n) (𝓡 n) Φ x v)
      (mfderiv (𝓡 n) (𝓡 n) Φ x w) = g.inner x v w) {x : M} (hx : x ∈ Φ.source) :
    scal g x = scal h (Φ x) := by
  obtain ⟨h1, h2, h3⟩ := localIsometry_chart_data hΦ hiso hx
  have e := Coord.scal_pullback (isMetricOn_chartMetric g (chart_mem_atlas _ x))
    (isMetricOn_chartMetric h (chart_mem_atlas _ (Φ x)))
    ((chartAt (EuclideanSpace ℝ (Fin n)) x).map_source (mem_chart_source _ x))
    (by rw [show chartAt (EuclideanSpace ℝ (Fin n)) x x = chartPt x from rfl, h1]
        exact (chartAt (EuclideanSpace ℝ (Fin n)) (Φ x)).map_source (mem_chart_source _ _))
    (h2.of_le (WithTop.coe_le_coe.2 le_top)) h3
  rw [show chartAt (EuclideanSpace ℝ (Fin n)) x x = chartPt x from rfl, h1] at e
  exact e

/-- The squared norm of a differential is preserved by isometries between open sets. -/
theorem gradInner_comp_eq (hΦ : ContMDiffOn (𝓡 n) (𝓡 n) ∞ Φ Φ.source)
    (hiso : ∀ x ∈ Φ.source, ∀ v w, h.inner (Φ x) (mfderiv (𝓡 n) (𝓡 n) Φ x v)
      (mfderiv (𝓡 n) (𝓡 n) Φ x w) = g.inner x v w) {x : M} (hx : x ∈ Φ.source)
    {f : M → ℝ} {f' : N → ℝ} (hf' : ContMDiffAt (𝓡 n) 𝓘(ℝ, ℝ) 1 f' (Φ x))
    (hf : f =ᶠ[𝓝 x] f' ∘ Φ) : gradInner g f f x = gradInner h f' f' (Φ x) := by
  obtain ⟨h1, h2, h3⟩ := localIsometry_chart_data hΦ hiso hx
  set c := chartAt (EuclideanSpace ℝ (Fin n)) x
  set c' := chartAt (EuclideanSpace ℝ (Fin n)) (Φ x)
  have hy : chartPt x ∈ c.target := c.map_source (mem_chart_source _ x)
  have hl : c.symm (chartPt x) = x := c.left_inv (mem_chart_source _ x)
  have hev : f ∘ c.symm =ᶠ[𝓝 (chartPt x)] (f' ∘ c'.symm) ∘ (c' ∘ Φ ∘ c.symm) := by
    have hc : ContinuousAt c.symm (chartPt x) := c.symm.continuousAt hy
    have hP : ∀ᶠ z in 𝓝 x, f z = f' (Φ z) ∧ Φ z ∈ c'.source :=
      hf.and ((Φ.continuousAt hx).preimage_mem_nhds
        (c'.open_source.mem_nhds (mem_chart_source _ _)))
    rw [← hl] at hP
    filter_upwards [hc.eventually hP] with z hz
    simp only [Function.comp_apply]
    rw [hz.1, c'.left_inv hz.2]
  have hd : DifferentiableAt ℝ (f' ∘ c'.symm) ((c' ∘ Φ ∘ c.symm) (chartPt x)) := by
    rw [h1]
    exact (contDiffAt_comp_symm (WithTop.coe_le_coe.2 le_top) (chart_mem_atlas _ (Φ x))
      (mem_chart_source _ (Φ x)) hf').differentiableAt one_ne_zero
  have e := Coord.gradInner_pullback (isMetricOn_chartMetric g (chart_mem_atlas _ x)) hy
    (h2.differentiableAt (by simp)) h3 hd hd hev hev
  rw [h1] at e
  exact e

variable [MeasurableSpace M] [BorelSpace M] [MeasurableSpace N] [BorelSpace N]
  [CompactSpace M] [CompactSpace N]

/-- **Isometries between open sets preserve the volume measure.** -/
theorem map_restrict_volumeMeasure (hΦ : ContMDiffOn (𝓡 n) (𝓡 n) ∞ Φ Φ.source)
    (hiso : ∀ x ∈ Φ.source, ∀ v w, h.inner (Φ x) (mfderiv (𝓡 n) (𝓡 n) Φ x v)
      (mfderiv (𝓡 n) (𝓡 n) Φ x w) = g.inner x v w) :
    ((Riemannian.volumeMeasure h).restrict Φ.target).map Φ.symm =
      (Riemannian.volumeMeasure g).restrict Φ.source := by
  have hiso' : ∀ x ∈ Φ.source, ∀ v, comapForm h Φ x v v = 1 * g.inner x v v := fun x hx v => by
    rw [one_mul, comapForm_apply, hiso x hx v v]
  refine le_antisymm ?_ ?_
  · simpa using map_restrict_volumeMeasure_le zero_le_one hΦ fun x hx v => (hiso' x hx v).le
  · simpa using smul_restrict_volumeMeasure_le zero_le_one hΦ fun x hx v => (hiso' x hx v).ge

/-- Integrals correspond under an isometry between open sets. -/
theorem setIntegral_target_eq (hΦ : ContMDiffOn (𝓡 n) (𝓡 n) ∞ Φ Φ.source)
    (hiso : ∀ x ∈ Φ.source, ∀ v w, h.inner (Φ x) (mfderiv (𝓡 n) (𝓡 n) Φ x v)
      (mfderiv (𝓡 n) (𝓡 n) Φ x w) = g.inner x v w) {F : M → ℝ} (hF : Continuous F) :
    ∫ y in Φ.target, F (Φ.symm y) ∂(Riemannian.volumeMeasure h) =
      ∫ x in Φ.source, F x ∂(Riemannian.volumeMeasure g) := by
  rw [← map_restrict_volumeMeasure hΦ hiso,
    integral_map (Φ.continuousOn_symm.aemeasurable Φ.open_target.measurableSet)
      hF.aestronglyMeasurable]

end Riemannian.Global
