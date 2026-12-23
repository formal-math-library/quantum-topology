import Canon.Lemmas.Port.Manifold.TopologicalOrientability
import Canon.Lemmas.Port.Notions.Manifold.OrientedHomeomorph

/-!
# Orientation-preserving maps: agreement with differentials

On manifolds without boundary the topological notion agrees with the differential one at points
where the map is differentiable with bijective differential.
-/

noncomputable section

namespace Port

open Filter Topology Set
open scoped Manifold

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) 1 M] {N : Type*} [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) 1 N]
  {o : ManifoldOrientation (𝓡 n) M} {o' : ManifoldOrientation (𝓡 n) N} {f : M → N}

omit [IsManifold (𝓡 n) 1 M] [IsManifold (𝓡 n) 1 N] in
theorem eventually_continuousAt_chartExpression (hf : Continuous f)
    (L : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)) (x : M) :
    ∀ᶠ v in 𝓝 (extChartAt (𝓡 n) x x), ContinuousAt
      (fun v ↦ L.symm (extChartAt (𝓡 n) (f x) (f ((extChartAt (𝓡 n) x).symm v)))) v := by
  let c := chartAt (EuclideanSpace ℝ (Fin n)) x
  let c' := chartAt (EuclideanSpace ℝ (Fin n)) (f x)
  have hopen : IsOpen (c.target ∩ c.symm ⁻¹' (f ⁻¹' c'.source)) :=
    c.symm.continuousOn.isOpen_inter_preimage c.open_target (c'.open_source.preimage hf)
  have hx : c x ∈ c.target ∩ c.symm ⁻¹' (f ⁻¹' c'.source) :=
    ⟨c.map_source (mem_chart_source _ x), by
      simp [c, c', c.left_inv (mem_chart_source (EuclideanSpace ℝ (Fin n)) x)]⟩
  have hp : extChartAt (𝓡 n) x x = c x := by simp [c]
  rw [hp]
  filter_upwards [hopen.mem_nhds hx] with v hv
  have h2 : ContinuousAt (f ∘ c.symm) v := hf.continuousAt.comp (c.continuousAt_symm hv.1)
  have h3 : ContinuousAt c' ((f ∘ c.symm) v) := c'.continuousAt hv.2
  have h1 : ContinuousAt (fun v ↦ L.symm (c' (f (c.symm v)))) v :=
    L.symm.continuous.continuousAt.comp (f := c' ∘ (f ∘ c.symm)) (h3.comp h2)
  simpa [c, c'] using h1

omit [IsManifold (𝓡 n) 1 M] [IsManifold (𝓡 n) 1 N] in
/-- The chart expression of a map differentiable at `x`, corrected by `L`, has derivative the
corrected differential. -/
theorem hasFDerivAt_chartExpression {x : M} (hfd : MDifferentiableAt (𝓡 n) (𝓡 n) f x)
    (L : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (fun v ↦ L.symm (extChartAt (𝓡 n) (f x) (f ((extChartAt (𝓡 n) x).symm v))))
      ((L.symm : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)).comp
        (differential (𝓡 n) (𝓡 n) f x)) (extChartAt (𝓡 n) x x) := by
  have := hfd.hasMFDerivAt.2
  rw [show range (𝓡 n) = univ from range_id] at this
  have h' : HasFDerivAt (writtenInExtChartAt (𝓡 n) (𝓡 n) x f)
      (differential (𝓡 n) (𝓡 n) f x) (extChartAt (𝓡 n) x x) :=
    hasFDerivWithinAt_univ.1 this
  exact L.symm.hasFDerivAt.comp _ h' 

/-- A differentiable orientation-preserving map is topologically orientation-preserving. -/
theorem isTopologicallyOrientationPreserving_of_mdifferentiable
    (hfd : MDifferentiable (𝓡 n) (𝓡 n) f) (h : IsOrientationPreserving o o' f) :
    IsTopologicallyOrientationPreserving o o' f := by
  refine ⟨hfd.continuous, fun x _ ↦ ?_⟩
  let D := differential (𝓡 n) (𝓡 n) f x
  let L : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (LinearEquiv.ofBijective D.toLinearMap (h x).bijective).toContinuousLinearEquiv
  refine ⟨L, h x, (isOrientationPreservingAt_iff_det_pos (L := ContinuousLinearEquiv.refl ℝ _) ?_
    (eventually_continuousAt_chartExpression hfd.continuous L x)).2
      (by simp [ContinuousLinearMap.det])⟩
  have hc := hasFDerivAt_chartExpression (hfd x) L
  have he : ((ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin n))) :
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) =
      (L.symm : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)).comp D :=
    ContinuousLinearMap.ext fun v ↦ (L.symm_apply_apply v).symm
  exact he ▸ hc

end Port
