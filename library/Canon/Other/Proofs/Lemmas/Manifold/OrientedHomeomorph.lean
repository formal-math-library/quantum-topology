import Canon.Other.Proofs.Lemmas.Manifold.TopologicalOrientability
import Canon.Other.Proofs.Manifold.OrientedHomeomorph

/-!
# Orientation-preserving maps: agreement with differentials

On manifolds without boundary the topological notion agrees with the differential one at points
where the map is differentiable with bijective differential.
-/

noncomputable section

namespace Canon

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

/-- At a point of differentiability with bijective differential a topologically orientation
preserving map preserves the tangent orientations. -/
theorem IsTopologicallyOrientationPreserving.preservesOrientation
    (h : IsTopologicallyOrientationPreserving o o' f) {x : M}
    (hfd : MDifferentiableAt (𝓡 n) (𝓡 n) f x)
    (hb : Function.Bijective (differential (𝓡 n) (𝓡 n) f x)) :
    PreservesOrientation (differential (𝓡 n) (𝓡 n) f x).toLinearMap (o.orient x)
      (o'.orient (f x)) := by
  obtain ⟨L, hL, hdeg⟩ := h.2 x BoundarylessManifold.isInteriorPoint
  let D := differential (𝓡 n) (𝓡 n) f x
  let K : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
    ((LinearEquiv.ofBijective D.toLinearMap hb).toContinuousLinearEquiv).trans L.symm
  have hK : HasFDerivAt (fun v ↦ L.symm (extChartAt (𝓡 n) (f x) (f ((extChartAt (𝓡 n) x).symm v))))
      (K : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) (extChartAt (𝓡 n) x x) :=
    hasFDerivAt_chartExpression hfd L
  have hdet := (isOrientationPreservingAt_iff_det_pos hK
    (eventually_continuousAt_chartExpression h.1 L x)).1 hdeg
  have hKo : PreservesOrientation (K : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ
    (Fin n)).toLinearMap
      (o.orient x) (o.orient x) := (preservesOrientation_self_iff_det_pos _ _).2 hdet
  have he : D.toLinearMap = L.toLinearEquiv.toLinearMap ∘ₗ
      (K : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)).toLinearMap :=
    LinearMap.ext fun v ↦ (L.apply_symm_apply (D v)).symm
  change PreservesOrientation D.toLinearMap _ _
  rw [he]
  exact hKo.comp hL

/-- The correcting isomorphism may be any one that carries the one orientation to the other. -/
theorem IsTopologicallyOrientationPreserving.localDegree
    (h : IsTopologicallyOrientationPreserving o o' f) (x : M)
    (L' : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (hL' : PreservesOrientation L'.toLinearEquiv.toLinearMap (o.orient x) (o'.orient (f x))) :
    IsOrientationPreservingAt
      (fun v ↦ L'.symm (extChartAt (𝓡 n) (f x) (f ((extChartAt (𝓡 n) x).symm v))))
      (extChartAt (𝓡 n) x x) := by
  obtain ⟨L, hL, hdeg⟩ := h.2 x BoundarylessManifold.isInteriorPoint
  let K : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) := L.trans L'.symm
  have hKo : PreservesOrientation K.toLinearEquiv.toLinearMap (o.orient x) (o.orient x) :=
    hL.comp (hL'.symm fun y ↦ L'.apply_symm_apply y)
  have hdet : 0 < (K : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)).det :=
    (preservesOrientation_self_iff_det_pos _ _).1 hKo
  have := IsOrientationPreservingAt.comp ((isOrientationPreservingAt_linear_iff K _).2 hdet) hdeg
    (eventually_continuousAt_chartExpression h.1 L x).self_of_nhds
    (Eventually.of_forall fun _ ↦ K.continuous.continuousAt)
    (eventually_mem_nhdsWithin.mono fun _ hy e ↦ hy (K.injective e))
  rw [isOrientationPreservingAt_iff] at this ⊢
  refine this.congr (Eventually.of_forall fun v ↦ ?_)
  simp [K]

end Canon
