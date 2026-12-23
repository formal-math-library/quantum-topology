import Canon.Other.Proofs.Lemmas.Manifold.TopologicalOrientability
import Canon.Other.Proofs.Manifold.OrientedHomeomorph
import Canon.Other.Proofs.Manifold.StandardOrientation
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# The half-space in Euclidean space

Linear automorphisms of `ℝⁿ` restricted to the half-space preserve orientation according to their
effect on the standard orientation; the reflection in the boundary hyperplane reverses it.
-/

noncomputable section

namespace Canon

open Set Filter Topology
open scoped Manifold

variable {n : ℕ} [NeZero n]

/-- The reflection of `ℝⁿ` that changes the sign of the coordinate `0`. -/
def coordReflection (n : ℕ) [NeZero n] :
    EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (Submodule.reflection
    (ℝ ∙ (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin n)))ᗮ).toContinuousLinearEquiv

theorem coordReflection_apply (v : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    coordReflection n v i = if i = 0 then -v i else v i := by
  rcases eq_or_ne i 0 with rfl | h <;>
    simp [coordReflection, Submodule.reflection_orthogonal,
      Submodule.reflection_singleton_apply, EuclideanSpace.inner_single_left, *]
  ring

theorem det_coordReflection :
    (coordReflection n : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)).det < 0 := by
  change LinearMap.det (Submodule.reflection _).toLinearMap < 0
  rw [Submodule.det_reflection, Submodule.orthogonal_orthogonal,
    finrank_span_singleton (by simp)]
  norm_num

theorem preservesOrientation_coordReflection :
    PreservesOrientation (coordReflection n).toLinearEquiv.toLinearMap (-euclideanOrientation n)
      (euclideanOrientation n) := by
  rcases preservesOrientation_or_neg (A := (coordReflection n).toLinearEquiv.toLinearMap)
    (coordReflection n).bijective (-euclideanOrientation n) (euclideanOrientation n) with h | h
  · exact h
  · exact absurd ((preservesOrientation_self_iff_det_pos _ _).1 h) det_coordReflection.not_gt

theorem boundary_halfSpace :
    (𝓡∂ n).boundary (EuclideanHalfSpace n) = {x | x.val 0 = 0} := by
  ext x
  change extChartAt (𝓡∂ n) x x ∈ frontier (range (𝓡∂ n)) ↔ _
  rw [show extChartAt (𝓡∂ n) x x = x.val by simp [extChartAt, chartAt_self_eq],
    frontier_range_modelWithCornersEuclideanHalfSpace]
  exact eq_comm

/-- At an interior point of the half-space a linear map, read in the charts and corrected by
another one, is the composite linear map near the point. -/
theorem eventuallyEq_chartExpression_halfSpace
    (L K : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)) {x : EuclideanHalfSpace n}
    (hx : (𝓡∂ n).IsInteriorPoint x) :
    (fun v ↦ K.symm (extChartAt (𝓡 n) (L x.val) (L ((extChartAt (𝓡∂ n) x).symm v).val)))
      =ᶠ[𝓝 (extChartAt (𝓡∂ n) x x)] fun v ↦ K.symm (L v) := by
  filter_upwards [mem_interior_iff_mem_nhds.1 hx] with v hv
  have : ((extChartAt (𝓡∂ n) x).symm v).val = v := by
    simp only [extChartAt, chartAt_self_eq, OpenPartialHomeomorph.extend,
      OpenPartialHomeomorph.refl_partialEquiv, PartialEquiv.refl_trans]
    exact (𝓡∂ n).right_inv hv
  show K.symm (extChartAt (𝓡 n) (L x.val) (L ((extChartAt (𝓡∂ n) x).symm v).val)) = K.symm (L v)
  rw [this]
  simp [chartAt_self_eq]

/-- A linear map carrying the orientations of the half-space to the standard orientation, read
on the half-space, preserves orientation. -/
theorem isTopologicallyOrientationPreserving_halfSpace
    {o : ManifoldOrientation (𝓡∂ n) (EuclideanHalfSpace n)}
    (L : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (h : ∀ x, PreservesOrientation L.toLinearEquiv.toLinearMap (o.orient x)
      (euclideanOrientation n)) :
    IsTopologicallyOrientationPreserving o (standardOrientation n) (fun x ↦ L x.val) := by
  refine ⟨L.continuous.comp continuous_subtype_val, fun x hx ↦ ⟨L, h x, ?_⟩⟩
  refine isOrientationPreservingAt_iff.2 (HasLocalClass.congr
    (isOrientationPreservingAt_iff.1 (isOrientationPreservingAt_id _)) ?_)
  exact ((eventuallyEq_chartExpression_halfSpace L L hx).trans
    (Eventually.of_forall fun v ↦ L.symm_apply_apply v)).symm

/-- The reflection in the boundary hyperplane does not preserve the orientation of the
half-space. -/
theorem not_isTopologicallyOrientationPreserving_coordReflection :
    ¬ IsTopologicallyOrientationPreserving (ManifoldOrientation.halfSpace n)
      (standardOrientation n) (fun x ↦ coordReflection n x.val) := by
  rintro ⟨-, h⟩
  let x : EuclideanHalfSpace n :=
    ⟨EuclideanSpace.single 0 1, by simp⟩
  have hx : (𝓡∂ n).IsInteriorPoint x := by
    change extChartAt (𝓡∂ n) x x ∈ interior (range (𝓡∂ n))
    rw [show extChartAt (𝓡∂ n) x x = x.val by simp [extChartAt, chartAt_self_eq],
      interior_range_modelWithCornersEuclideanHalfSpace]
    simp [x]
  obtain ⟨L, hL, hdeg⟩ := h x hx
  have hd := (preservesOrientation_self_iff_det_pos _ _).1 hL
  have hdeg' : IsOrientationPreservingAt ((coordReflection n).trans L.symm)
      (extChartAt (𝓡∂ n) x x) :=
    HasLocalClass.congr (isOrientationPreservingAt_iff.1 hdeg)
      (eventuallyEq_chartExpression_halfSpace _ L hx)
  have hK := (isOrientationPreservingAt_linear_iff _ _).1 hdeg'
  have : 0 < LinearMap.det (coordReflection n).toLinearEquiv.toLinearMap := by
    have e : (coordReflection n).toLinearEquiv.toLinearMap =
        L.toLinearEquiv.toLinearMap ∘ₗ ((coordReflection n).trans L.symm).toLinearEquiv.toLinearMap :=
      LinearMap.ext fun v ↦ (L.apply_symm_apply _).symm
    rw [e, LinearMap.det_comp]
    exact mul_pos hd hK
  exact this.not_gt det_coordReflection

end Canon
