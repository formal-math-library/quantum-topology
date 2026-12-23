/-
Two conditions on a tangent vector that points out of a manifold with boundary.
-/
import Canon.EulerStructure.RelativeVectorField
import Canon.Geometry.Manifold.Bordism.DisjointUnion

/-!
# Vectors that point out of a manifold

A tangent vector `w` at a boundary point can be called outward when the line through the point in
the direction `w` leaves the model at once, or when the opposite ray runs through its interior.  The
second condition implies the first, and for a model that is a half-space the two agree.  At a corner
they do not: a vector that leaves through one wall and runs along the other is outward only in the
first sense.

## Main results

* `SharedLemmasB.OutwardVectors.pointsOutward_of_isOutward`: the implication.
* `SharedLemmasB.OutwardVectors.isOutward_iff_neg`: the agreement for half-spaces.
* `SharedLemmasB.OutwardVectors.isRelativeVectorField_iff`: relative vector fields by the first
  condition.
* `SharedLemmasB.OutwardVectors.exists_pointsOutward_not_isOutward`: the corner.
-/

open Set Filter Topology SmoothEulerStructure
open scoped Manifold

namespace SharedLemmasB.OutwardVectors

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {x : M}

/-- If the opposite ray runs through the interior of the model, the ray itself leaves the model. -/
theorem pointsOutward_of_isOutward (hx : x ∈ I.boundary M) {w : E} (h : IsOutward I x w) :
    PointsOutward I x w := by
  have hp : extChartAt I x x ∉ interior (range I) := (I.isBoundaryPoint_iff.1 hx).2
  filter_upwards [h, self_mem_nhdsWithin] with t ht ht0 hmem
  refine hp (I.convex_range.openSegment_interior_self_subset_interior ht hmem
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩)
  change (1 / 2 : ℝ) • (extChartAt I x x - t • w) + (1 / 2 : ℝ) • (extChartAt I x x + t • w) = _
  module

/-- **For half-spaces the two conditions agree.**  If the model is the half-space on which a
linear form `ℓ` is not negative, a vector at a boundary point is outward in either sense exactly
when `ℓ` is negative on it. -/
theorem isOutward_iff_neg {ℓ : E →L[ℝ] ℝ} (hI : range I = {y | 0 ≤ ℓ y})
    (hx : x ∈ I.boundary M) (w : E) :
    (IsOutward I x w ↔ ℓ w < 0) ∧ (PointsOutward I x w ↔ ℓ w < 0) := by
  have hp : ℓ (extChartAt I x x) = 0 := by
    have h0 : 0 ≤ ℓ (extChartAt I x x) := by
      have := extChartAt_target_subset_range (I := I) x (mem_extChartAt_target (I := I) x)
      rwa [hI] at this
    refine le_antisymm (not_lt.1 fun h => (I.isBoundaryPoint_iff.1 hx).2 ?_) h0
    rw [hI]
    exact interior_mono (fun y (hy : 0 < ℓ y) => hy.le)
      ((isOpen_lt continuous_const ℓ.continuous).interior_eq.symm ▸ h)
  have h1 : ℓ w < 0 → IsOutward I x w := fun h => by
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [hI]
    refine interior_mono (fun y (hy : 0 < ℓ y) => hy.le)
      ((isOpen_lt continuous_const ℓ.continuous).interior_eq.symm ▸ ?_)
    show 0 < ℓ (extChartAt I x x - t • w)
    rw [map_sub, map_smul, hp, zero_sub, smul_eq_mul]
    nlinarith [mem_Ioi.1 ht]
  have h2 : PointsOutward I x w → ℓ w < 0 := fun h => by
    obtain ⟨t, ht, ht0⟩ := (h.and self_mem_nhdsWithin).exists
    rw [hI] at ht
    have : ¬ 0 ≤ ℓ (extChartAt I x x + t • w) := ht
    rw [map_add, map_smul, hp, zero_add, smul_eq_mul, not_le] at this
    exact (pos_iff_neg_of_mul_neg this).1 ht0
  exact ⟨⟨fun h => h2 (pointsOutward_of_isOutward hx h), h1⟩,
    ⟨h2, fun h => pointsOutward_of_isOutward hx (h1 h)⟩⟩

/-- The half-space of the standard model. -/
theorem range_halfSpace (n : ℕ) [NeZero n] :
    range (𝓡∂ n) = {y | 0 ≤ (EuclideanSpace.proj (0 : Fin n) : _ →L[ℝ] ℝ) y} :=
  range_modelWithCornersEuclideanHalfSpace n

/-- The half-space of the model of bordisms, the product of a Euclidean space with a half-line. -/
theorem range_prod_halfLine (n : ℕ) :
    range ((𝓡 n).prod (𝓡∂ 1)) = {y | 0 ≤ ((EuclideanSpace.proj (0 : Fin 1) : _ →L[ℝ] ℝ).comp
      (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin 1)))) y} := by
  rw [ModelWithCorners.range_prod, range_halfSpace, (𝓡 n).range_eq_univ, univ_prod]
  rfl

/-- **Relative vector fields** by the first condition: on a manifold modelled on a half-space the
field has to leave the manifold at its boundary. -/
theorem isRelativeVectorField_iff [IsManifold I 1 M] {ℓ : E →L[ℝ] ℝ}
    (hI : range I = {y | 0 ≤ ℓ y}) (u : ∀ x : M, TangentSpace I x) :
    IsRelativeVectorField I u ↔ Continuous (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧
      (∀ x, u x ≠ 0) ∧ ∀ x ∈ I.boundary M, PointsOutward I x (u x) :=
  and_congr_right fun _ => and_congr_right fun _ => forall₂_congr fun x hx =>
    (isOutward_iff_neg hI hx (u x)).1.trans (isOutward_iff_neg hI hx (u x)).2.symm

/-- **At a corner the two conditions differ**: in the quadrant the vector `(-1, 1)` at the corner
leaves through one wall, but the opposite ray does not enter the quadrant. -/
theorem exists_pointsOutward_not_isOutward :
    ∃ (x : ModelProd (EuclideanHalfSpace 1) (EuclideanHalfSpace 1))
      (w : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)),
      x ∈ ((𝓡∂ 1).prod (𝓡∂ 1)).boundary _ ∧ PointsOutward ((𝓡∂ 1).prod (𝓡∂ 1)) x w ∧
        ¬ IsOutward ((𝓡∂ 1).prod (𝓡∂ 1)) x w := by
  have hr : range ((𝓡∂ 1).prod (𝓡∂ 1)) = {y | 0 ≤ y.1 0 ∧ 0 ≤ y.2 0} := by
    rw [ModelWithCorners.range_prod, range_halfSpace]
    rfl
  let x : ModelProd (EuclideanHalfSpace 1) (EuclideanHalfSpace 1) := (0, 0)
  let w : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) :=
    (-EuclideanSpace.single 0 1, EuclideanSpace.single 0 1)
  have hx : extChartAt ((𝓡∂ 1).prod (𝓡∂ 1)) x x = 0 := rfl
  have hout : PointsOutward ((𝓡∂ 1).prod (𝓡∂ 1)) x w := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [hr, hx, zero_add]
    intro h
    have h1 : 0 ≤ t * -1 := by simpa [w] using h.1
    linarith [mem_Ioi.1 ht]
  refine ⟨x, w, ?_, hout, fun h => ?_⟩
  · refine ModelWithCorners.isBoundaryPoint_iff.2 ⟨subset_closure (mem_range_self _), fun h => ?_⟩
    have hc : Tendsto (fun t : ℝ => extChartAt ((𝓡∂ 1).prod (𝓡∂ 1)) x x + t • w) (𝓝[>] 0)
        (𝓝 (extChartAt ((𝓡∂ 1).prod (𝓡∂ 1)) x x)) :=
      (Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left nhdsWithin_le_nhds
    obtain ⟨t, h1, h2⟩ := (hout.and (hc.eventually (mem_interior_iff_mem_nhds.1 h))).exists
    exact h1 h2
  · obtain ⟨t, h, ht⟩ := (h.and self_mem_nhdsWithin).exists
    have h2 := interior_subset h
    rw [hr, hx, zero_sub] at h2
    have h3 : 0 ≤ -(t * 1) := by simpa [w] using h2.2
    linarith [show 0 < t from ht]

end SharedLemmasB.OutwardVectors
