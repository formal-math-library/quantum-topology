import Canon.Geometry.Manifold.RiemannSurface.Moduli

/-!
# Coordinatised holes on a disjoint union

Coordinatised holes of two Riemann surfaces `X` and `Y` are coordinatised holes of the disjoint
union `X ⊕ Y`: the coordinates are carried along the two inclusions, the holes of `X` first.  For
connected `X`, the connected component of a point of the first summand is that summand.
-/

open Set Topology
open scoped Manifold ContDiff

noncomputable section

namespace BoundaryCoordinates

variable {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [TopologicalSpace Y]
  [ChartedSpace ℂ Y] {n m : ℕ}

/-- A chart of the maximal atlas of `X`, carried to `X ⊕ Y` along the first inclusion, is in the
maximal atlas of the disjoint union. -/
theorem lift_inl_mem_maximalAtlas [IsManifold 𝓘(ℂ) ω X] [IsManifold 𝓘(ℂ) ω Y]
    {e : OpenPartialHomeomorph X ℂ} (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω X) :
    e.lift_openEmbedding (X' := X ⊕ Y) IsOpenEmbedding.inl ∈
      IsManifold.maximalAtlas 𝓘(ℂ) ω (X ⊕ Y) := by
  rw [IsManifold.mem_maximalAtlas_iff]
  intro e' he'
  obtain (⟨f, hf, rfl⟩ | ⟨f, hf, rfl⟩) := ChartedSpace.mem_atlas_sum he'
  · rw [OpenPartialHomeomorph.lift_openEmbedding_trans,
      OpenPartialHomeomorph.lift_openEmbedding_trans]
    exact ⟨IsManifold.compatible_of_mem_maximalAtlas he (IsManifold.subset_maximalAtlas hf),
      IsManifold.compatible_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hf) he⟩
  · constructor <;> apply ContDiffGroupoid.mem_of_source_eq_empty <;> ext x <;>
      exact ⟨fun ⟨hx₁, hx₂⟩ ↦ by simp_all, fun hx ↦ hx.elim⟩

/-- A chart of the maximal atlas of `Y`, carried to `X ⊕ Y` along the second inclusion, is in the
maximal atlas of the disjoint union. -/
theorem lift_inr_mem_maximalAtlas [IsManifold 𝓘(ℂ) ω X] [IsManifold 𝓘(ℂ) ω Y]
    {e : OpenPartialHomeomorph Y ℂ} (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω Y) :
    e.lift_openEmbedding (X' := X ⊕ Y) IsOpenEmbedding.inr ∈
      IsManifold.maximalAtlas 𝓘(ℂ) ω (X ⊕ Y) := by
  rw [IsManifold.mem_maximalAtlas_iff]
  intro e' he'
  obtain (⟨f, hf, rfl⟩ | ⟨f, hf, rfl⟩) := ChartedSpace.mem_atlas_sum he'
  · constructor <;> apply ContDiffGroupoid.mem_of_source_eq_empty <;> ext x <;>
      exact ⟨fun ⟨hx₁, hx₂⟩ ↦ by simp_all, fun hx ↦ hx.elim⟩
  · rw [OpenPartialHomeomorph.lift_openEmbedding_trans,
      OpenPartialHomeomorph.lift_openEmbedding_trans]
    exact ⟨IsManifold.compatible_of_mem_maximalAtlas he (IsManifold.subset_maximalAtlas hf),
      IsManifold.compatible_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hf) he⟩

/-- The holes of `c` on `X` and of `d` on `Y` as holes of the disjoint union `X ⊕ Y`, those of
`c` first. -/
def sum [IsManifold 𝓘(ℂ) ω X] [IsManifold 𝓘(ℂ) ω Y] (c : BoundaryCoordinates X n)
    (d : BoundaryCoordinates Y m) : BoundaryCoordinates (X ⊕ Y) (n + m) where
  point := Fin.addCases (fun i => Sum.inl (c.point i)) fun j => Sum.inr (d.point j)
  coord := Fin.addCases (fun i => (c.coord i).lift_openEmbedding IsOpenEmbedding.inl)
    fun j => (d.coord j).lift_openEmbedding IsOpenEmbedding.inr
  coord_mem i := by
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · rw [Fin.addCases_left]
      exact lift_inl_mem_maximalAtlas (c.coord_mem i)
    · rw [Fin.addCases_right]
      exact lift_inr_mem_maximalAtlas (d.coord_mem j)
  point_mem i := by
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · rw [Fin.addCases_left, Fin.addCases_left]
      exact mem_image_of_mem _ (c.point_mem i)
    · rw [Fin.addCases_right, Fin.addCases_right]
      exact mem_image_of_mem _ (d.point_mem j)
  coord_point i := by
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · rw [Fin.addCases_left, Fin.addCases_left, OpenPartialHomeomorph.lift_openEmbedding_apply]
      exact c.coord_point i
    · rw [Fin.addCases_right, Fin.addCases_right, OpenPartialHomeomorph.lift_openEmbedding_apply]
      exact d.coord_point j
  closedBall_subset i := by
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · rw [Fin.addCases_left]
      exact c.closedBall_subset i
    · rw [Fin.addCases_right]
      exact d.closedBall_subset j
  pairwise_disjoint i j hij := by
    revert hij
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
      refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;> intro hij
    · simp only [Fin.addCases_left, OpenPartialHomeomorph.lift_openEmbedding_symm, image_comp]
      exact (c.pairwise_disjoint fun h => hij (congrArg _ h)).image (u := univ)
        Sum.inl_injective.injOn (subset_univ _) (subset_univ _)
    · simp only [Fin.addCases_left, Fin.addCases_right,
        OpenPartialHomeomorph.lift_openEmbedding_symm, image_comp]
      exact Set.disjoint_left.2 fun x ⟨a, _, ha⟩ ⟨b, _, hb⟩ => Sum.inl_ne_inr (ha.trans hb.symm)
    · simp only [Fin.addCases_left, Fin.addCases_right,
        OpenPartialHomeomorph.lift_openEmbedding_symm, image_comp]
      exact Set.disjoint_left.2 fun x ⟨a, _, ha⟩ ⟨b, _, hb⟩ => Sum.inr_ne_inl (ha.trans hb.symm)
    · simp only [Fin.addCases_right, OpenPartialHomeomorph.lift_openEmbedding_symm, image_comp]
      exact (d.pairwise_disjoint fun h => hij (congrArg _ h)).image (u := univ)
        Sum.inr_injective.injOn (subset_univ _) (subset_univ _)

/-- The first holes of the disjoint union are centred in the first summand. -/
theorem sum_point_castAdd [IsManifold 𝓘(ℂ) ω X] [IsManifold 𝓘(ℂ) ω Y]
    (c : BoundaryCoordinates X n) (d : BoundaryCoordinates Y m) (i : Fin n) :
    (c.sum d).point (Fin.castAdd m i) = Sum.inl (c.point i) := by
  simp [sum]

/-- The last holes of the disjoint union are centred in the second summand. -/
theorem sum_point_natAdd [IsManifold 𝓘(ℂ) ω X] [IsManifold 𝓘(ℂ) ω Y]
    (c : BoundaryCoordinates X n) (d : BoundaryCoordinates Y m) (j : Fin m) :
    (c.sum d).point (Fin.natAdd n j) = Sum.inr (d.point j) := by
  simp [sum]

/-- A hole of the disjoint union is centred in the first summand exactly when it is one of the
first holes. -/
theorem sum_point_mem_range_inl_iff [IsManifold 𝓘(ℂ) ω X] [IsManifold 𝓘(ℂ) ω Y]
    (c : BoundaryCoordinates X n) (d : BoundaryCoordinates Y m) (i : Fin (n + m)) :
    (c.sum d).point i ∈ range (Sum.inl : X → X ⊕ Y) ↔ (i : ℕ) < n := by
  refine Fin.addCases (fun i => ?_) (fun j => ?_) i
  · rw [sum_point_castAdd]
    exact iff_of_true (mem_range_self _) i.2
  · rw [sum_point_natAdd]
    refine iff_of_false (fun ⟨x, hx⟩ => Sum.inl_ne_inr hx) ?_
    simp

end BoundaryCoordinates

/-- In a disjoint union with connected first summand, the connected component of a point of the
first summand is that summand. -/
theorem connectedComponent_inl {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [PreconnectedSpace X] (x : X) :
    connectedComponent (Sum.inl x : X ⊕ Y) = range Sum.inl :=
  Subset.antisymm (isClopen_range_inl.connectedComponent_subset (mem_range_self x))
    ((isPreconnected_range continuous_inl).subset_connectedComponent (mem_range_self x))

/-- In a disjoint union with connected second summand, the connected component of a point of the
second summand is that summand. -/
theorem connectedComponent_inr {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [PreconnectedSpace Y] (y : Y) :
    connectedComponent (Sum.inr y : X ⊕ Y) = range Sum.inr :=
  Subset.antisymm (isClopen_range_inr.connectedComponent_subset (mem_range_self y))
    ((isPreconnected_range continuous_inr).subset_connectedComponent (mem_range_self y))
