/-
The boundary plane of the half-space of dimension three: connectedness, and the boundary of two
disjoint copies of the half-space.
-/
import Canon.Lemmas.Manifold3.BoundaryTori
import Mathlib.Analysis.Convex.PathConnected

/-!
# The boundary plane of the half-space

Raw facts about the boundary `x₀ = 0` of the half-space `ℝ³₊`, used for the boundary components of
3-manifolds.

* `Manifold3.isPathConnected_boundary_halfSpace`, `Manifold3.isClosed_boundary_halfSpace`,
  `Manifold3.connectedComponentIn_boundary_halfSpace`: the boundary plane is path-connected and
  closed, and is its own connected component.
* `Manifold3.planeProj`: the projection `(x₀, x₁, x₂) ↦ (0, x₁, x₂)` of the half-space onto its
  boundary plane, which is continuous and onto and is not injective.
* `Manifold3.connectedComponentIn_boundary_sum_inl`,
  `Manifold3.connectedComponentIn_boundary_sum_inr`, `Manifold3.mem_range_inl_of_path`: in the
  disjoint union of two half-spaces, the connected component of the boundary through a point of
  one of the two boundary planes is that plane, and a path that starts in the first copy ends
  in it.
-/

open Set Topology
open scoped Manifold

namespace Manifold3

/-- The boundary plane of the half-space of dimension three is path-connected. -/
theorem isPathConnected_boundary_halfSpace :
    IsPathConnected ((𝓡∂ 3).boundary (EuclideanHalfSpace 3)) := by
  rw [boundary_euclideanHalfSpace_three]
  have hc : Convex ℝ {y : EuclideanSpace ℝ (Fin 3) | y 0 = 0} := by
    intro x hx y hy a b _ _ _
    simp only [mem_ofPred_eq] at hx hy ⊢
    simp [hx, hy]
  have hsub : {y : EuclideanSpace ℝ (Fin 3) | y 0 = 0} ⊆
      {y : EuclideanSpace ℝ (Fin 3) | 0 ≤ y 0} := fun y hy ↦ by
    simp only [mem_ofPred_eq] at hy ⊢
    rw [hy]
  exact (hc.isPathConnected ⟨0, by simp⟩).preimage_coe hsub

/-- The boundary plane of the half-space of dimension three is closed. -/
theorem isClosed_boundary_halfSpace :
    IsClosed ((𝓡∂ 3).boundary (EuclideanHalfSpace 3)) := by
  rw [boundary_euclideanHalfSpace_three]
  exact isClosed_eq ((EuclideanSpace.proj (0 : Fin 3)).continuous.comp continuous_subtype_val)
    continuous_const

/-- The boundary plane of the half-space is the connected component of each of its points in
the boundary. -/
theorem connectedComponentIn_boundary_halfSpace {x : EuclideanHalfSpace 3}
    (hx : x ∈ (𝓡∂ 3).boundary (EuclideanHalfSpace 3)) :
    connectedComponentIn ((𝓡∂ 3).boundary (EuclideanHalfSpace 3)) x =
      (𝓡∂ 3).boundary (EuclideanHalfSpace 3) :=
  isPathConnected_boundary_halfSpace.isConnected.isPreconnected.connectedComponentIn hx

/-- The projection `(x₀, x₁, x₂) ↦ (0, x₁, x₂)` of the half-space onto its boundary plane. -/
noncomputable def planeProj (x : EuclideanHalfSpace 3) : EuclideanHalfSpace 3 :=
  planePoint (x.val 1) (x.val 2)

/-- The projection of the half-space onto its boundary plane is continuous. -/
theorem continuous_planeProj : Continuous planeProj := by
  refine Continuous.subtype_mk ?_ _
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
  have h1 : Continuous fun x : EuclideanHalfSpace 3 ↦ x.val 1 :=
    (EuclideanSpace.proj (1 : Fin 3)).continuous.comp continuous_subtype_val
  have h2 : Continuous fun x : EuclideanHalfSpace 3 ↦ x.val 2 :=
    (EuclideanSpace.proj (2 : Fin 3)).continuous.comp continuous_subtype_val
  fin_cases i
  · exact continuous_const
  · exact h1
  · exact h2

/-- The projection of the half-space onto its boundary plane fixes the points of the plane. -/
theorem planeProj_of_mem {x : EuclideanHalfSpace 3}
    (hx : x ∈ (𝓡∂ 3).boundary (EuclideanHalfSpace 3)) : planeProj x = x := by
  rw [boundary_euclideanHalfSpace_three] at hx
  apply Subtype.ext
  ext i
  fin_cases i
  · exact hx.symm
  · rfl
  · rfl

/-- The projection of the half-space onto its boundary plane has the plane as its image. -/
theorem range_planeProj : range planeProj = (𝓡∂ 3).boundary (EuclideanHalfSpace 3) :=
  Subset.antisymm (range_subset_iff.2 fun _ ↦ planePoint_mem_boundary _ _)
    fun x hx ↦ ⟨x, planeProj_of_mem hx⟩

/-- The projection of the half-space onto its boundary plane is not injective: the points
`(0, 0, 0)` and `(1, 0, 0)` have the same image. -/
theorem not_injective_planeProj : ¬ Function.Injective planeProj := by
  intro h
  have h1 : planeProj ⟨!₂[0, 0, 0], by simp⟩ = planeProj ⟨!₂[1, 0, 0], by simp⟩ := by
    simp [planeProj]
  have h2 := congrArg (fun x : EuclideanHalfSpace 3 ↦ x.val 0) (h h1)
  simp at h2

/-- The boundary of the disjoint union of two half-spaces is the union of the two boundary
planes. -/
theorem boundary_sum_halfSpace :
    (𝓡∂ 3).boundary (EuclideanHalfSpace 3 ⊕ EuclideanHalfSpace 3) =
      Sum.inl '' (𝓡∂ 3).boundary (EuclideanHalfSpace 3) ∪
        Sum.inr '' (𝓡∂ 3).boundary (EuclideanHalfSpace 3) :=
  ModelWithCorners.boundary_disjointUnion

/-- A path in a disjoint union that starts in the first summand ends in it. -/
theorem mem_range_inl_of_path {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {a : X}
    {p : X ⊕ Y} (γ : Path (Sum.inl a : X ⊕ Y) p) : p ∈ range (Sum.inl : X → X ⊕ Y) :=
  (isPreconnected_range γ.continuous).subset_isClopen isClopen_range_inl
    ⟨Sum.inl a, ⟨0, γ.source⟩, mem_range_self a⟩ ⟨1, γ.target⟩

/-- In the disjoint union of two half-spaces, the connected component of the boundary through a
point of the first boundary plane is that plane. -/
theorem connectedComponentIn_boundary_sum_inl {x : EuclideanHalfSpace 3}
    (hx : x ∈ (𝓡∂ 3).boundary (EuclideanHalfSpace 3)) :
    connectedComponentIn ((𝓡∂ 3).boundary (EuclideanHalfSpace 3 ⊕ EuclideanHalfSpace 3))
      (Sum.inl x) = Sum.inl '' (𝓡∂ 3).boundary (EuclideanHalfSpace 3) := by
  have hmem : (Sum.inl x : EuclideanHalfSpace 3 ⊕ EuclideanHalfSpace 3) ∈
      (𝓡∂ 3).boundary (EuclideanHalfSpace 3 ⊕ EuclideanHalfSpace 3) := by
    rw [boundary_sum_halfSpace]
    exact Or.inl (mem_image_of_mem _ hx)
  refine Subset.antisymm ?_ ?_
  · intro y hy
    have h1 : y ∈ range (Sum.inl : EuclideanHalfSpace 3 → _) :=
      isPreconnected_connectedComponentIn.subset_isClopen isClopen_range_inl
        ⟨Sum.inl x, mem_connectedComponentIn hmem, mem_range_self x⟩ hy
    have h2 := connectedComponentIn_subset _ _ hy
    rw [boundary_sum_halfSpace] at h2
    obtain ⟨z, rfl⟩ := h1
    rcases h2 with ⟨w, hw, hwz⟩ | ⟨w, -, hwz⟩
    · exact ⟨w, hw, hwz⟩
    · exact absurd hwz (by simp)
  · refine (isPathConnected_boundary_halfSpace.isConnected.isPreconnected.image _
      continuous_inl.continuousOn).subset_connectedComponentIn (mem_image_of_mem _ hx) ?_
    rw [boundary_sum_halfSpace]
    exact subset_union_left

/-- In the disjoint union of two half-spaces, the connected component of the boundary through a
point of the second boundary plane is that plane. -/
theorem connectedComponentIn_boundary_sum_inr {x : EuclideanHalfSpace 3}
    (hx : x ∈ (𝓡∂ 3).boundary (EuclideanHalfSpace 3)) :
    connectedComponentIn ((𝓡∂ 3).boundary (EuclideanHalfSpace 3 ⊕ EuclideanHalfSpace 3))
      (Sum.inr x) = Sum.inr '' (𝓡∂ 3).boundary (EuclideanHalfSpace 3) := by
  have hmem : (Sum.inr x : EuclideanHalfSpace 3 ⊕ EuclideanHalfSpace 3) ∈
      (𝓡∂ 3).boundary (EuclideanHalfSpace 3 ⊕ EuclideanHalfSpace 3) := by
    rw [boundary_sum_halfSpace]
    exact Or.inr (mem_image_of_mem _ hx)
  refine Subset.antisymm ?_ ?_
  · intro y hy
    have h1 : y ∈ range (Sum.inr : EuclideanHalfSpace 3 → _) :=
      isPreconnected_connectedComponentIn.subset_isClopen isClopen_range_inr
        ⟨Sum.inr x, mem_connectedComponentIn hmem, mem_range_self x⟩ hy
    have h2 := connectedComponentIn_subset _ _ hy
    rw [boundary_sum_halfSpace] at h2
    obtain ⟨z, rfl⟩ := h1
    rcases h2 with ⟨w, -, hwz⟩ | ⟨w, hw, hwz⟩
    · exact absurd hwz (by simp)
    · exact ⟨w, hw, hwz⟩
  · refine (isPathConnected_boundary_halfSpace.isConnected.isPreconnected.image _
      continuous_inr.continuousOn).subset_connectedComponentIn (mem_image_of_mem _ hx) ?_
    rw [boundary_sum_halfSpace]
    exact subset_union_right

end Manifold3
