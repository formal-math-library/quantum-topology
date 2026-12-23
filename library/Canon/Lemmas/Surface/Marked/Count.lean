/-
Counting marked points on the boundary and in the interior of a surface.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Convex.Contractible
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Data.Set.Card
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

/-!
# Marked points on the boundary and in the interior

For a manifold with boundary `S`, modelled by `𝓜`, and a finite set `M` of points of `S`, this
file counts the points of `M` on the boundary of `S` and those in its interior, and records two
facts used to recognise the topological type of model surfaces.

* `MarkedModel.ncard_inter_boundary_add_ncard_inter_interior`: the two counts add up to `|M|`.
* `MarkedModel.ncard_inter_boundary_of_subset_boundary` and its companions: the counts when `M`
  lies on the boundary or in the interior, and for a union of a set on the boundary with a set in
  the interior.
* `MarkedModel.ncard_inter_boundary_of_boundaryless`,
  `MarkedModel.ncard_inter_interior_of_boundaryless`: the counts on a manifold without boundary.
* `MarkedModel.forall_exists_mem_connectedComponentIn_iff`: when the boundary is connected,
  every boundary component meets `M` as soon as `M` has a point on the boundary.
* `MarkedModel.not_nonempty_homeomorph_closedBall`: a space that is not simply connected is not
  homeomorphic to the closed unit disc.
-/

open Set Metric

namespace MarkedModel

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (𝓜 : ModelWithCorners ℝ E H) {S : Type*} [TopologicalSpace S] [ChartedSpace H S]

/-- The points of a finite set `M` on the boundary and those in the interior are `|M|` in all. -/
theorem ncard_inter_boundary_add_ncard_inter_interior (M : Finset S) :
    ((M : Set S) ∩ 𝓜.boundary S).ncard + ((M : Set S) ∩ 𝓜.interior S).ncard = M.card := by
  have hfin : ((M : Set S) ∩ 𝓜.boundary S).Finite := M.finite_toSet.inter_of_left _
  have hfin' : ((M : Set S) ∩ 𝓜.interior S).Finite := M.finite_toSet.inter_of_left _
  rw [← Set.ncard_union_eq ?_ hfin hfin', ← Set.inter_union_distrib_left, union_comm,
    𝓜.interior_union_boundary_eq_univ, inter_univ, Set.ncard_coe_finset]
  exact ((𝓜.disjoint_interior_boundary (M := S)).symm.mono inter_subset_right inter_subset_right)

/-- A finite set on the boundary has all its points on the boundary. -/
theorem ncard_inter_boundary_of_subset_boundary {M : Finset S}
    (h : (M : Set S) ⊆ 𝓜.boundary S) : ((M : Set S) ∩ 𝓜.boundary S).ncard = M.card := by
  rw [inter_eq_left.2 h, Set.ncard_coe_finset]

/-- A finite set on the boundary has no point in the interior. -/
theorem ncard_inter_interior_of_subset_boundary {M : Finset S}
    (h : (M : Set S) ⊆ 𝓜.boundary S) : ((M : Set S) ∩ 𝓜.interior S).ncard = 0 := by
  have h1 := ncard_inter_boundary_add_ncard_inter_interior 𝓜 M
  rw [ncard_inter_boundary_of_subset_boundary 𝓜 h] at h1
  omega

/-- A finite set in the interior has all its points in the interior. -/
theorem ncard_inter_interior_of_subset_interior {M : Finset S}
    (h : (M : Set S) ⊆ 𝓜.interior S) : ((M : Set S) ∩ 𝓜.interior S).ncard = M.card := by
  rw [inter_eq_left.2 h, Set.ncard_coe_finset]

/-- A finite set in the interior has no point on the boundary. -/
theorem ncard_inter_boundary_of_subset_interior {M : Finset S}
    (h : (M : Set S) ⊆ 𝓜.interior S) : ((M : Set S) ∩ 𝓜.boundary S).ncard = 0 := by
  have h1 := ncard_inter_boundary_add_ncard_inter_interior 𝓜 M
  rw [ncard_inter_interior_of_subset_interior 𝓜 h] at h1
  omega

/-- The points on the boundary of the union of a finite set `B` on the boundary with a finite
set `P` in the interior are those of `B`. -/
theorem ncard_union_inter_boundary [DecidableEq S] {B P : Finset S}
    (hB : (B : Set S) ⊆ 𝓜.boundary S) (hP : (P : Set S) ⊆ 𝓜.interior S) :
    (((B ∪ P : Finset S) : Set S) ∩ 𝓜.boundary S).ncard = B.card := by
  have e : ((B ∪ P : Finset S) : Set S) ∩ 𝓜.boundary S = B := by
    ext x
    simp only [Finset.coe_union, mem_inter_iff, mem_union, Finset.mem_coe]
    refine ⟨fun h => h.1.resolve_right fun hx => ?_, fun h => ⟨Or.inl h, hB h⟩⟩
    exact (𝓜.disjoint_interior_boundary (M := S)).le_bot ⟨hP hx, h.2⟩
  rw [e, Set.ncard_coe_finset]

/-- The points in the interior of the union of a finite set `B` on the boundary with a finite
set `P` in the interior are those of `P`. -/
theorem ncard_union_inter_interior [DecidableEq S] {B P : Finset S}
    (hB : (B : Set S) ⊆ 𝓜.boundary S) (hP : (P : Set S) ⊆ 𝓜.interior S) :
    (((B ∪ P : Finset S) : Set S) ∩ 𝓜.interior S).ncard = P.card := by
  have e : ((B ∪ P : Finset S) : Set S) ∩ 𝓜.interior S = P := by
    ext x
    simp only [Finset.coe_union, mem_inter_iff, mem_union, Finset.mem_coe]
    refine ⟨fun h => h.1.resolve_left fun hx => ?_, fun h => ⟨Or.inr h, hP h⟩⟩
    exact (𝓜.disjoint_interior_boundary (M := S)).le_bot ⟨h.2, hB hx⟩
  rw [e, Set.ncard_coe_finset]

/-- On a manifold without boundary no point of a finite set lies on the boundary. -/
theorem ncard_inter_boundary_of_boundaryless [BoundarylessManifold 𝓜 S] (M : Finset S) :
    ((M : Set S) ∩ 𝓜.boundary S).ncard = 0 := by
  rw [ModelWithCorners.Boundaryless.boundary_eq_empty, inter_empty, Set.ncard_empty]

/-- On a manifold without boundary every point of a finite set lies in the interior. -/
theorem ncard_inter_interior_of_boundaryless [BoundarylessManifold 𝓜 S] (M : Finset S) :
    ((M : Set S) ∩ 𝓜.interior S).ncard = M.card := by
  rw [𝓜.interior_eq_univ, inter_univ, Set.ncard_coe_finset]

/-- When the boundary is connected, each of its components meets `M` if and only if `M` has a
point on the boundary. -/
theorem forall_exists_mem_connectedComponentIn_iff {M : Finset S}
    (hc : IsPreconnected (𝓜.boundary S)) (hne : (𝓜.boundary S).Nonempty) :
    (∀ x ∈ 𝓜.boundary S, ∃ p ∈ M, p ∈ connectedComponentIn (𝓜.boundary S) x) ↔
      ∃ p ∈ M, p ∈ 𝓜.boundary S := by
  constructor
  · intro h
    obtain ⟨x, hx⟩ := hne
    obtain ⟨p, hp, hpx⟩ := h x hx
    exact ⟨p, hp, connectedComponentIn_subset _ _ hpx⟩
  · rintro ⟨p, hp, hpb⟩ x hx
    exact ⟨p, hp, hc.subset_connectedComponentIn hx subset_rfl hpb⟩

/-- A space that is not simply connected is not homeomorphic to the closed unit disc. -/
theorem not_nonempty_homeomorph_closedBall {X : Type*} [TopologicalSpace X]
    (h : ¬ SimplyConnectedSpace X) : ¬ Nonempty (X ≃ₜ closedBall (0 : ℂ) 1) := by
  rintro ⟨e⟩
  have : ContractibleSpace (closedBall (0 : ℂ) 1) :=
    (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0, mem_closedBall_self zero_le_one⟩
  exact h e.toHomotopyEquiv.simplyConnectedSpace

end MarkedModel
