/-
Marked discs and disjoint unions of marked surfaces.
-/
import Canon.Manifold.PuncturedSurface
import Canon.Manifold.Orientation.Interval
import Canon.Manifold.Orientation.Prod
import Canon.Manifold.Orientation.Sum

/-!
# Marked discs and disjoint unions

The square `[0, 1] × [0, 1]` is a disc with corners.  Every finite set of its points which contains
a boundary point is the set of marked points of a surface, and the disjoint union of two marked
surfaces is marked by the marked points of both.
-/

open scoped Manifold
open Set

namespace Published3.TwoMarkedPoints

/-- A point of the square lies on the boundary when one of its coordinates is an end of the
segment. -/
theorem mem_boundary_square (q : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) :
    q ∈ ((𝓡∂ 1).prod (𝓡∂ 1)).boundary (Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) ↔
      (q.1 = ⊥ ∨ q.1 = ⊤) ∨ q.2 = ⊥ ∨ q.2 = ⊤ := by
  rw [ModelWithCorners.boundary_prod, boundary_Icc]
  exact ⟨fun h => h.elim (fun h => Or.inr h.2) fun h => Or.inl h.1,
    fun h => h.elim (fun h => Or.inr ⟨h, mem_univ _⟩) fun h => Or.inl ⟨mem_univ _, h⟩⟩

/-- The boundary of the square is the union of its four sides, each of which meets the next one; so
it is connected. -/
theorem isPreconnected_boundary_square :
    IsPreconnected (((𝓡∂ 1).prod (𝓡∂ 1)).boundary (Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1)) := by
  have corner (f g : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) (hf : Continuous f)
      (hg : Continuous g) (s t : Icc (0 : ℝ) 1) (h : g t = f s) :
      IsPreconnected (range f ∪ range g) :=
    IsPreconnected.union' ⟨f s, ⟨s, rfl⟩, ⟨t, h⟩⟩ (isPreconnected_range hf) (isPreconnected_range hg)
  have h := IsPreconnected.union' ⟨(⊤, ⊤), Or.inr ⟨⊤, rfl⟩, Or.inl ⟨⊤, rfl⟩⟩
    (corner (fun t => (t, ⊥)) (fun t => (⊤, t)) (by fun_prop) (by fun_prop) ⊤ ⊥ rfl)
    (corner (fun t => (t, ⊤)) (fun t => (⊥, t)) (by fun_prop) (by fun_prop) ⊥ ⊤ rfl)
  convert h using 1
  ext ⟨a, b⟩
  simp only [mem_boundary_square, mem_union, mem_range, Prod.mk.injEq, exists_eq_left,
    exists_eq_right]
  constructor
  · rintro ((rfl | rfl) | rfl | rfl) <;> simp
  · rintro ((⟨t, -, rfl⟩ | ⟨t, rfl, -⟩) | ⟨t, -, rfl⟩ | ⟨t, rfl, -⟩) <;> simp

/-- A finite set of points of the square which contains a boundary point is a set of marked
points. -/
theorem exists_square {P : Finset (Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1)}
    {p : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1} (hp : p ∈ P)
    (hb : p ∈ ((𝓡∂ 1).prod (𝓡∂ 1)).boundary (Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1)) :
    ∃ X : Manifold.PuncturedSurface ((𝓡∂ 1).prod (𝓡∂ 1)) (Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1),
      X.punctures = P :=
  ⟨⟨by simp, (Manifold.Orientation.icc 0 1).prod (Manifold.Orientation.icc 0 1), P, fun _ hx =>
    ⟨p, hp, isPreconnected_boundary_square.subset_connectedComponentIn hx subset_rfl hb⟩⟩, rfl⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S S' : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I 1 S] [CompactSpace S] [T2Space S] [TopologicalSpace S'] [ChartedSpace H S']
  [IsManifold I 1 S'] [CompactSpace S'] [T2Space S']

/-- The disjoint union of two marked surfaces, with the marked points of both. -/
theorem exists_sum (X : Manifold.PuncturedSurface I S) (X' : Manifold.PuncturedSurface I S') :
    ∃ Y : Manifold.PuncturedSurface I (S ⊕ S'),
      Y.punctures = X.punctures.disjSum X'.punctures := by
  refine ⟨⟨X.finrank_eq, X.orientation.sum X'.orientation, X.punctures.disjSum X'.punctures,
    fun x hx => ?_⟩, rfl⟩
  have hb := ModelWithCorners.boundary_disjointUnion (I := I) (M := S) (M' := S')
  rw [hb] at hx ⊢
  rcases hx with ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩
  · obtain ⟨p, hp, hps⟩ := X.exists_mem_connectedComponentIn s hs
    refine ⟨Sum.inl p, Finset.inl_mem_disjSum.2 hp, ?_⟩
    exact (isPreconnected_connectedComponentIn.image _
      continuous_inl.continuousOn).subset_connectedComponentIn
      (mem_image_of_mem _ (mem_connectedComponentIn hs))
      ((image_mono (connectedComponentIn_subset _ _)).trans subset_union_left)
      (mem_image_of_mem _ hps)
  · obtain ⟨p, hp, hps⟩ := X'.exists_mem_connectedComponentIn s hs
    refine ⟨Sum.inr p, Finset.inr_mem_disjSum.2 hp, ?_⟩
    exact (isPreconnected_connectedComponentIn.image _
      continuous_inr.continuousOn).subset_connectedComponentIn
      (mem_image_of_mem _ (mem_connectedComponentIn hs))
      ((image_mono (connectedComponentIn_subset _ _)).trans subset_union_right)
      (mem_image_of_mem _ hps)

end Published3.TwoMarkedPoints
