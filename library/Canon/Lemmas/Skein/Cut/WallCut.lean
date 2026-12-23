/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Cut.Heights
import Canon.Lemmas.Skein.Cut.Inverse
import Canon.Lemmas.Skein.Wall.Basic

/-!
# The cut of an oriented surface along a wall curve

The map `j : S₁ → S` of oriented surfaces cuts `S` along the wall curve `W` into `S₁` when it is
a cut map with wall `W` that carries the orientation of `S₁` to that of `S`
(`Skein.IsWallCut`).  A surface cut open along an arc, and two surfaces glued along a boundary
edge of each (then `S₁` is their disjoint union), are instances.

## Main definitions

* `Skein.IsWallCut o₁ o j W`: the map `j : S₁ → S` cuts the oriented surface `S` along the wall
  curve `W` into the oriented surface `S₁`.

## Main statements

* `Skein.IsCutMap.exists_section`: off the wall a cut map has a smooth inverse, which respects
  the boundary.
* `Skein.IsCutMap.apply_eq_of_component_heights`: the bands of a tangle whose points over each
  connected component of the wall have distinct heights have distinct heights over the image of
  each boundary component of the cut surface.
-/

open scoped Manifold ContDiff Topology
open Set

namespace Skein

variable {S₁ S : Type*} [TopologicalSpace S₁] [ChartedSpace (EuclideanHalfSpace 2) S₁]
  [IsManifold (𝓡∂ 2) ∞ S₁] [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S]

/-- The map `j : S₁ → S` *cuts the oriented surface `S` along the wall curve `W`* into the
oriented surface `S₁`: it is a cut map with wall `W` (`Skein.IsCutMap`), the wall is a wall curve
of `S` (`Skein.IsWallCurve`), and `j` carries the orientation of `S₁` to that of `S`. -/
structure IsWallCut (o₁ : Manifold.Orientation (𝓡∂ 2) S₁) (o : Manifold.Orientation (𝓡∂ 2) S)
    (j : S₁ → S) (W : Set S) : Prop where
  isCutMap : IsCutMap j W
  isWallCurve : IsWallCurve (𝓡∂ 2) W
  preserves : o₁.Preserves o j

namespace IsCutMap

variable {j : S₁ → S} {W : Set S}

/-- Off the wall a cut map has a smooth inverse, and this inverse sends exactly the boundary
points of `S` to boundary points of the cut surface. -/
theorem exists_section (hj : IsCutMap j W) :
    ∃ g : S → S₁, ContMDiffOn (𝓡∂ 2) (𝓡∂ 2) ∞ g Wᶜ ∧ (∀ x, j x ∉ W → g (j x) = x) ∧
      (∀ y ∉ W, j (g y) = y) ∧ ∀ y ∉ W, (g y ∈ (𝓡∂ 2).boundary S₁ ↔ y ∈ (𝓡∂ 2).boundary S) := by
  obtain ⟨g, hg, hgj⟩ := hj.exists_leftInverse
  have hjg : ∀ y ∉ W, j (g y) = y := by
    intro y hy
    obtain ⟨x, rfl⟩ := hj.surjective y
    rw [hgj x hy]
  refine ⟨g, hg, hgj, hjg, fun y hy => ?_⟩
  rw [hj.mem_boundary_iff, hjg y hy]
  exact ⟨fun h => h.resolve_right hy, Or.inl⟩

omit [IsManifold (𝓡∂ 2) ∞ S₁] [IsManifold (𝓡∂ 2) ∞ S] in
/-- The heights of the bands of a tangle over the boundary components of the cut surface, for a
wall with several components: if two different points of the bands over one connected component
of the wall have different heights, then two points of the bands at the same height over the
image of one boundary component of the cut surface lie over the same point.  (Over the boundary
of `S` this is part of being a tangle.) -/
theorem apply_eq_of_component_heights (hj : IsCutMap j W) {n m : ℕ}
    {cl : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}
    (hp : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S) cl a)
    (hW : ∀ p ∈ bandSystemSet cl a, ∀ q ∈ bandSystemSet cl a, p.1 ∈ W → q.1 ∈ W →
      connectedComponentIn W p.1 = connectedComponentIn W q.1 → p.2 = q.2 → p = q)
    (x x' : S₁) (hx' : x' ∈ connectedComponentIn ((𝓡∂ 2).boundary S₁) x) (t : ℝ)
    (h : (j x, t) ∈ bandSystemSet cl a) (h' : (j x', t) ∈ bandSystemSet cl a) : j x = j x' := by
  have hxb : x ∈ (𝓡∂ 2).boundary S₁ := by
    by_contra hxb
    rw [connectedComponentIn_eq_empty hxb] at hx'
    exact hx'
  have hx : x ∈ connectedComponentIn ((𝓡∂ 2).boundary S₁) x := mem_connectedComponentIn hxb
  have hC : IsPreconnected (j '' connectedComponentIn ((𝓡∂ 2).boundary S₁) x) :=
    isPreconnected_connectedComponentIn.image j hj.continuous.continuousOn
  rcases hj.image_connectedComponentIn_boundary hxb with hw | hb
  · exact congrArg Prod.fst (hW (j x, t) h (j x', t) h' (hw ⟨x, hx, rfl⟩) (hw ⟨x', hx', rfl⟩)
      (connectedComponentIn_eq
        (hC.subset_connectedComponentIn ⟨x, hx, rfl⟩ hw ⟨x', hx', rfl⟩)) rfl)
  · have hbd : ∀ y ∈ connectedComponentIn ((𝓡∂ 2).boundary S₁) x,
        ((j y, t) : S × ℝ) ∈ ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) := by
      intro y hy
      rw [ModelWithCorners.boundary_of_boundaryless_right]
      exact ⟨connectedComponentIn_subset _ _ (hb ⟨y, hy, rfl⟩), mem_univ _⟩
    exact congrArg Prod.fst (hp.2.2.2 (j x, t) h (j x', t) h' (hbd x hx) (hbd x' hx')
      (connectedComponentIn_eq (hb ⟨x', hx', rfl⟩)) rfl)

end IsCutMap

end Skein
