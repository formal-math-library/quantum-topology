/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Cut.Basic
import Canon.Lemmas.Surface.PuncturedBoundary

/-!
# Heights of a tangle over the boundary components of a cut surface

Let `j : S₁ → S` cut the surface `S` along the wall `W` (`Skein.IsCutMap`).  A boundary component
of `S₁` goes into the wall or into one boundary component of `S`, because its image is connected
and lies in the union of the wall and the boundary, two disjoint closed sets.  So a tangle of
`S × ℝ` whose points over the wall have distinct heights has distinct heights over the image of
every boundary component of `S₁`: this is the condition under which the tangle is cut into a
tangle of `S₁ × ℝ`.

## Main results

* `Skein.IsCutMap.image_connectedComponentIn_boundary`: the image of a boundary component lies
  in the wall or in one boundary component.
* `Skein.IsCutMap.apply_eq_of_mem_connectedComponentIn_boundary`: two points of one boundary
  component of the cut surface under which the tangle has the same height have the same image.
-/

open scoped Manifold ContDiff Topology
open Set

namespace Skein

namespace IsCutMap

variable {S₁ S : Type*} [TopologicalSpace S₁] [ChartedSpace (EuclideanHalfSpace 2) S₁]
  [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] {j : S₁ → S} {W : Set S}

/-- **A boundary component of the cut surface goes into the wall or into one boundary
component.**  The image of a boundary component of `S₁` under a cut map lies in the wall, or in
the boundary component of `S` of the image of any of its points. -/
theorem image_connectedComponentIn_boundary (hj : IsCutMap j W) {x : S₁}
    (hx : x ∈ (𝓡∂ 2).boundary S₁) :
    j '' connectedComponentIn ((𝓡∂ 2).boundary S₁) x ⊆ W ∨
      j '' connectedComponentIn ((𝓡∂ 2).boundary S₁) x ⊆
        connectedComponentIn ((𝓡∂ 2).boundary S) (j x) := by
  set C := connectedComponentIn ((𝓡∂ 2).boundary S₁) x with hC
  have hxC : x ∈ C := mem_connectedComponentIn hx
  have hpre : IsPreconnected (j '' C) :=
    isPreconnected_connectedComponentIn.image j hj.continuous.continuousOn
  have hsub : j '' C ⊆ W ∪ (𝓡∂ 2).boundary S := by
    rintro _ ⟨y, hy, rfl⟩
    exact ((hj.mem_boundary_iff y).1 (connectedComponentIn_subset _ _ hy)).symm
  by_cases hW : (j '' C ∩ W).Nonempty
  · by_cases hb : (j '' C ∩ (𝓡∂ 2).boundary S).Nonempty
    · obtain ⟨y, -, hyW, hyb⟩ := isPreconnected_closed_iff.1 hpre W _ hj.isClosed_wall
        Surface.isClosed_boundary hsub hW hb
      exact absurd hyb (Set.disjoint_left.1 hj.disjoint_wall_boundary hyW)
    · refine Or.inl fun y hy => (hsub hy).resolve_right fun hyb => hb ⟨y, hy, hyb⟩
  · have hsub' : j '' C ⊆ (𝓡∂ 2).boundary S := fun y hy =>
      (hsub hy).resolve_left fun hyW => hW ⟨y, hy, hyW⟩
    exact Or.inr (hpre.subset_connectedComponentIn (mem_image_of_mem j hxC) hsub')

/-- **Distinct heights over the boundary components of the cut surface.**  Let the bands of a
tangle of `S × ℝ` have distinct heights over the wall of the cut map `j : S₁ → S`.  If two
points of one boundary component of `S₁` go to points under the tangle at the same height, they
have the same image. -/
theorem apply_eq_of_mem_connectedComponentIn_boundary (hj : IsCutMap j W) {n m : ℕ}
    {cl : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}
    (h : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S) cl a)
    (hW : ∀ p ∈ bandSystemSet cl a, ∀ q ∈ bandSystemSet cl a, p.1 ∈ W → q.1 ∈ W → p.2 = q.2 →
      p = q) (x x' : S₁) (hx' : x' ∈ connectedComponentIn ((𝓡∂ 2).boundary S₁) x) (t : ℝ)
    (hxt : (j x, t) ∈ bandSystemSet cl a) (hxt' : (j x', t) ∈ bandSystemSet cl a) :
    j x = j x' := by
  have hx : x ∈ (𝓡∂ 2).boundary S₁ := by
    by_contra hx
    rw [connectedComponentIn_eq_empty hx] at hx'
    exact hx'
  have hxC : x ∈ connectedComponentIn ((𝓡∂ 2).boundary S₁) x := mem_connectedComponentIn hx
  rcases hj.image_connectedComponentIn_boundary hx with hsub | hsub
  · exact congrArg Prod.fst (hW _ hxt _ hxt' (hsub (mem_image_of_mem j hxC))
      (hsub (mem_image_of_mem j hx')) rfl)
  · have hmem : ∀ y ∈ connectedComponentIn ((𝓡∂ 2).boundary S₁) x,
        ((j y, t) : S × ℝ) ∈ ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) := by
      intro y hy
      rw [ModelWithCorners.boundary_of_boundaryless_right]
      exact ⟨connectedComponentIn_subset _ _ (hsub (mem_image_of_mem j hy)), mem_univ _⟩
    exact congrArg Prod.fst (h.2.2.2 _ hxt _ hxt' (hmem x hxC) (hmem x' hx')
      (connectedComponentIn_eq (hsub (mem_image_of_mem j hx'))) rfl)

end IsCutMap

end Skein
