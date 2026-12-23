/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Cut.Local
import Canon.Lemmas.Skein.Wall.WallChart
import Canon.Lemmas.Skein.Wall.WallDisc

/-!
# Heights over the wall of a set whose preimage in the cut surface is a tangle

Let `j : S₁ → S` cut the oriented surface `S` along the wall curve `W` (`Skein.IsWallCut`).  A
boundary component of `S₁` over the wall goes onto a connected component of the wall: its image
is closed, because a cut map is closed, and it contains the wall near each of its points,
because the boundary line of a half of a wall chart lifts into the boundary component
(`Skein.IsWallCut.exists_halfDisc_lifts`).  So two points of the wall in one component have
preimages in one boundary component of `S₁`, and a set `B` of `S × ℝ` whose preimage in
`S₁ × ℝ` is a tangle has distinct heights over each connected component of the wall.

## Main results

* `Skein.IsWallCut.image_connectedComponentIn_boundary_eq`: the image of a boundary component
  of the cut surface over the wall is a connected component of the wall.
* `Skein.IsWallCut.eq_of_wall_heights`: if the preimage of `B` in the cut surface is a tangle,
  two different points of `B` over one connected component of the wall have different heights.
-/

open scoped Manifold ContDiff Topology
open Set

namespace Skein

variable {S₁ S : Type*} [TopologicalSpace S₁] [ChartedSpace (EuclideanHalfSpace 2) S₁]
  [IsManifold (𝓡∂ 2) ∞ S₁] [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S]
  {o₁ : Manifold.Orientation (𝓡∂ 2) S₁} {o : Manifold.Orientation (𝓡∂ 2) S}
  {j : S₁ → S} {W : Set S}

/-- **A boundary component of the cut surface over the wall goes onto a component of the
wall.**  If the point `x` of the cut surface lies over the wall, the image of its boundary
component is the connected component of the wall through `j x`. -/
theorem IsWallCut.image_connectedComponentIn_boundary_eq [T2Space S₁] (h : IsWallCut o₁ o j W)
    {x : S₁} (hx : j x ∈ W) :
    j '' connectedComponentIn ((𝓡∂ 2).boundary S₁) x = connectedComponentIn W (j x) := by
  have hj := h.isCutMap
  have hxb : x ∈ (𝓡∂ 2).boundary S₁ := ((hj.mem_wall_iff x).1 hx).1
  have hxD : x ∈ connectedComponentIn ((𝓡∂ 2).boundary S₁) x := mem_connectedComponentIn hxb
  have hDW : j '' connectedComponentIn ((𝓡∂ 2).boundary S₁) x ⊆ W := by
    rcases hj.image_connectedComponentIn_boundary hxb with hw | hb
    · exact hw
    · exact absurd (connectedComponentIn_subset _ _ (hb (mem_image_of_mem j hxD)))
        (Set.disjoint_left.1 hj.disjoint_wall_boundary hx)
  have hpre : IsPreconnected (j '' connectedComponentIn ((𝓡∂ 2).boundary S₁) x) :=
    isPreconnected_connectedComponentIn.image j hj.continuous.continuousOn
  refine Subset.antisymm (hpre.subset_connectedComponentIn (mem_image_of_mem j hxD) hDW) ?_
  have hcl : IsClosed (j '' connectedComponentIn ((𝓡∂ 2).boundary S₁) x) :=
    hj.isClosedMap _
      (Surface.HalfPlanes.isClosed_connectedComponentIn Surface.isClosed_boundary x)
  -- near each of its points the image contains the wall
  have hopen : ∀ y ∈ j '' connectedComponentIn ((𝓡∂ 2).boundary S₁) x, ∃ U : Set S,
      IsOpen U ∧ y ∈ U ∧ W ∩ U ⊆ j '' connectedComponentIn ((𝓡∂ 2).boundary S₁) x := by
    rintro _ ⟨d, hd, rfl⟩
    have hdW : j d ∈ W := hDW (mem_image_of_mem j hd)
    obtain ⟨e, ψ, hψ, hde⟩ := h.isWallCurve.exists_isWallChart (by simp) o (j d) hdW
    obtain ⟨ψ₁, ψ₂, hψ₁, hψ₂, hj₁, hj₂, -, hcov⟩ :=
      h.exists_halfDisc_lifts hψ.isOrientedWallDisc
    refine ⟨e.source, e.open_source, hde, ?_⟩
    -- a half-disc chart which sends a point of its boundary line to `d` sends the whole line
    -- into the boundary component
    have key : ∀ φ : EuclideanHalfSpace 2 → S₁, IsOrientedHalfDisc o₁ φ →
        ∀ b : EuclideanHalfSpace 2, b.1 0 = 0 → d = φ b →
        ∀ b' : EuclideanHalfSpace 2, b'.1 0 = 0 →
          φ b' ∈ connectedComponentIn ((𝓡∂ 2).boundary S₁) x := by
      intro φ hφ b hb hdb b' hb'
      have hline : IsPreconnected (φ '' (𝓡∂ 2).boundary (EuclideanHalfSpace 2)) :=
        (Surface.HalfPlanes.isPreconnected_boundary 2).image φ hφ.1.continuous.continuousOn
      have hsub : φ '' (𝓡∂ 2).boundary (EuclideanHalfSpace 2) ⊆ (𝓡∂ 2).boundary S₁ := by
        rintro _ ⟨c, hc, rfl⟩
        exact (hφ.2.2.2 c).2 ((Surface.HalfPlanes.mem_boundary_iff c).1 hc)
      rw [connectedComponentIn_eq hd, hdb]
      exact hline.subset_connectedComponentIn
        ⟨b, (Surface.HalfPlanes.mem_boundary_iff b).2 hb, rfl⟩ hsub
        ⟨b', (Surface.HalfPlanes.mem_boundary_iff b').2 hb', rfl⟩
    rintro z ⟨hzW, hze⟩
    have hz0 : e z 0 = 0 := (hψ.mem_wall_iff z hze).1 hzW
    have hd0 : e (j d) 0 = 0 := (hψ.mem_wall_iff (j d) hde).1 hdW
    rcases hcov d (e (j d)) (e.left_inv hde).symm with ⟨hd1, hdψ⟩ | ⟨hd2, hdψ⟩
    · refine ⟨ψ₁ ⟨e z, hz0.ge⟩, key ψ₁ hψ₁ _ hd0 hdψ _ hz0, ?_⟩
      rw [hj₁]
      exact e.left_inv hze
    · have hz0' : (-e z) 0 = 0 := by
        change -(e z 0) = 0
        rw [hz0, neg_zero]
      have hd0' : (-e (j d)) 0 = 0 := by
        change -(e (j d) 0) = 0
        rw [hd0, neg_zero]
      refine ⟨ψ₂ ⟨-e z, hz0'.ge⟩, key ψ₂ hψ₂ _ hd0' hdψ _ hz0', ?_⟩
      rw [hj₂]
      change e.symm (- -e z) = z
      rw [neg_neg]
      exact e.left_inv hze
  -- a closed subset of the wall which contains the wall near each of its points contains the
  -- components of the wall that it meets
  choose! U hUo hyU hWU using hopen
  intro c hc
  by_contra hcA
  obtain ⟨z, hzC, hzO, hzA⟩ := isPreconnected_connectedComponentIn
    (⋃ y ∈ j '' connectedComponentIn ((𝓡∂ 2).boundary S₁) x, U y)
    (j '' connectedComponentIn ((𝓡∂ 2).boundary S₁) x)ᶜ (isOpen_biUnion hUo) hcl.isOpen_compl
    (fun z _ => by
      by_cases hzA : z ∈ j '' connectedComponentIn ((𝓡∂ 2).boundary S₁) x
      · exact Or.inl (mem_biUnion hzA (hyU z hzA))
      · exact Or.inr hzA)
    ⟨j x, mem_connectedComponentIn hx,
      mem_biUnion (mem_image_of_mem j hxD) (hyU _ (mem_image_of_mem j hxD))⟩
    ⟨c, hc, hcA⟩
  obtain ⟨y, hyA, hzy⟩ := mem_iUnion₂.1 hzO
  exact hzA (hWU y hyA ⟨connectedComponentIn_subset _ _ hzC, hzy⟩)

/-- **Distinct heights over the wall.**  If the preimage of the set `B` in the cut surface is
swept out by a tangle, two different points of `B` over one connected component of the wall have
different heights: the boundary component of the cut surface through a point over the first
one goes onto the component of the wall, so it has a point over the second one, and the points
of a tangle over one boundary component have distinct heights. -/
theorem IsWallCut.eq_of_wall_heights [T2Space S₁] (h : IsWallCut o₁ o j W) {n₁ m₁ : ℕ}
    {c₁ : Fin n₁ → ℝ × ℝ → S₁ × ℝ} {a₁ : Fin m₁ → ℝ × ℝ → S₁ × ℝ}
    (h₁ : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S₁) c₁ a₁) {B : Set (S × ℝ)}
    (hB : bandSystemSet c₁ a₁ = Prod.map j id ⁻¹' B) :
    ∀ p ∈ B, ∀ q ∈ B, p.1 ∈ W → q.1 ∈ W →
      connectedComponentIn W p.1 = connectedComponentIn W q.1 → p.2 = q.2 → p = q := by
  rintro ⟨y, t⟩ hp ⟨y', t'⟩ hq hyW hy'W hcc (rfl : t = t')
  obtain ⟨x, rfl⟩ := h.isCutMap.surjective y
  have hy' : y' ∈ j '' connectedComponentIn ((𝓡∂ 2).boundary S₁) x := by
    rw [h.image_connectedComponentIn_boundary_eq hyW, hcc]
    exact mem_connectedComponentIn hy'W
  obtain ⟨x', hx', rfl⟩ := hy'
  have hmem : ∀ z ∈ connectedComponentIn ((𝓡∂ 2).boundary S₁) x,
      ((z, t) : S₁ × ℝ) ∈ ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).boundary (S₁ × ℝ) := by
    intro z hz
    rw [ModelWithCorners.boundary_of_boundaryless_right]
    exact ⟨connectedComponentIn_subset _ _ hz, mem_univ _⟩
  have hxD : x ∈ connectedComponentIn ((𝓡∂ 2).boundary S₁) x :=
    mem_connectedComponentIn ((h.isCutMap.mem_wall_iff x).1 hyW).1
  have heq : ((x, t) : S₁ × ℝ) = (x', t) :=
    h₁.2.2.2 (x, t) (by rw [hB]; exact hp) (x', t) (by rw [hB]; exact hq) (hmem x hxD)
      (hmem x' hx') (connectedComponentIn_eq hx') rfl
  have hxx : x = x' := congrArg Prod.fst heq
  rw [hxx]

end Skein
