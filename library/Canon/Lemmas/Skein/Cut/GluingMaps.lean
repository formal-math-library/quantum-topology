/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Manifold.Orientation.Sum
import Canon.Lemmas.Skein.Cut.Basic
import Canon.Lemmas.Skein.StripGluing
import Canon.Lemmas.Surface.IdealRealization.ClosedFaces

/-!
# Gluings of triangulated surfaces cut the glued surface along the glued edge

The quotient map of a self-gluing of a triangulated surface (`Surface.IdealTriangulation.SelfGluing`)
cuts the glued surface along the edge into which the two glued edges are merged, in the sense of
`Skein.IsCutMap`, as soon as it is smooth with injective differentials.  A gluing of two
triangulated surfaces (`Surface.IdealTriangulation.Gluing`) is a self-gluing of their disjoint
union, so its two inclusions, taken together as one map of the disjoint union, cut the glued
surface along the glued edge.

## Main statements

* `Surface.IdealTriangulation.SelfGluing.isClosedMap_map`: the quotient map of a self-gluing is a
  closed map.
* `Surface.IdealTriangulation.SelfGluing.isCutMap`: it is a cut map along the glued edge.
* `Surface.IdealTriangulation.Gluing.selfGluingSum`: a gluing of two triangulated surfaces, as a
  self-gluing of their disjoint union.
* `Surface.IdealTriangulation.Gluing.isCutMap_sumElim`: the two inclusions of a gluing, taken
  together, are a cut map along the glued edge.
-/

open scoped Manifold ContDiff Topology
open Set

universe u v w

namespace Surface

namespace IdealTriangulation

namespace SelfGluing

variable {S₁ S : Type u} [TopologicalSpace S₁] [TopologicalSpace S] {F₁ F : Type v}
  {E₁ E : Type w} {T₁ : IdealTriangulation S₁ F₁ E₁} {T : IdealTriangulation S F E}
  (G : SelfGluing T₁ T)

include G

/-- The quotient map of a self-gluing of a triangulated surface is a closed map. -/
theorem isClosedMap_map : IsClosedMap G.map := by
  intro C hC
  have := T₁.finite_faces
  have h : G.map '' C = ⋃ f : F₁, T.faceMap (G.faceMap f) '' (T₁.faceMap f ⁻¹' C) := by
    ext s
    simp only [mem_image, mem_iUnion, mem_preimage]
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨f, a, rfl⟩ := T₁.exists_faceMap_eq x
      exact ⟨f, a, hx, (G.map_faceMap f a).symm⟩
    · rintro ⟨f, a, ha, rfl⟩
      exact ⟨_, ha, G.map_faceMap f a⟩
  rw [h]
  exact isClosed_iUnion_of_finite fun f =>
    T.isClosedMap_faceMap _ _ (hC.preimage (T₁.continuous_faceMap f))

/-- A point goes to the glued edge exactly when it lies on one of the two glued edges. -/
theorem map_mem_edgeSet_glued_iff {x : S₁} :
    G.map x ∈ T.edgeSet (G.edgeMap G.edge₁) ↔
      x ∈ T₁.edgeSet G.edge₁ ∪ T₁.edgeSet G.edge₂ := by
  constructor
  · intro hx
    rw [← G.image_edgeSet] at hx
    obtain ⟨a, ha, hax⟩ := hx
    rcases G.eq_or_mem_of_map_eq hax with rfl | ⟨-, h⟩ | ⟨-, h⟩
    · exact Or.inl ha
    · exact Or.inr h
    · exact Or.inl h
  · rintro (hx | hx)
    · rw [← G.image_edgeSet]
      exact mem_image_of_mem _ hx
    · rw [G.edgeMap_edge₁, ← G.image_edgeSet]
      exact mem_image_of_mem _ hx

variable [ChartedSpace (EuclideanHalfSpace 2) S₁] [ChartedSpace (EuclideanHalfSpace 2) S]

/-- A point that goes to a boundary point of the glued surface is a boundary point. -/
theorem mem_boundary_of_map_mem_boundary {x : S₁} (hx : G.map x ∈ (𝓡∂ 2).boundary S) :
    x ∈ (𝓡∂ 2).boundary S₁ := by
  obtain ⟨e, he, hxe⟩ := mem_boundary_iff.1 hx
  obtain ⟨a, rfl⟩ := G.edgeMap_surjective e
  obtain ⟨ha, -, -⟩ := (G.isBoundaryEdge_edgeMap_iff a).1 he
  rw [← G.image_edgeSet] at hxe
  obtain ⟨y, hy, hyx⟩ := hxe
  rcases G.eq_or_mem_of_map_eq hyx with rfl | ⟨-, h⟩ | ⟨-, h⟩
  · exact edgeSet_subset_boundary ha hy
  · exact edgeSet_subset_boundary G.isBoundaryEdge₂ h
  · exact edgeSet_subset_boundary G.isBoundaryEdge₁ h

/-- **The quotient map of a self-gluing cuts the glued surface along the glued edge**, if it is
smooth with injective differentials. -/
theorem isCutMap (hsm : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ G.map)
    (hd : ∀ x, Function.Injective (mfderiv (𝓡∂ 2) (𝓡∂ 2) G.map x)) :
    Skein.IsCutMap G.map (T.edgeSet (G.edgeMap G.edge₁)) where
  contMDiff := hsm
  injective_mfderiv := hd
  surjective := G.map_surjective
  isClosedMap := G.isClosedMap_map
  isClosed_wall := by
    rw [← G.image_edgeSet]
    exact G.isClosedMap_map _ (isClosed_edgeSet_of_isBoundaryEdge G.isBoundaryEdge₁)
  mem_wall_iff x := by
    rw [G.map_mem_edgeSet_glued_iff]
    constructor
    · intro hx
      refine ⟨?_, G.map_notMem_boundary hx⟩
      rcases hx with hx | hx
      · exact edgeSet_subset_boundary G.isBoundaryEdge₁ hx
      · exact edgeSet_subset_boundary G.isBoundaryEdge₂ hx
    · rintro ⟨hx, hb⟩
      obtain ⟨e, he, hxe⟩ := mem_boundary_iff.1 hx
      by_cases h₁ : e = G.edge₁
      · exact Or.inl (h₁ ▸ hxe)
      · by_cases h₂ : e = G.edge₂
        · exact Or.inr (h₂ ▸ hxe)
        · exact absurd (G.map_mem_boundary he h₁ h₂ hxe) hb
  mem_boundary x := G.mem_boundary_of_map_mem_boundary
  eq_of_eq x y h := by
    rcases G.eq_or_mem_of_map_eq h with h | ⟨h, -⟩ | ⟨h, -⟩
    · exact Or.inl h
    · exact Or.inr (G.map_mem_edgeSet_glued_iff.2 (Or.inl h))
    · exact Or.inr (G.map_mem_edgeSet_glued_iff.2 (Or.inr h))
  fibre_le_two x y z hxy hyz := by
    have hd := Set.disjoint_left.1 (T₁.edgeSet_disjoint G.edge_ne)
    by_contra hne
    push Not at hne
    obtain ⟨h1, h2, h3⟩ := hne
    rcases G.eq_or_mem_of_map_eq hxy with h | ⟨hx, hy⟩ | ⟨hx, hy⟩
    · exact h1 h
    · rcases G.eq_or_mem_of_map_eq hyz with h | ⟨hy', -⟩ | ⟨-, hz⟩
      · exact h2 h
      · exact hd hy' hy
      · rcases G.eq_or_mem_of_map_eq (hxy.trans hyz) with h | ⟨-, hz'⟩ | ⟨hx', -⟩
        · exact h3 h
        · exact hd hz hz'
        · exact hd hx hx'
    · rcases G.eq_or_mem_of_map_eq hyz with h | ⟨-, hz⟩ | ⟨hy', -⟩
      · exact h2 h
      · rcases G.eq_or_mem_of_map_eq (hxy.trans hyz) with h | ⟨hx', -⟩ | ⟨-, hz'⟩
        · exact h3 h
        · exact hd hx' hx
        · exact hd hz' hz
      · exact hd hy hy'
  eq_of_mem_component x y h hy := by
    have hd := Set.disjoint_left.1 (T₁.edgeSet_disjoint G.edge_ne)
    rcases G.eq_or_mem_of_map_eq h with h | ⟨hx, hy'⟩ | ⟨hx, hy'⟩
    · exact h
    · rw [connectedComponentIn_boundary_eq G.isBoundaryEdge₁ hx] at hy
      exact absurd hy' (hd hy)
    · rw [connectedComponentIn_boundary_eq G.isBoundaryEdge₂ hx] at hy
      exact absurd hy (hd hy')

end SelfGluing

namespace Gluing

variable {S₁ S₂ S : Type u} [TopologicalSpace S₁] [TopologicalSpace S₂] [TopologicalSpace S]
  {F₁ F₂ F : Type v} {E₁ E₂ E : Type w} {T₁ : IdealTriangulation S₁ F₁ E₁}
  {T₂ : IdealTriangulation S₂ F₂ E₂} {T : IdealTriangulation S F E} (G : Gluing T₁ T₂ T)

/-- A gluing of two triangulated surfaces, as a self-gluing of their disjoint union, triangulated
by the faces of both: the two glued edges are the same, and the quotient map is given by the two
inclusions. -/
def selfGluingSum : SelfGluing (T₁.sum T₂) T where
  edge₁ := Sum.inl G.edge₁
  edge₂ := Sum.inr G.edge₂
  faceMap := Sum.elim G.faceMap₁ G.faceMap₂
  edgeMap := Sum.elim G.edgeMap₁ G.edgeMap₂
  map := Sum.elim G.map₁ G.map₂
  edge_ne := Sum.inl_ne_inr
  faceMap_bijective := G.faceMap_bijective
  side_faceMap := by
    rintro (f | f) k
    · exact G.side_faceMap₁ f k
    · exact G.side_faceMap₂ f k
  edgeMap_eq_iff := by
    rintro (a | a) (b | b)
    · simp [G.edgeMap₁_injective.eq_iff]
    · simp [G.edgeMap_eq_iff]
    · rw [Sum.elim_inr, Sum.elim_inl, eq_comm, G.edgeMap_eq_iff]
      simp [and_comm]
    · simp [G.edgeMap₂_injective.eq_iff]
  isBoundaryEdge₁ := (sum_isBoundaryEdge_inl T₁ T₂).2 G.isBoundaryEdge₁
  isBoundaryEdge₂ := (sum_isBoundaryEdge_inr T₁ T₂).2 G.isBoundaryEdge₂
  map_faceMap := by
    rintro (f | f) x
    · exact G.map₁_faceMap f x
    · exact G.map₂_faceMap f x

include G

variable [ChartedSpace (EuclideanHalfSpace 2) S₁] [ChartedSpace (EuclideanHalfSpace 2) S₂]
  [ChartedSpace (EuclideanHalfSpace 2) S]

/-- **The two inclusions of a gluing cut the glued surface along the glued edge**: taken together
as one map of the disjoint union of the two surfaces, they are a cut map, if they are smooth with
injective differentials. -/
theorem isCutMap_sumElim (hsm₁ : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ G.map₁)
    (hsm₂ : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ G.map₂)
    (hd₁ : ∀ x, Function.Injective (mfderiv (𝓡∂ 2) (𝓡∂ 2) G.map₁ x))
    (hd₂ : ∀ x, Function.Injective (mfderiv (𝓡∂ 2) (𝓡∂ 2) G.map₂ x)) :
    Skein.IsCutMap (Sum.elim G.map₁ G.map₂) (T.edgeSet (G.edgeMap₁ G.edge₁)) := by
  refine G.selfGluingSum.isCutMap (hsm₁.sumElim hsm₂) ?_
  rintro (x | x)
  · have h := Manifold.mfderiv_comp_inl (I := 𝓡∂ 2) (I₂ := 𝓡∂ 2) (Sum.elim G.map₁ G.map₂) x
    rw [Sum.elim_comp_inl] at h
    exact h ▸ hd₁ x
  · have h := Manifold.mfderiv_comp_inr (I := 𝓡∂ 2) (I₂ := 𝓡∂ 2) (Sum.elim G.map₁ G.map₂) x
    rw [Sum.elim_comp_inr] at h
    exact h ▸ hd₂ x

end Gluing

end IdealTriangulation

end Surface
