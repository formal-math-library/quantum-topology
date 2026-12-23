/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Surface.EdgeGluingSection
import Canon.Lemmas.Skein.Cut.Basic

/-!
# The projection of an edge gluing is a cut map

Let `pr : S₀ → S` glue the boundary edges `a` and `b` of `S₀`, and let `pr '' a` be the seam.
A point of `S₀` is a boundary point exactly when it goes to the seam or to the boundary of `S`,
and `pr` cuts `S` along the seam in the sense of `Skein.IsCutMap`: the tangles of `S` that cross
the seam vertically and transversally are cut by `pr` into tangles of `S₀`.

## Main results

* `Surface.IsEdgeGluing.isInteriorPoint_apply`: the projection sends interior points to interior
  points.
* `Surface.IsEdgeGluing.mem_boundary_iff`: a point is a boundary point exactly when its image
  lies on the seam or on the boundary.
* `Surface.IsEdgeGluing.isCutMap`: the projection of an edge gluing of surfaces is a cut map
  along the seam.
-/

open scoped Manifold ContDiff Topology
open Set

universe u

namespace Surface.IsEdgeGluing

variable {n : ℕ} [NeZero n] {S₀ : Type u} [TopologicalSpace S₀]
  [ChartedSpace (EuclideanHalfSpace n) S₀] [IsManifold (𝓡∂ n) ∞ S₀] {S : Type*}
  [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace n) S] [IsManifold (𝓡∂ n) ∞ S]
  {o₀ : Manifold.Orientation (𝓡∂ n) S₀} {o : Manifold.Orientation (𝓡∂ n) S} {a b : Set S₀}
  {pr : S₀ → S}

/-- The projection of an edge gluing sends interior points to interior points. -/
theorem isInteriorPoint_apply (h : IsEdgeGluing o₀ o a b pr) {x : S₀}
    (hx : (𝓡∂ n).IsInteriorPoint x) : (𝓡∂ n).IsInteriorPoint (pr x) :=
  (h.contMDiff.mdifferentiableAt (by simp)).isInteriorPoint_of_surjective_mfderiv
    (h.bijective_mfderiv x).2 hx

/-- **Boundary points of the cut surface.**  A point of the surface `S₀` is a boundary point
exactly when the projection of an edge gluing sends it to the seam or to a boundary point of the
glued surface. -/
theorem mem_boundary_iff (h : IsEdgeGluing o₀ o a b pr) (x : S₀) :
    x ∈ (𝓡∂ n).boundary S₀ ↔ pr x ∈ pr '' a ∨ pr x ∈ (𝓡∂ n).boundary S := by
  constructor
  · intro hx
    by_contra hcon
    rw [not_or] at hcon
    obtain ⟨hseam, hbd⟩ := hcon
    have hint : (𝓡∂ n).IsInteriorPoint (pr x) :=
      ((𝓡∂ n).isInteriorPoint_or_isBoundaryPoint (pr x)).resolve_right hbd
    obtain ⟨sa, -, hsa, -, hsm, -, -⟩ := h.exists_sections
    have hxb : x ∉ b := fun hb =>
      hseam (h.image_eq ▸ mem_image_of_mem pr hb)
    have hsx : sa (pr x) = x := h.eq_of_notMem_right (hsa _).2 hxb (hsa _).1
    have hopen : IsOpen (pr '' a)ᶜ := h.isClosed_image.isOpen_compl
    have hsd : MDifferentiableAt (𝓡∂ n) (𝓡∂ n) sa (pr x) :=
      ((hsm (pr x) hseam).contMDiffAt (hopen.mem_nhds hseam)).mdifferentiableAt (by simp)
    have hprd : MDifferentiableAt (𝓡∂ n) (𝓡∂ n) pr (sa (pr x)) :=
      h.contMDiff.mdifferentiableAt (by simp)
    have hcomp : mfderiv (𝓡∂ n) (𝓡∂ n) (pr ∘ sa) (pr x) =
        (mfderiv (𝓡∂ n) (𝓡∂ n) pr (sa (pr x))).comp (mfderiv (𝓡∂ n) (𝓡∂ n) sa (pr x)) :=
      mfderiv_comp (pr x) hprd hsd
    have hid : mfderiv (𝓡∂ n) (𝓡∂ n) (pr ∘ sa) (pr x) =
        ContinuousLinearMap.id ℝ (TangentSpace (𝓡∂ n) (pr x)) := by
      rw [← mfderiv_id]
      exact Filter.EventuallyEq.mfderiv_eq (Filter.Eventually.of_forall fun z => (hsa z).1)
    have hsurj : Function.Surjective (mfderiv (𝓡∂ n) (𝓡∂ n) sa (pr x)) := by
      intro v
      obtain ⟨hinj, -⟩ := h.bijective_mfderiv (sa (pr x))
      refine ⟨mfderiv (𝓡∂ n) (𝓡∂ n) pr (sa (pr x)) v, hinj ?_⟩
      have h1 := congrArg (fun A => A (mfderiv (𝓡∂ n) (𝓡∂ n) pr (sa (pr x)) v)) hcomp
      have h2 := congrArg (fun A => A (mfderiv (𝓡∂ n) (𝓡∂ n) pr (sa (pr x)) v)) hid
      exact h1.symm.trans h2
    have hxint : (𝓡∂ n).IsInteriorPoint (sa (pr x)) :=
      hsd.isInteriorPoint_of_surjective_mfderiv hsurj hint
    rw [hsx] at hxint
    exact ((𝓡∂ n).isInteriorPoint_iff_not_isBoundaryPoint x).1 hxint hx
  · rintro (hseam | hbd)
    · have hx : x ∈ a ∪ b := by
        rw [← h.preimage_image_left]
        exact hseam
      exact hx.elim (fun h1 => h.subset_boundary_left h1) fun h1 =>
        h.symm.subset_boundary_left h1
    · by_contra hnot
      have hint : (𝓡∂ n).IsInteriorPoint x :=
        ((𝓡∂ n).isInteriorPoint_or_isBoundaryPoint x).resolve_right hnot
      exact ((𝓡∂ n).isInteriorPoint_iff_not_isBoundaryPoint (pr x)).1
        (h.isInteriorPoint_apply hint) hbd

end Surface.IsEdgeGluing

/-- **The projection of an edge gluing is a cut map.**  Let `pr : S₀ → S` glue the boundary
edges `a` and `b` of the surface `S₀`.  Then `pr` cuts the surface `S` along the seam `pr '' a`:
it is a closed smooth surjection with bijective differentials, the seam is closed, a point goes
to the seam exactly when it is a boundary point whose image is not one, and two different points
with the same image lie over the seam, on different boundary edges. -/
theorem Surface.IsEdgeGluing.isCutMap {S₀ : Type u} [TopologicalSpace S₀]
    [ChartedSpace (EuclideanHalfSpace 2) S₀] [IsManifold (𝓡∂ 2) ∞ S₀] {S : Type*}
    [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
    {o₀ : Manifold.Orientation (𝓡∂ 2) S₀} {o : Manifold.Orientation (𝓡∂ 2) S} {a b : Set S₀}
    {pr : S₀ → S} (h : Surface.IsEdgeGluing o₀ o a b pr) : Skein.IsCutMap pr (pr '' a) where
  contMDiff := h.contMDiff
  injective_mfderiv x := (h.bijective_mfderiv x).1
  surjective := h.isQuotientMap.surjective
  isClosedMap := h.isClosedMap
  isClosed_wall := h.isClosed_image
  mem_wall_iff x := by
    constructor
    · intro hx
      exact ⟨(h.mem_boundary_iff x).2 (Or.inl hx), fun hb =>
        ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint (pr x)).1 (h.image_subset_interior hx) hb⟩
    · rintro ⟨hx, hb⟩
      exact ((h.mem_boundary_iff x).1 hx).resolve_right hb
  mem_boundary x hx := (h.mem_boundary_iff x).2 (Or.inr hx)
  eq_of_eq x y hxy := by
    rcases h.eq_or_mem_of_eq hxy with h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr (mem_image_of_mem pr h1.1)
    · exact Or.inr (hxy ▸ mem_image_of_mem pr h1.2)
  fibre_le_two x y z hxy hyz := by
    rcases h.eq_or_mem_of_eq hxy with h1 | h1 | h1
    · exact Or.inl h1
    · rcases h.eq_or_mem_of_eq hyz with h2 | h2 | h2
      · exact Or.inr (Or.inl h2)
      · exact absurd h2.1 fun hya => Set.disjoint_left.1 h.disjoint hya h1.2
      · exact Or.inr (Or.inr (h.injOn_left h1.1 h2.2 (hxy.trans hyz)))
    · rcases h.eq_or_mem_of_eq hyz with h2 | h2 | h2
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr (h.symm.injOn_left h1.1 h2.2 (hxy.trans hyz)))
      · exact absurd h2.1 fun hyb => Set.disjoint_left.1 h.disjoint h1.2 hyb
  eq_of_mem_component x y hxy hy := by
    have hd := h.disjoint
    rcases h.eq_or_mem_of_eq hxy with h1 | h1 | h1
    · exact h1
    · exfalso
      obtain ⟨⟨x₀, hx₀, ha⟩, -⟩ := h
      have hxa : a = connectedComponentIn ((𝓡∂ 2).boundary S₀) x := by
        rw [ha]
        exact connectedComponentIn_eq (ha ▸ h1.1)
      exact Set.disjoint_left.1 hd (hxa ▸ hy) h1.2
    · exfalso
      obtain ⟨-, ⟨y₀, hy₀, hb⟩, -⟩ := h
      have hxb : b = connectedComponentIn ((𝓡∂ 2).boundary S₀) x := by
        rw [hb]
        exact connectedComponentIn_eq (hb ▸ h1.1)
      exact Set.disjoint_left.1 hd h1.2 (hxb ▸ hy)
