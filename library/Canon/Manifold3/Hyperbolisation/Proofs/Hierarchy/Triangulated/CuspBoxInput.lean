/-
Boxes of the lifted cusp components of a level.
-/
import Canon.Bridge.Proofs.Manifold3.Pattern.CrossedCusp.Box
import Canon.Manifold3.Hyperbolisation.Proofs.Hierarchy.Triangulated.CuspFrontier

/-!
# Boxes of lifted cusp components

A lifted component of the cusp part of a level over a torus does not meet the outer boundary.  One
over an annulus is a strip between two lines of sides along which the deck transformations that keep
it translate by all integers, and one over a rectangle is a rectangle with two opposite edges of
sides.

## Main results

* `Manifold3.Hyperbolisation.IsTowerShape.side_subset_outer`: sides are outer.
* `Manifold3.Hyperbolisation.IsTowerShape.exists_cuspBox`: the boxes.

This file contains auxiliary lemmas only.
-/

noncomputable section

open Set Function Topology TopManifold Canon
open scoped Pointwise Real

namespace Manifold3.Hyperbolisation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {A C L P : Set E}

omit [NormedSpace ℝ E] in
/-- A point of the outer boundary is in the closure of the boundary outside the cusp part. -/
theorem mem_closure_of_mem_outerBoundary {y : A} (hy : (y : E) ∈ outerBoundary A C) :
    y ∈ closure (boundary 3 A \ Subtype.val ⁻¹' C) := by
  rw [closure_subtype, image_sdiff_preimage]
  exact hy

/-- The sides lie in the closure of the boundary outside the cusp part. -/
theorem IsTowerShape.side_subset_outer (h : IsTowerLevel A C L P) (hs : IsTowerShape A C L) :
    (Subtype.val ⁻¹' L : Set A) ⊆ closure (boundary 3 A \ Subtype.val ⁻¹' C) := fun y hy => by
  have hyC : (y : E) ∈ C := h.sides_subset hy
  have hyZ := mem_connectedComponentIn hyC
  refine mem_closure_of_mem_outerBoundary ?_
  rcases hs.cusp_cases _ hyC with ⟨hdis, -⟩ | ⟨e, he⟩ | ⟨e, he⟩
  · exact absurd (.inl hy) (disjoint_left.1 hdis hyZ)
  all_goals
    obtain ⟨z, hz⟩ := e.surjective ⟨_, hyZ⟩
    have hz' : (e z : E) = y := congrArg Subtype.val hz
    rw [← hz']
  · exact (he z).2.2 ((he z).1.1 (by rw [hz']; exact hy))
  · exact (he z).2.2 (.inl ((he z).1.1 (by rw [hz']; exact hy)))

/-- **The boxes**: a lifted cusp component is off the outer boundary or is a rectangle or strip. -/
theorem IsTowerShape.exists_cuspBox (h : IsTowerLevel A C L P) (hs : IsTowerShape A C L)
    {W : Type} [TopologicalSpace W] {p : W → A} (hp : IsUniversalCover p) :
    ∀ w ∈ p ⁻¹' (Subtype.val ⁻¹' C),
      Disjoint (connectedComponentIn (p ⁻¹' (Subtype.val ⁻¹' C)) w)
          (p ⁻¹' closure (boundary 3 A \ Subtype.val ⁻¹' C)) ∨
        Nonempty (Pattern.CuspBox p (connectedComponentIn (p ⁻¹' (Subtype.val ⁻¹' C)) w)
          (Subtype.val ⁻¹' L) (closure (boundary 3 A \ Subtype.val ⁻¹' C))) := by
  intro w hw
  have hout : ∀ y : A, y ∈ closure (boundary 3 A \ Subtype.val ⁻¹' C) ↔
      (y : E) ∈ outerBoundary A C := fun y =>
    ⟨mem_outerBoundary_of_mem_closure, mem_closure_of_mem_outerBoundary⟩
  rcases hs.cusp_cases _ hw with ⟨hdis, -⟩ | ⟨e, he⟩ | ⟨e, he⟩
  · -- a torus
    refine .inl (disjoint_left.2 fun y hy hyO => disjoint_left.1 hdis ?_ (.inr ((hout _).1 hyO)))
    exact (isPreconnected_connectedComponentIn.image (fun z => (p z : E))
      (continuous_subtype_val.comp hp.isCoveringMap.continuous).continuousOn
        ).subset_connectedComponentIn ⟨w, mem_connectedComponentIn hw, rfl⟩
        (image_subset_iff.2 (connectedComponentIn_subset (p ⁻¹' (Subtype.val ⁻¹' C)) w))
        ⟨y, hy, rfl⟩
  · -- an annulus
    obtain ⟨ψ, τ, -, -, hτ, hsurj, hequiv, hψ⟩ := hs.exists_annulus_chart h hp hw e
    have habs : ∀ t : ℝ, |t| = 1 ↔ t = -1 ∨ t = 1 := fun t => by
      rw [abs_eq zero_le_one, or_comm]
    refine .inr ⟨{
      base := univ
      chart := ψ
      shape := .inr ⟨rfl, fun n => ?_, fun c hc => ?_⟩
      mem_side := fun x => by
        show (p (ψ x) : E) ∈ L ↔ _
        rw [hψ, (he _).1, habs]
      mem_outer := fun x => by
        rw [hout, hψ, (he _).2, habs, frontier_univ]
        simp }⟩
    · obtain ⟨c, hc⟩ := hsurj n
      exact ⟨c.1, fun x y hy => hequiv c x y (by simpa [hc] using hy)⟩
    · exact ⟨(τ ⟨c, hc⟩).1, fun x y hy => hequiv ⟨c, hc⟩ x y (by simpa [hτ] using hy)⟩
  · -- a rectangle
    have := h.isManifold.locallyPathConnectedSpace
    have := locallyPathConnectedSpace_of_isLocalHomeomorph hp.isCoveringMap.isLocalHomeomorph
    have hI : Convex ℝ (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := (convex_Icc _ _).prod (convex_Icc _ _)
    have := hI.contractibleSpace ((nonempty_Icc.2 (by norm_num)).prod
      (nonempty_Icc.2 (by norm_num)))
    have := hI.locallyPathConnectedSpace
    obtain ⟨hT, eT, heT⟩ :=
      exists_component_homeomorph (h.cusp_subset.trans (setBoundary_subset A)) hw
    let φ := ((Homeomorph.Set.prod (Icc (-1 : ℝ) 1) (Icc (-1 : ℝ) 1)).trans
      (Homeomorph.prodComm _ _)).trans (e.trans eT)
    obtain ⟨ψ, hψ⟩ := hp.exists_chart hs.injective hw hT (IsCoveringMap.id.homeomorph_comp φ)
      φ.surjective
    have hval : ∀ x : ↥(Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1),
        (p (ψ x) : E) = e (⟨x.1.2, x.2.2⟩, ⟨x.1.1, x.2.1⟩) := fun x => by
      rw [hψ x]
      exact heT _
    refine .inr ⟨{
      base := Icc (-1) 1
      chart := ψ
      shape := .inl rfl
      mem_side := fun x => by
        show (p (ψ x) : E) ∈ L ↔ _
        rw [hval, (he _).1, abs_eq zero_le_one, or_comm]
      mem_outer := fun x => by
        rw [hout, hval, (he _).2, abs_eq zero_le_one, abs_eq zero_le_one,
          frontier_Icc (by norm_num : (-1 : ℝ) ≤ 1), mem_insert_iff, mem_singleton_iff]
        exact or_congr or_comm or_comm }⟩

end Manifold3.Hyperbolisation
