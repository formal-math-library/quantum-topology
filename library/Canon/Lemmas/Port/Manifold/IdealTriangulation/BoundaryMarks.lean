import Canon.Lemmas.Port.Manifold.IdealTriangulation.Existence.Main
import Canon.Lemmas.Port.Manifold.Surface.BoundaryCircle
import Canon.Lemmas.Port.Manifold.SurfaceGluing.Proper
import Mathlib.Topology.Separation.Connected

/-!
# Marks on the boundary of a marked surface

A marked surface whose components have boundary can be marked on its boundary, three points or
more on each circle off a given finite set, and then it has an ideal triangulation.

## Main results

* `Port.MarkedSurface.exists_boundaryMarks`
-/

noncomputable section

open Set
open scoped Manifold

namespace Port

/-- A marked surface whose components all have boundary can be marked on the boundary, three
times or more on each circle and off a given finite set, and has then an ideal triangulation. -/
theorem MarkedSurface.exists_boundaryMarks (T : MarkedSurface)
    (hb : ∀ x, (connectedComponent x ∩ T.boundary).Nonempty) {Y : Set T.carrier}
    (hY : Y.Finite) :
    ∃ V : Finset T.carrier, (T.withMarked V).BoundaryMarked ∧ Disjoint (V : Set T.carrier) Y ∧
      (∀ x ∈ T.boundary, 3 ≤ ((V : Set T.carrier) ∩ connectedComponentIn T.boundary x).ncard) ∧
      Nonempty (IdealTriangulation (T.withMarked V)) := by
  classical
  have := T.secondCountableTopology_carrier
  have hT : IsTopologicalManifoldWithBoundary 2 T.carrier :=
    isTopologicalManifoldWithBoundary_of_chartedSpace
  have hbd : manifoldBoundary 2 T.carrier = T.boundary := manifoldBoundary_eq_boundary
  obtain ⟨hfin, hcirc⟩ := hT.boundary_circles
  rw [hbd] at hfin hcirc
  have hthree : ∀ C : ConnectedComponents T.boundary, ∃ W : Finset T.carrier,
      (W : Set T.carrier) ⊆ Subtype.val '' (ConnectedComponents.mk ⁻¹' {C}) \ Y ∧ W.card = 3 := by
    intro C
    obtain ⟨z, rfl⟩ := ConnectedComponents.surjective_coe C
    obtain ⟨-, ⟨ψ⟩⟩ := hcirc z
    have : PreconnectedSpace Circle :=
      (show Function.Surjective Circle.exp from
        fun w => ⟨_, Circle.exp_arg w⟩).denseRange.preconnectedSpace
        Circle.exp.continuous
    have : Infinite Circle := infinite_univ_iff.1 (IsPreconnected.infinite_of_nontrivial
      isPreconnected_univ
      ⟨1, trivial, Circle.exp Real.pi, trivial, fun h => by
        have := congrArg (fun w : Circle => (w : ℂ)) h; norm_num at this⟩)
    have : Infinite (connectedComponent z) := ψ.toEquiv.infinite_iff.2 inferInstance
    have hinf : (Subtype.val '' (ConnectedComponents.mk ⁻¹' {ConnectedComponents.mk z})).Infinite :=
      Infinite.image Subtype.val_injective.injOn
        (by rw [connectedComponents_preimage_singleton]; exact infinite_coe_iff.1 this)
    exact (hinf.sdiff hY).exists_subset_card_eq 3
  choose W hW hW3 using hthree
  have := Fintype.ofFinite (ConnectedComponents T.boundary)
  let V : Finset T.carrier := Finset.univ.biUnion W
  have hcompW : ∀ x (hx : x ∈ T.boundary),
      (W (ConnectedComponents.mk ⟨x, hx⟩) : Set T.carrier) ⊆ connectedComponentIn T.boundary x := by
    intro x hx q hq
    obtain ⟨u, hu, rfl⟩ := (hW _ hq).1
    rw [connectedComponentIn_eq_image hx]
    exact ⟨u, ConnectedComponents.coe_eq_coe'.1 hu, rfl⟩
  have hcard : ∀ x ∈ T.boundary,
      3 ≤ ((V : Set T.carrier) ∩ connectedComponentIn T.boundary x).ncard := fun x hx => by
    rw [← hW3 (ConnectedComponents.mk ⟨x, hx⟩), ← Set.ncard_coe_finset]
    refine ncard_le_ncard (fun q hq => ⟨?_, hcompW x hx hq⟩)
      (V.finite_toSet.inter_of_left _)
    exact Finset.mem_biUnion.2 ⟨_, Finset.mem_univ _, hq⟩
  have hmarked : ∀ x ∈ T.boundary, ∃ q ∈ V, q ∈ connectedComponentIn T.boundary x := fun x hx => by
    have h3 := hcard x hx
    obtain ⟨q, hq⟩ := nonempty_of_ncard_ne_zero
      (show ((V : Set T.carrier) ∩ connectedComponentIn T.boundary x).ncard ≠ 0 by omega)
    exact ⟨q, hq.1, hq.2⟩
  refine ⟨V, fun q hq => ?_, disjoint_left.2 fun q hq hqY => ?_, hcard, ?_⟩
  · obtain ⟨C, -, hq⟩ := Finset.mem_biUnion.1 hq
    obtain ⟨u, -, rfl⟩ := (hW C hq).1
    exact u.2
  · obtain ⟨C, -, hq⟩ := Finset.mem_biUnion.1 hq
    exact (hW C hq).2 hqY
  rcases nonempty_idealTriangulation_or_exceptional (T.withMarked V) hmarked (fun x => by
      obtain ⟨y, hyc, hyb⟩ := hb x
      obtain ⟨q, hq, hqy⟩ := hmarked y hyb
      refine ⟨q, hq, connectedComponent_eq hyc ▸ ?_⟩
      exact isPreconnected_connectedComponentIn.subset_connectedComponent
        (mem_connectedComponentIn hyb) hqy) with h | ⟨x, h⟩
  · exact h
  obtain ⟨y, hyc, hyb⟩ := hb x
  rcases h with ⟨-, hi, -⟩ | ⟨-, -, hc⟩
  · exact absurd hyb (disjoint_left.1 (𝓡∂ 2).disjoint_interior_boundary (hi hyc))
  · exfalso
    have h1 : ((V : Set T.carrier) ∩ connectedComponentIn T.boundary y).ncard ≤
        ((V : Set T.carrier) ∩ connectedComponent x).ncard := by
      refine ncard_le_ncard (inter_subset_inter_right _ ?_) (V.finite_toSet.inter_of_left _)
      rw [connectedComponent_eq hyc]
      exact isPreconnected_connectedComponentIn.subset_connectedComponent
        (mem_connectedComponentIn hyb)
    have := hcard y hyb
    exact absurd (show ((V : Set T.carrier) ∩ connectedComponent x).ncard ≤ 2 from hc) (by omega)

end Port
