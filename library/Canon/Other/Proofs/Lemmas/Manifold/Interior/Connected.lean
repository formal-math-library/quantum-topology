import Canon.Other.Proofs.Lemmas.Manifold.DenseInterior
import Mathlib.Analysis.Normed.Module.Connected

/-!
# The interior of a connected manifold is connected
-/

noncomputable section

open Set Topology Metric

namespace Canon

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]

/-- The interior of a connected manifold with boundary is preconnected. -/
theorem IsTopologicalManifoldWithBoundary.isPreconnected_manifoldInterior [PreconnectedSpace M]
    (h : IsTopologicalManifoldWithBoundary n M) : IsPreconnected (manifoldInterior n M) := by
  intro U V hU hV hcov hUne hVne
  by_contra hne
  rw [not_nonempty_iff_eq_empty] at hne
  set A := manifoldInterior n M ∩ U with hA
  set B := manifoldInterior n M ∩ V with hB
  have hAB : Disjoint A B := disjoint_left.2 fun x ha hb => hne.subset ⟨ha.1, ha.2, hb.2⟩
  have hAo : IsOpen A := isOpen_manifoldInterior.inter hU
  have hBo : IsOpen B := isOpen_manifoldInterior.inter hV
  have hcl : closure A ∪ closure B = univ := by
    rw [← closure_union, hA, hB, ← inter_union_distrib_left, inter_eq_left.2 hcov,
      h.dense_manifoldInterior.closure_eq]
  obtain ⟨x, hxA, hxB⟩ : (closure A ∩ closure B).Nonempty := by
    by_contra h'
    rw [not_nonempty_iff_eq_empty] at h'
    have hc : closure A = (closure B)ᶜ := Subset.antisymm
      (fun y hy hy' => h'.subset ⟨hy, hy'⟩) fun y hy =>
        (hcl.symm.subset (mem_univ y)).resolve_right hy
    have := IsClopen.eq_univ ⟨isClosed_closure, hc ▸ isClosed_closure.isOpen_compl⟩
      (hUne.mono subset_closure)
    obtain ⟨y, hy⟩ := hVne
    exact h'.subset ⟨this.symm.subset (mem_univ y), subset_closure hy⟩
  obtain ⟨e, hxe⟩ := h.exists_chart x
  obtain ⟨O, hO, hOe⟩ := isOpen_induced_iff.1 e.open_target
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hO (e x).val
    (hOe.symm.subset (e.map_source hxe))
  -- the interior part of a half ball about `e x`
  let P : Set (EuclideanSpace ℝ (Fin n)) := ball (e x).val ε ∩ {v | 0 < v 0}
  have hP : IsPreconnected P := ((convex_ball _ _).inter
    (convex_halfSpace_gt (EuclideanSpace.proj (0 : Fin n) : _ →L[ℝ] ℝ).toLinearMap.isLinear
      0)).isPreconnected
  let T : Set (EuclideanHalfSpace n) := Subtype.val ⁻¹' P
  have hT : T ⊆ e.target := fun v hv => hOe.subset (hball hv.1)
  have hTpre : IsPreconnected T := IsInducing.subtypeVal.isPreconnected_image.1 (by
    convert hP using 1
    ext v
    exact ⟨by rintro ⟨w, hw, rfl⟩; exact hw,
      fun hv => ⟨⟨v, (le_of_lt hv.2 : (0 : ℝ) ≤ v 0)⟩, hv, rfl⟩⟩)
  let C := e.symm '' T
  have hC : IsPreconnected C := hTpre.image _ (e.continuousOn_symm.mono hT)
  have hCint : C ⊆ manifoldInterior n M := by
    rintro _ ⟨v, hv, rfl⟩
    refine (OpenPartialHomeomorph.mem_manifoldInterior_iff e (e.map_target (hT hv))).2 ?_
    rw [e.right_inv (hT hv)]
    exact mem_manifoldInterior_of_pos hv.2
  let N : Set M := e.source ∩ e ⁻¹' (Subtype.val ⁻¹' ball (e x).val ε)
  have hN : IsOpen N := e.isOpen_inter_preimage (isOpen_ball.preimage continuous_subtype_val)
  have hxN : x ∈ N := ⟨hxe, mem_ball_self hε⟩
  have meet : ∀ {D : Set M}, IsOpen D → D ⊆ manifoldInterior n M → x ∈ closure D →
      (C ∩ D).Nonempty := fun hD hDi hxD => by
    obtain ⟨y, hyN, hyD⟩ := mem_closure_iff.1 hxD N hN hxN
    refine ⟨y, ⟨e y, ⟨hyN.2, ?_⟩, e.left_inv hyN.1⟩, hyD⟩
    rcases (e y).2.eq_or_lt with h0 | h0
    · exact absurd (hDi hyD) ((OpenPartialHomeomorph.mem_manifoldBoundary_iff e hyN.1).2
        (mem_manifoldBoundary_halfSpace_iff.2 h0.symm))
    · exact h0
  obtain ⟨y, hy, hyA, hyB⟩ := hC A B hAo hBo
    (fun y hy => (hcov (hCint hy)).imp (fun h' => ⟨hCint hy, h'⟩) fun h' => ⟨hCint hy, h'⟩)
    (meet hAo inter_subset_left hxA) (meet hBo inter_subset_left hxB)
  exact disjoint_left.1 hAB hyA hyB

end Canon
