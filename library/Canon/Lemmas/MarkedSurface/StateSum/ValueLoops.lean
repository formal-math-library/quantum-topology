/-
Loop removals between curve diagrams: the loop is flat, two removals commute, monogons survive.
-/
import Canon.Lemmas.MarkedSurface.StateSum.Reduction
import Canon.Lemmas.MarkedSurface.DiskBoundary
import Canon.Lemmas.MarkedSurface.Parallel.Irreducible

/-!
# Loop removals between curve diagrams

Let `K` and `K'` be curve diagrams on a Hausdorff space and let `K` be `K'` together with a loop
that bounds a disc which misses `K'` (`MarkedSurface.IsLoopRemoval`).  The loop is then the set
`K \ K'`; it is closed, and so is `K'`, so the loop is a part of `K` that is closed and open in
`K`, and it is connected.  Three consequences are used for the uniqueness of the value of a
diagram under the reductions of the skein algebra.

## Main results

* `MarkedSurface.IsLoopRemoval.exists_isDisk_planarAt`: the loop is `K \ K'`, and it is a line in
  a planar chart at each of its points (the boundary circle of a disc is no cross).
* `MarkedSurface.IsLoopRemoval.eq_or_exists_commute`: two loop removals from one diagram remove
  the same loop, or the two loops are disjoint and each is removed from what the other leaves.
* `MarkedSurface.IsLoopRemoval.hasMonogon`: a monogon of a diagram is a monogon of what is left
  after a loop is removed, since its circle passes through a marked point and the loop does not.
-/

open Set

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S] {M : Set S}

omit [TopologicalSpace S] in
/-- What is left when a loop is removed from a diagram does not meet the loop: the loop is the
diagram without what is left. -/
private theorem union_diff_eq_of_inter_eq_empty {B C K' : Set S} (hCB : C ⊆ B)
    (hBK' : B ∩ K' = ∅) : (K' ∪ C) \ K' = C := by
  ext x
  refine ⟨fun hx => hx.1.resolve_left hx.2, fun hx => ⟨Or.inr hx, fun hxK' => ?_⟩⟩
  have hmem : x ∈ B ∩ K' := ⟨hCB hx, hxK'⟩
  rw [hBK'] at hmem
  exact hmem

/-- A preconnected set which lies on the union of two disjoint closed sets and meets the second
lies in the second. -/
private theorem subset_right_of_isPreconnected {s u v : Set S} (hs : IsPreconnected s)
    (hu : IsClosed u) (hv : IsClosed v) (hsub : s ⊆ u ∪ v) (huv : u ∩ v = ∅)
    (hsv : (s ∩ v).Nonempty) : s ⊆ v := by
  rcases (isPreconnected_iff_subset_of_disjoint_closed.1 hs) u v hu hv hsub
    (by rw [huv, inter_empty]) with h | h
  · obtain ⟨x, hxs, hxv⟩ := hsv
    have hmem : x ∈ u ∩ v := ⟨h hxs, hxv⟩
    rw [huv] at hmem
    exact hmem.elim
  · exact h

variable [T2Space S]

/-- **S1-FLAT**.  The loop of a loop removal between curve diagrams is `K \ K'`, and it is a line
in a planar chart at each of its points: near the point the diagram `K` is the loop, the loop
carries no marked point, and the boundary circle of a disc is no cross. -/
theorem IsLoopRemoval.exists_isDisk_planarAt {K K' P : Set S}
    (hK : IsCurveDiagram M K) (hK' : IsCurveDiagram M K') (h : IsLoopRemoval M K K' P) :
    ∃ B : Set S, IsDisk B (K \ K') ∧ B ∩ K' = ∅ ∧ B ∩ M = P ∧ P ∩ (K \ K') = ∅ ∧
      ∀ x ∈ K \ K', PlanarAt (K \ K') x {z | z.im = 0} := by
  obtain ⟨B, C, hD, rfl, hBK', hBM, hPC⟩ := h
  have hCB : C ⊆ B := hD.boundary_subset
  rw [union_diff_eq_of_inter_eq_empty hCB hBK']
  refine ⟨B, hD, hBK', hBM, hPC, fun x hx => ?_⟩
  have hxM : x ∉ M := fun hxM => by
    have hmem : x ∈ P ∩ C := ⟨hBM ▸ ⟨hCB hx, hxM⟩, hx⟩
    rw [hPC] at hmem
    exact hmem
  have hxK' : x ∈ K'ᶜ := fun hxK' => by
    have hmem : x ∈ B ∩ K' := ⟨hCB hx, hxK'⟩
    rw [hBK'] at hmem
    exact hmem
  have hU : IsOpen K'ᶜ := hK'.isCompact.isClosed.isOpen_compl
  have hKC : (K' ∪ C) ∩ K'ᶜ = C ∩ K'ᶜ := by
    ext y
    simp only [mem_inter_iff, mem_union, mem_compl_iff]
    tauto
  rcases hK.unmarked x (Or.inr hx) hxM with hl | hc
  · exact hl.of_inter_eq hU hxK' hKC
  · exact (hD.not_planarAt_cross x (hc.of_inter_eq hU hxK' hKC)).elim

/-- **S1-LL**.  Two loop removals from one diagram remove the same loop, or they commute: the
two loops are disjoint, and each of them is removed, with its disc, from what the other removal
leaves, with the common result `K₁ ∩ K₂`.  The two discs need not be disjoint. -/
theorem IsLoopRemoval.eq_or_exists_commute {K K₁ K₂ P₁ P₂ : Set S}
    (hK₁ : IsCurveDiagram M K₁) (hK₂ : IsCurveDiagram M K₂)
    (h₁ : IsLoopRemoval M K K₁ P₁) (h₂ : IsLoopRemoval M K K₂ P₂) :
    K₁ = K₂ ∨ ∃ K₁₂ : Set S, IsCurveDiagram M K₁₂ ∧ IsLoopRemoval M K₁ K₁₂ P₂ ∧
      IsLoopRemoval M K₂ K₁₂ P₁ := by
  obtain ⟨B₁, C₁, hD₁, hKe₁, hBK₁, hBM₁, hPC₁⟩ := h₁
  obtain ⟨B₂, C₂, hD₂, hKe₂, hBK₂, hBM₂, hPC₂⟩ := h₂
  have hCB₁ : C₁ ⊆ B₁ := hD₁.boundary_subset
  have hCB₂ : C₂ ⊆ B₂ := hD₂.boundary_subset
  have hcl₁ : IsClosed K₁ := hK₁.isCompact.isClosed
  have hcl₂ : IsClosed K₂ := hK₂.isCompact.isClosed
  have hCcl₁ : IsClosed C₁ := hD₁.isCompact_circle.isClosed
  have hCcl₂ : IsClosed C₂ := hD₂.isCompact_circle.isClosed
  have hKC₁ : K₁ ∩ C₁ = ∅ := by
    rw [← subset_empty_iff, ← hBK₁, inter_comm]
    exact inter_subset_inter_left _ hCB₁
  have hKC₂ : K₂ ∩ C₂ = ∅ := by
    rw [← subset_empty_iff, ← hBK₂, inter_comm]
    exact inter_subset_inter_left _ hCB₂
  have hsub₁ : C₁ ⊆ K₂ ∪ C₂ := hKe₂ ▸ hKe₁ ▸ subset_union_right
  have hsub₂ : C₂ ⊆ K₁ ∪ C₁ := hKe₁ ▸ hKe₂ ▸ subset_union_right
  by_cases hmeet : (C₁ ∩ C₂).Nonempty
  · -- the loops meet: they are one loop
    left
    have h12 : C₁ ⊆ C₂ :=
      subset_right_of_isPreconnected hD₁.isPreconnected_circle hcl₂ hCcl₂ hsub₁ hKC₂ hmeet
    have h21 : C₂ ⊆ C₁ :=
      subset_right_of_isPreconnected hD₂.isPreconnected_circle hcl₁ hCcl₁ hsub₂ hKC₁
        (by rwa [inter_comm])
    have hC : C₁ = C₂ := h12.antisymm h21
    have e₁ : K₁ = K \ C₁ := by
      rw [hKe₁, union_sdiff_right, (disjoint_iff_inter_eq_empty.2 hKC₁).sdiff_eq_left]
    have e₂ : K₂ = K \ C₂ := by
      rw [hKe₂, union_sdiff_right, (disjoint_iff_inter_eq_empty.2 hKC₂).sdiff_eq_left]
    rw [e₁, e₂, hC]
  · -- the loops are disjoint: each lies on what the other removal leaves
    right
    rw [not_nonempty_iff_eq_empty] at hmeet
    have h12 : C₁ ⊆ K₂ := fun x hx => (hsub₁ hx).resolve_right fun hx₂ => by
      have hmem : x ∈ C₁ ∩ C₂ := ⟨hx, hx₂⟩
      rw [hmeet] at hmem
      exact hmem
    have h21 : C₂ ⊆ K₁ := fun x hx => (hsub₂ hx).resolve_right fun hx₁ => by
      have hmem : x ∈ C₁ ∩ C₂ := ⟨hx₁, hx⟩
      rw [hmeet] at hmem
      exact hmem
    have hK₁e : K₁ = K₁ ∩ K₂ ∪ C₂ := by
      ext x
      constructor
      · intro hx
        have hxK : x ∈ K₂ ∪ C₂ := hKe₂ ▸ hKe₁ ▸ (Or.inl hx : x ∈ K₁ ∪ C₁)
        exact hxK.imp (fun hx₂ => ⟨hx, hx₂⟩) id
      · rintro (hx | hx)
        · exact hx.1
        · exact h21 hx
    have hK₂e : K₂ = K₁ ∩ K₂ ∪ C₁ := by
      ext x
      constructor
      · intro hx
        have hxK : x ∈ K₁ ∪ C₁ := hKe₁ ▸ hKe₂ ▸ (Or.inl hx : x ∈ K₂ ∪ C₂)
        exact hxK.imp (fun hx₁ => ⟨hx₁, hx⟩) id
      · rintro (hx | hx)
        · exact hx.2
        · exact h12 hx
    have hB₂ : B₂ ∩ (K₁ ∩ K₂) = ∅ := by
      rw [← subset_empty_iff, ← hBK₂]
      exact inter_subset_inter_right _ inter_subset_right
    have hB₁ : B₁ ∩ (K₁ ∩ K₂) = ∅ := by
      rw [← subset_empty_iff, ← hBK₁]
      exact inter_subset_inter_right _ inter_subset_left
    have hdiff : K₁ \ (K₁ ∩ K₂) = C₂ := by
      ext x
      constructor
      · rintro ⟨hx₁, hx⟩
        have hxK : x ∈ K₂ ∪ C₂ := hKe₂ ▸ hKe₁ ▸ (Or.inl hx₁ : x ∈ K₁ ∪ C₁)
        exact hxK.resolve_left fun hx₂ => hx ⟨hx₁, hx₂⟩
      · intro hx
        refine ⟨h21 hx, fun hx' => ?_⟩
        have hmem : x ∈ K₂ ∩ C₂ := ⟨hx'.2, hx⟩
        rw [hKC₂] at hmem
        exact hmem
    refine ⟨K₁ ∩ K₂, hK₁.of_isClosed_diff inter_subset_left (hcl₁.inter hcl₂) ?_,
      ⟨B₂, C₂, hD₂, hK₁e, hB₂, hBM₂, hPC₂⟩, ⟨B₁, C₁, hD₁, hK₂e, hB₁, hBM₁, hPC₁⟩⟩
    rw [hdiff]
    exact hCcl₂

/-- **S1-LM**.  A monogon survives the removal of a loop: the circle of the monogon is connected
and passes through a marked point, the loop is closed and open in the diagram and carries no
marked point, so the circle lies on what is left of the diagram. -/
theorem IsLoopRemoval.hasMonogon {K K' P : Set S} (hK' : IsCurveDiagram M K')
    (h : IsLoopRemoval M K K' P) (h' : HasMonogon M K) : HasMonogon M K' := by
  obtain ⟨B, C, hD, hKe, hBK', hBM, hPC⟩ := h
  obtain ⟨Bm, Cm, Km, p, hDm, hKm, hKme, hBKm, hBMm, hpC⟩ := h'
  have hCB : C ⊆ B := hD.boundary_subset
  have hpM : p ∈ M := (hBMm ▸ mem_singleton p : p ∈ Bm ∩ M).2
  have hpC' : p ∉ C := fun hp => by
    have hmem : p ∈ P ∩ C := ⟨hBM ▸ ⟨hCB hp, hpM⟩, hp⟩
    rw [hPC] at hmem
    exact hmem
  have hCK' : C ∩ K' = ∅ := by
    rw [← subset_empty_iff, ← hBK']
    exact inter_subset_inter_left _ hCB
  have hsub : Cm ⊆ C ∪ K' := by
    rw [union_comm, ← hKe, hKme]
    exact subset_union_right
  have hpK' : p ∈ K' := (hsub hpC).resolve_left hpC'
  have hCm : Cm ⊆ K' :=
    subset_right_of_isPreconnected hDm.isPreconnected_circle hD.isCompact_circle.isClosed
      hK'.isCompact.isClosed hsub hCK' ⟨p, hpC, hpK'⟩
  refine ⟨Bm, Cm, Km ∩ K', p, hDm, hKm.inter hK'.isCompact.isClosed, ?_,
    (inter_subset_inter_right _ inter_subset_left).trans hBKm, hBMm, hpC⟩
  ext x
  constructor
  · intro hx
    have hxK : x ∈ Km ∪ Cm := hKme ▸ hKe ▸ (Or.inl hx : x ∈ K' ∪ C)
    exact hxK.imp (fun hxm => ⟨hxm, hx⟩) id
  · rintro (hx | hx)
    · exact hx.2
    · exact hCm hx

end MarkedSurface
