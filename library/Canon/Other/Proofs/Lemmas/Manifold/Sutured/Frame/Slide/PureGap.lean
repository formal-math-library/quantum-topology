import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Pockets.Cascade
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Slide.Count
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Slide.PushBack

/-!
# Negative gaps give a lower frame

After slides let the negative pieces be those of a cascade that keeps the bottoms of the boxes from
the places `e b` on. Rerouted, the frame meets the sutures at its squares only where the cascade
counts, and the mouths are pushed back to just beyond these places. So it is lower if the sutures
that count in the boxes lie there and some suture of the squares outside the boxes does not count.

## Main results

* `Canon.Sutured.Frame.Slides.IsSlid.exists_leadingLT_of_cascade`
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [T2Space N] [IsManifold (𝓡 3) ∞ N]
  {O : Set N} {P : Piece N} {F : Frame O P} {φ : N → ℂ} {S : F.Slides φ}
  {F₂ : Frame O P} {G : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N} {σ : Fin F₂.card ≃ Fin F.card} {ψ : N → ℝ} {φ' : N → ℂ}

namespace Frame.Slides

omit [IsManifold (𝓡 3) ∞ N] in
/-- The kept bottoms of the boxes are compact. -/
theorem isCompact_column_inter_edge (S : F.Slides φ) (e : S.Index → ℝ) :
    IsCompact (S.column e ∩ P.edge) := by
  refine (isCompact_iUnion fun b => ((isCompact_slideBox _).inter_right
    (isClosed_Icc.preimage (Complex.continuous_re.comp continuous_fst))).image_of_continuousOn
      ((S.chart b).continuousOn.mono fun p hp => (S.isSlideChart b).box_subset hp.1)).inter_right
    P.isCompact_edge.isClosed

omit [T2Space N] [IsManifold (𝓡 3) ∞ N] in
/-- The discs on the bottoms of the boxes from the places `e b` on reach cores there. -/
theorem IsSlid.exists_core_of_mem_column (h : S.IsSlid F₂ G σ ψ φ') {e : S.Index → ℝ}
    (he : ∀ b, 1 ≤ e b) {y : N} (hy : y ∈ S.column e ∩ P.edge ∩ discSet P F₂.core F₂.disc) :
    ∃ j, (connectedComponentIn (S.column e ∩ P.edge ∩ discSet P F₂.core F₂.disc) y ∩
      {x | F₂.core j x = 0}).Nonempty := by
  obtain ⟨⟨hcol, hedge⟩, hyd⟩ := hy
  obtain ⟨b, p, ⟨hp, hre, -⟩, rfl⟩ := mem_iUnion.1 hcol
  have hc := (S.isSlideChart b).isLevelChart
  obtain ⟨-, Z, hZ, hZc, hpZ, x, hx, j, hj⟩ := h.disc_bottom (he b) hp
    ((hc.eq_zero_iff p ((S.isSlideChart b).box_subset hp)).1 hedge) hre hyd
  refine ⟨j, x, hZc.subset_connectedComponentIn hpZ (fun v hv => ?_) hx, hj⟩
  obtain ⟨hvd, q, ⟨hq, hqre, hqL, hq0⟩, rfl⟩ := hZ hv
  exact ⟨⟨mem_iUnion.2 ⟨b, q, ⟨hq, hqre, by linarith⟩, rfl⟩,
    (hc.eq_zero_iff q ((S.isSlideChart b).box_subset hq)).2 hq0⟩, hvd⟩

variable [SigmaCompactSpace N] [SimplyConnectedSpace N]

/-- **Negative gaps give a lower frame.** -/
theorem IsSlid.exists_leadingLT_of_cascade (h : S.IsSlid F₂ G σ ψ φ')
    (hN : IsOrientableManifold 3 N) (hm : P.MeetsEdge φ') (hP : P.IsTaut)
    (hne : P.sutures.Nonempty) (hE : IsConnected P.edge)
    (hchild : ∀ Q, P.IsChild φ' Q → Q.IsTaut ∧ Q.sutures.Nonempty)
    (hinc : ∀ a : {y | 0 < P.height y ∧ φ' y = 1}, Injective (FundamentalGroup.map
      (⟨Set.inclusion fun _ h => h.1, continuous_inclusion _⟩ :
        C({y | 0 < P.height y ∧ φ' y = 1}, {y | 0 < P.height y})) a))
    {ι : Type*} {Z : Finset ι} {z : ι → N} {s τ : ι → ℝ} {R : ι → Set N} {T Q : Set N}
    {e : S.Index → ℝ} (hc : F₂.IsCascade φ' Z z s τ R (S.column e ∩ P.edge) ∅ T Q)
    (he : ∀ b, e b ∈ Icc 1 (S.shift b 0 - 1 / 4) ∧ e b ∉ S.cuts b)
    (hlab : Finset.univ.val.map F₂.label = Finset.univ.val.map F.label)
    (hbox : Q ∩ P.sutures ∩ S.boxes ⊆ S.column e) (hQ : Q ∩ P.sutures ⊆ ⋃₀ F₂.squares)
    (hbelow : (((⋃₀ F₂.squares ∩ P.sutures) \ S.boxes) \ Q).Nonempty) :
    ∃ F' : Frame O P, Frame.LeadingLT O F'.leading F.leading := by
  set Q₀ := (⋃₀ F₂.squares ∩ P.sutures) \ S.boxes
  obtain ⟨F₃, ⟨π, hπ⟩, -, hag, -, U, -, -, hsq⟩ := hc.exists_frame h.isSheet h.isTransversal
    (S.isCompact_column_inter_edge e) hN hm hP hne hE hchild hinc
  obtain ⟨F', hlab', hcol, -⟩ := h.exists_pushBack he hag fun b p hp hp0 hre hre' =>
    ⟨mem_iUnion.2 ⟨b, p, ⟨hp, hre, hre'⟩, rfl⟩,
      ((S.isSlideChart b).isLevelChart.eq_zero_iff _ ((S.isSlideChart b).box_subset hp)).2 hp0⟩
  refine ⟨F', ?_⟩
  have hfin : Q₀.Finite := F₂.finite_discSet_inter_sutures.subset
    fun x ⟨⟨⟨D, hD, hxD⟩, hxs⟩, _⟩ => ⟨F₂.subset_discSet hD.1 hxD, hxs⟩
  obtain ⟨q, hqQ, hqb⟩ := hbelow
  have hsub : (⋃₀ F₃.squares ∩ P.sutures) \ S.column e ⊆ Q₀ \ {q} := by
    rintro x ⟨⟨⟨D, ⟨hD, j, y, hyD, hy⟩, hxD⟩, hxs⟩, hxr⟩
    have hxQ : x ∈ Q := hsq ⟨⟨⟨F₃.subset_discSet hD hxD, notMem_empty x⟩, j, y,
      (F₃.isPreconnected_of_mem_discs hD).subset_connectedComponentIn hxD
        (show D ⊆ discSet P F₃.core F₃.disc \ ∅ from
          fun v hv => ⟨F₃.subset_discSet hD hv, notMem_empty v⟩) hyD, hy⟩, .inl hxs⟩
    have hxB : x ∉ S.boxes := fun hB => hxr (hbox ⟨⟨hxQ, hxs⟩, hB⟩)
    exact ⟨⟨⟨hQ ⟨hxQ, hxs⟩, hxs⟩, hxB⟩, fun hxq => hqb (hxq ▸ hxQ)⟩
  have hlt : F'.collarIndex < F.collarIndex := calc
    F'.collarIndex ≤ (Q₀ \ {q}).ncard := hcol ▸ ncard_le_ncard hsub hfin.sdiff
    _ < Q₀.ncard := ncard_sdiff_singleton_lt_of_mem hqQ hfin
    _ ≤ F.collarIndex := h.ncard_squares_sutures_diff_boxes_le
  have hlab₃ : Finset.univ.val.map F₃.label = Finset.univ.val.map F₂.label := by
    rw [← Finset.map_univ_equiv π, Finset.map_val, Multiset.map_map]
    exact Multiset.map_congr rfl fun i _ => (hπ i).2
  simp only [LeadingLT, leading, Prod.lex_def, hlab'.trans (hlab₃.trans hlab)]
  exact .inr ⟨trivial, .inl hlt⟩

end Frame.Slides

end Canon.Sutured

end
