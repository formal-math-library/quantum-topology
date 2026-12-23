/-
The filling systems of a surface that contain the arcs of a piece.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.Cuts.Proofs.ThinStrips
import Canon.Lemmas.StatementNotions.OpenModuli.Discs.StripPieces
import Canon.Lemmas.StatementNotions.OpenModuli.Filling.Proofs.Parts

/-!
# Filling systems of a piece

Let a surface be glued from two surfaces with simply connected components. The filling systems that
contain the arcs of the first piece are glued from filling systems of the second piece. If the first
piece consists of strips, the filling system of the second piece is determined.

## Main results

* `StatementNotions.OpenModuli.SurfaceFamily.IsComposite.exists_isFilling`
* `StatementNotions.OpenModuli.SurfaceFamily.IsComposite.exists_orderIso`
-/

open ChainFactorization Set Function Topology Manifold
open scoped ContDiff unitInterval

universe u

noncomputable section

namespace StatementNotions.OpenModuli.SurfaceFamily.IsComposite

variable {L : Type u} {α β γ : OpenClosedBoundary L} {n : ℕ} {B : SurfaceFamily α γ n}
  {D : SurfaceFamily γ β n} {Z : SurfaceFamily α β n}
  {i : ExtendedSimplex n → B.carrier → Z.carrier} {j : ExtendedSimplex n → D.carrier → Z.carrier}
  (h : IsComposite B D Z i j)

include h

/-- **The filling systems that contain the arcs of a piece** are glued from filling systems. -/
theorem exists_isFilling (hB : ∀ x : B.carrier, SimplyConnectedSpace (connectedComponent x))
    (hD : ∀ y : D.carrier, SimplyConnectedSpace (connectedComponent y))
    {A : Set (ArcClass ((𝓡∂ 2).boundary Z.carrier))} (hA : Z.IsFilling A)
    (hBA : range h.left.isEmbeddingFamily.arcs ⊆ A) : ∃ A', D.IsFilling A' ∧
      A = range h.left.isEmbeddingFamily.arcs ∪ h.right.isEmbeddingFamily.arcs '' A' := by
  let b : ExtendedSimplex n := (ExtendedSimplex.chart n).symm 0
  obtain ⟨f, hf, g, hg, hfi, hgi, hd, hr, hfA, hgA, -⟩ := h.exists_disjoint_pieces b
  have hfe := isOpenEmbedding_of_isLocalDiffeomorph hf hfi
  have hge := isOpenEmbedding_of_isLocalDiffeomorph hg hgi
  have hsB : ∀ s, (.mk (h.seams b s).arc : ArcClass ((𝓡∂ 2).boundary Z.carrier)) ∈
      range h.left.isEmbeddingFamily.arcs := fun s => ⟨_, h.arcs_left_inr s⟩
  obtain ⟨m, l, hl, hAl⟩ := hA.exists_isCutSystem_sum (h.isCutSystem_seams hB hD b)
    (arcClasses_subset (fun _ => hA.reverse_mem) fun s => hBA (hsB s)) b
  have hlr : ∀ k, range (l k).arc.1 ⊆ range f ∨ range (l k).arc.1 ⊆ range g := fun k => by
    refine (isPreconnected_range (l k).arc.1.continuous).subset_or_subset hfe.isOpen_range
      hge.isOpen_range hd fun z hz => not_not.1 fun hz' => ?_
    obtain ⟨s, hs⟩ := mem_iUnion.1 (hr.ge hz')
    exact disjoint_left.1 (hl.disjoint (i := .inl s) (j := .inr k) Sum.inl_ne_inr) hs hz
  have hthin : ∀ {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
      {f : S → Z.carrier} (hf : IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ f) (hfi : Injective f) (k),
      range (l k).arc.1 ⊆ range f → ∃ ν : Strip S, (ν.map hf hfi).arc = (l k).arc :=
    fun hf hfi k hk => by
      obtain ⟨κ, hκ, hκg⟩ := (l k).exists_thin
        (isOpenEmbedding_of_isLocalDiffeomorph hf hfi).isOpen_range hk
      obtain ⟨ν, rfl⟩ := κ.exists_map_eq hf hfi hκg
      exact ⟨ν, hκ⟩
  choose ν hν using fun k : {k // range (l k).arc.1 ⊆ range g} => hthin hg hgi k k.2
  have hνr : ∀ k, g '' range (ν k).arc.1 = range (l k).arc.1 := fun k => by
    rw [← hν k, range_arc_map]
  have hνc : IsCutSystem ν := by
    refine hl.comap hge hfe.isOpen_range hd.symm (fun z hz => ?_) (fun k k' hk => ?_) ?_
    · by_contra hz'
      obtain ⟨s, hs⟩ := mem_iUnion.1 (hr.ge fun h' => hz' (union_comm _ _ ▸ h'))
      exact hz (mem_iUnion.2 ⟨.inl s, hs⟩)
    · refine (disjoint_image_iff hgi).1 ?_
      rw [hνr, hνr]
      exact hl.disjoint (i := .inr k) (j := .inr k') fun h' =>
        hk (Subtype.ext (Sum.inr_injective h'))
    · ext y
      rw [mem_preimage, mem_iUnion, mem_iUnion]
      constructor
      · rintro ⟨k, hk⟩
        exact ⟨.inr k, (hνr k).le (mem_image_of_mem g hk)⟩
      · rintro ⟨s | k, hk⟩
        · exact (hr.le (mem_iUnion.2 ⟨s, hk⟩) (.inr ⟨y, rfl⟩)).elim
        · have hk' := (hlr k).resolve_left fun h' => disjoint_left.1 hd (h' hk) ⟨y, rfl⟩
          exact ⟨⟨k, hk'⟩, (hgi.mem_set_image).1 ((hνr ⟨k, hk'⟩).ge hk)⟩
  have hA' := (isFilling_iff b).2 (hνc.isFillingSystem (D.collarStrip b))
  have hl' : ∀ k, (.mk (l k).arc : ArcClass ((𝓡∂ 2).boundary Z.carrier)) ∈ A := fun k =>
    hAl.ge (.inr (mem_iUnion.2 ⟨.inr k, .inl rfl⟩))
  have hends : ∀ e, (.mk (Z.collarStrip b e).arc : ArcClass ((𝓡∂ 2).boundary Z.carrier)) ∈ A :=
    fun e => hAl.ge (.inl (.inr (mem_iUnion.2 ⟨e, .inl rfl⟩)))
  have hνg : ∀ k, h.right.isEmbeddingFamily.arcs (.mk (ν k).arc) = .mk (l k).arc := fun k => by
    rw [← hgA, mapArcs_arc hg hgi, hν]
  refine ⟨_, hA', Subset.antisymm ?_ (union_subset hBA (image_subset_iff.2 ?_))⟩
  · have hrev : ∀ c ∈ range h.left.isEmbeddingFamily.arcs ∪ h.right.isEmbeddingFamily.arcs ''
        (constantArcs _ ∪ arcClasses (D.collarStrip b) ∪ arcClasses ν), c.reverse ∈
          range h.left.isEmbeddingFamily.arcs ∪ h.right.isEmbeddingFamily.arcs ''
            (constantArcs _ ∪ arcClasses (D.collarStrip b) ∪ arcClasses ν) := by
      rintro _ (⟨c, rfl⟩ | ⟨c, hc, rfl⟩)
      · exact .inl ⟨c.reverse, IsEmbeddingFamily.arcs_reverse _ _⟩
      · exact .inr ⟨c.reverse, hA'.reverse_mem hc, IsEmbeddingFamily.arcs_reverse _ _⟩
    rw [hAl]
    refine union_subset (union_subset ?_ (arcClasses_subset hrev fun e => ?_))
      (arcClasses_subset hrev fun e => ?_)
    · rw [h.constantArcs_eq]
      exact union_subset_union (image_subset_range _ _)
        (image_mono (subset_union_left.trans subset_union_left))
    · rcases e with o | o
      · exact .inl ⟨_, h.arcs_left_inl o⟩
      · exact .inr ⟨_, .inl (.inr (mem_iUnion.2 ⟨.inr o, .inl rfl⟩)), h.arcs_right_inr o⟩
    · rcases e with s | k
      · exact .inl (hsB s)
      · rcases hlr k with hk | hk
        · obtain ⟨κ, hκ⟩ := hthin hf hfi k hk
          exact .inl ⟨.mk κ.arc, by rw [← hfA, mapArcs_arc hf hfi, hκ]; rfl⟩
        · exact .inr ⟨_, .inr (mem_iUnion.2 ⟨⟨k, hk⟩, .inl rfl⟩), hνg _⟩
  · have hrev : ∀ c ∈ h.right.isEmbeddingFamily.arcs ⁻¹' A,
        c.reverse ∈ h.right.isEmbeddingFamily.arcs ⁻¹' A := fun c hc => by
      rw [mem_preimage, IsEmbeddingFamily.arcs_reverse]
      exact hA.reverse_mem hc
    refine union_subset (union_subset ?_ (arcClasses_subset hrev fun e => ?_))
      (arcClasses_subset hrev fun k => ?_)
    · exact image_subset_iff.1 (subset_union_right.trans (h.constantArcs_eq.ge.trans
        (subset_union_left.trans (subset_union_left.trans hAl.ge))))
    · rcases e with s | o
      · rw [mem_preimage, h.arcs_right_inl]
        exact hBA (hsB s)
      · rw [mem_preimage, h.arcs_right_inr]
        exact hends _
    · rw [mem_preimage, hνg]
      exact hl' _

/-- **The filling systems of strips and discs.** If a surface is glued from strips and discs, and no
disc with one open boundary is glued to another disc, the filling systems of the discs correspond to
those of the surface that contain the arcs of the strips. -/
theorem exists_orderIso
    (hB : ∀ x : B.carrier, SimplyConnectedSpace (connectedComponent x) ∧ (B.endsAt x).Nonempty)
    (hD : ∀ y : D.carrier, SimplyConnectedSpace (connectedComponent y))
    (h2 : ∀ e, B.next (B.next e) = e) (hne : ∀ e, B.next e ≠ e)
    (hs : ∀ s t, D.next (.inl s) = .inl s → B.next (.inr s) ≠ .inr t) :
    ∃ (A₀ : Z.Fillings) (Φ : D.Fillings ≃o Ici A₀),
      A₀.1 = range h.left.isEmbeddingFamily.arcs ∪
        h.right.isEmbeddingFamily.arcs '' D.leastArcs ∧
      ∀ A, (Φ A).1.1 = range h.left.isEmbeddingFamily.arcs ∪
        h.right.isEmbeddingFamily.arcs '' A.1 := by
  have hBu : B.IsFilling univ := leastArcs_eq_univ_of_next_next hB h2 ▸
    isFilling_leastArcs_of_components fun x => (hB x).1
  have hglue : ∀ A, D.IsFilling A → Z.IsFilling (range h.left.isEmbeddingFamily.arcs ∪
      h.right.isEmbeddingFamily.arcs '' A) := fun A hA => image_univ ▸ h.isFilling hBu hA
  have hs' : ∀ k k', D.next (.inl k) = .inl k → B.next.SameCycle (.inr k) (.inr k') → k' = k := by
    rintro k k' hk ⟨m, hm⟩
    rcases Equiv.Perm.zpow_apply_eq_of_apply_apply_eq_self (h2 (.inr k)) m with h' | h'
    · exact Sum.inr_injective (hm.symm.trans h')
    · exact (hs k k' hk (h'.symm.trans hm)).elim
  have hmono : ∀ A A', D.IsFilling A' → range h.left.isEmbeddingFamily.arcs ∪
      h.right.isEmbeddingFamily.arcs '' A ⊆ range h.left.isEmbeddingFamily.arcs ∪
        h.right.isEmbeddingFamily.arcs '' A' → A ⊆ A' := fun A A' hA' h' =>
    h.subset_of_image_subset (fun x => (hB x).1) hD hs' (fun k => hne _) hA'.leastArcs_subset
      (subset_union_right.trans h')
  let A₀ : Z.Fillings := ⟨_, hglue _ (isFilling_leastArcs_of_components hD)⟩
  let Φ : D.Fillings → Ici A₀ := fun A => ⟨⟨_, hglue _ A.2⟩,
    union_subset_union_right _ (image_mono A.2.leastArcs_subset)⟩
  have hΦ : ∀ A A', Φ A ≤ Φ A' ↔ A ≤ A' := fun A A' =>
    ⟨hmono _ _ A'.2, fun h' => union_subset_union_right _ (image_mono h')⟩
  refine ⟨A₀, RelIso.ofSurjective (OrderEmbedding.ofMapLEIff Φ hΦ) ?_, rfl, fun _ => rfl⟩
  rintro ⟨⟨A, hA⟩, hA₀⟩
  obtain ⟨A', hA', rfl⟩ := h.exists_isFilling (fun x => (hB x).1) hD hA
    (subset_union_left.trans hA₀)
  exact ⟨⟨A', hA'⟩, rfl⟩

end StatementNotions.OpenModuli.SurfaceFamily.IsComposite
