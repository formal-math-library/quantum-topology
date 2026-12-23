import Canon.Other.Proofs.Lemmas.Combinatorics.NormalPattern.Fold
import Canon.Other.Proofs.Lemmas.Combinatorics.NormalPattern.DeleteAcyclic
import Canon.Other.Proofs.Lemmas.Combinatorics.NormalPattern.Least

/-!
# Removing the band of a fold

A turn joins two neighbours, which can therefore be removed. This makes a turn at the other end of
every strip there, so that from a single turn the copies at all gaps of the flow can be removed.
-/

namespace Canon.TetraComplex.Pattern.Layering

variable {V : Type*} [LinearOrder V] {K : TetraComplex V} {P : K.Pattern} {L : P.Layering}
  {F : Finset V} {g : (Finset V × ℤ) × (Finset V × ℤ)}

/-- In a pattern with some of the points of a fold, an arc between the two copies at a gap makes
them a removable pair. -/
theorem isRemovable_node (hg : g ∈ P.nodes L.flow) (hF : F ∈ K.trianglesAt g.1.1) {Q : K.Pattern}
    (hsub : Q.pts ⊆ L.foldPts) (hmem : ∀ c, L.pos c (L.node c g) ∈ Q.pts)
    (he : Q.partner F (L.pos 0 (L.node 0 g)) = L.pos 1 (L.node 1 g)) :
    Q.IsAdjacent (L.pos 0 (L.node 0 g)) (L.pos 1 (L.node 1 g)) ∧
      Q.IsRemovable (L.pos 0 (L.node 0 g)) (L.pos 1 (L.node 1 g)) := by
  classical
  have hfst : ∀ c, (L.pos c (L.node c g)).1 = g.1.1 := fun c =>
    (liftPoint_spec (Finset.mem_filter.1 hg).1 c).2
  refine ⟨⟨hmem 0, hmem 1, (hfst 0).trans (hfst 1).symm,
    fun h => absurd (L.pos_inj h).1 (by decide), fun w hw hwe h₁ h₂ => ?_⟩, ?_⟩
  · obtain ⟨d, y, hy, rfl⟩ := L.mem_foldPts.1 (hsub hw)
    exact L.outside_node hg hy (hwe.trans (hfst 0)) h₁ h₂
  obtain ⟨s, hs⟩ := tetsAt_nonempty (Finset.mem_filter.1 hF).1
  have hi : Q.IsIncidence F (L.pos 0 (L.node 0 g)) :=
    isIncidence_of_mem_trianglesAt (hmem 0) ((hfst 0).symm ▸ hF)
  refine ⟨s, Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hs).1,
      hi.2.2.trans (Finset.mem_filter.1 hs).2⟩, Q.arcChain F (L.pos 0 (L.node 0 g)),
    (arcChain_spec hi).1, fun G x hG => if_neg ?_,
    by rw [(arcChain_spec hi).2, he], fun G => ?_⟩
  · rintro ⟨rfl, -⟩
    exact hG (Finset.mem_filter.1 hs).2
  · simp [arcChain, he]

/-- A stage of removing the band: the gaps in `S` are gone, and the strips that led to them end in
turns. -/
structure IsCleared (L : P.Layering) (hS : L.IsFold)
    (S : Finset ((Finset V × ℤ) × (Finset V × ℤ))) (Q : K.Pattern) : Prop where
  isAcyclic : Q.IsAcyclic
  subset : Q.pts ⊆ L.foldPts
  mem : ∀ h ∈ P.nodes L.flow, h ∉ S → ∀ c, L.pos c (L.node c h) ∈ Q.pts
  count : ∀ e, Q.count e + 2 * {h ∈ S | h.1.1 = e}.card = (L.fold hS).count e
  turn : ∀ F h, L.flow F h ≠ 0 → h ∉ S → P.mate F h ∈ S →
    Q.partner F (L.pos 0 (L.node 0 h)) = L.pos 1 (L.node 1 h)
  strip : ∀ F h c, L.flow F h ≠ 0 → h ∉ S → P.mate F h ∉ S →
    Q.partner F (L.pos c (L.node c h)) = L.pos c (L.node c (P.mate F h))

/-- A further gap can be removed at a turn. -/
theorem IsCleared.exists_insert {hS : L.IsFold} {S : Finset ((Finset V × ℤ) × (Finset V × ℤ))}
    {Q : K.Pattern} (hQ : L.IsCleared hS S Q) (hg : g ∈ P.nodes L.flow) (hgS : g ∉ S)
    (hF : F ∈ K.trianglesAt g.1.1)
    (he : Q.partner F (L.pos 0 (L.node 0 g)) = L.pos 1 (L.node 1 g)) :
    ∃ R, L.IsCleared hS (insert g S) R := by
  classical
  obtain ⟨hadj, hrem⟩ := isRemovable_node hg hF hQ.subset (hQ.mem g hg hgS) he
  have hfst : (L.pos 0 (L.node 0 g)).1 = g.1.1 :=
    (liftPoint_spec (Finset.mem_filter.1 hg).1 0).2
  have node_of : ∀ {G h}, L.flow G h ≠ 0 → h ∈ P.nodes L.flow := fun h =>
    (mem_nodes L.isMinimalFlow.1).2 ⟨_, h⟩
  have hne : ∀ {h}, h ∈ P.nodes L.flow → h ≠ g → ∀ c d : ZMod 2,
      L.pos c (L.node c h) ≠ L.pos d (L.node d g) := fun hh hhg c d e =>
    hhg (pos_node_inj hh hg e).2
  refine ⟨deletePair hadj, isAcyclic_deletePair L.isPseudoManifold hQ.isAcyclic hadj hrem,
    fun x hx => hQ.subset (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx)),
    fun h hh hhS c => ?_, fun e => ?_, fun G h hne' hhS hm => ?_, fun G h c hne' hhS hm => ?_⟩
  · obtain ⟨hhg, hhS⟩ := not_or.1 (Finset.mem_insert.not.1 hhS)
    exact Finset.mem_erase.2 ⟨hne hh hhg c 1, Finset.mem_erase.2 ⟨hne hh hhg c 0,
      hQ.mem h hh hhS c⟩⟩
  · have h1 := countOn_deletePair hadj {e}
    rw [countOn_eq_sum_count, countOn_eq_sum_count, Finset.sum_singleton, Finset.sum_singleton]
      at h1
    have h2 := hQ.count e
    simp only [Finset.mem_singleton, hfst] at h1
    rw [Finset.filter_insert]
    split_ifs at h1 ⊢
    · rw [Finset.card_insert_of_notMem fun h => hgS (Finset.mem_filter.1 h).1]
      omega
    · omega
  · obtain ⟨hhg, hhS⟩ := not_or.1 (Finset.mem_insert.not.1 hhS)
    obtain ⟨hne'', hmm⟩ := L.flow_mate hne'
    show Q.deletePartner _ _ G _ = _
    unfold deletePartner
    rcases Finset.mem_insert.1 hm with e | hmS
    · rw [hQ.strip G h 0 hne' hhS (e ▸ hgS), e, if_pos rfl,
        hQ.strip G g 1 (e ▸ hne'') hgS (by rw [← e, hmm]; exact hhS), ← e, hmm]
    · rw [hQ.turn G h hne' hhS hmS, if_neg (hne (node_of hne') hhg 1 0),
        if_neg (hne (node_of hne') hhg 1 1)]
  · obtain ⟨hhg, hhS⟩ := not_or.1 (Finset.mem_insert.not.1 hhS)
    obtain ⟨hmg, hmS⟩ := not_or.1 (Finset.mem_insert.not.1 hm)
    show Q.deletePartner _ _ G _ = _
    unfold deletePartner
    rw [hQ.strip G h c hne' hhS hmS, if_neg (hne (node_of (L.flow_mate hne').1) hmg c 0),
      if_neg (hne (node_of (L.flow_mate hne').1) hmg c 1)]

/-- An acyclic fold with a turn loses the copies at all gaps of the flow and stays acyclic. -/
theorem IsFold.exists_deleted (hS : L.IsFold) (hQ : (L.fold hS).IsAcyclic)
    (hg : g ∈ P.nodes L.flow) (hF : F ∈ K.trianglesAt g.1.1)
    (hin : ¬ L.IsIn 0 F (L.node 0 g)) :
    ∃ Q : K.Pattern, Q.IsAcyclic ∧
      ∀ e, Q.count e + 2 * {h ∈ P.nodes L.flow | h.1.1 = e}.card = (L.fold hS).count e := by
  have node_of : ∀ {G h}, L.flow G h ≠ 0 → h ∈ P.nodes L.flow := fun h =>
    (mem_nodes L.isMinimalFlow.1).2 ⟨_, h⟩
  have start : L.IsCleared hS ∅ (L.fold hS) :=
    ⟨hQ, subset_rfl, fun h hh _ c => L.mem_foldPts.2 ⟨c, _, L.node_mem_supp hh, rfl⟩,
      fun e => by simp, fun G h _ _ hm => absurd hm (Finset.notMem_empty _),
      fun G h c hne _ _ => by
        show L.foldPartner G _ = _
        rw [L.foldPartner_of_isIn (L.isIn_node hne), L.partner_node hne]⟩
  suffices key : ∀ n, ∀ S Q, S ⊆ P.nodes L.flow → S.Nonempty → L.IsCleared hS S Q →
      (P.nodes L.flow \ S).card = n → ∃ R, L.IsCleared hS (P.nodes L.flow) R by
    obtain ⟨R₀, h₀⟩ := start.exists_insert hg (Finset.notMem_empty g) hF
      (L.foldPartner_node hg hin)
    obtain ⟨R, hR⟩ := key _ _ R₀ (by simpa using hg) ⟨g, by simp⟩ h₀ rfl
    exact ⟨R, hR.isAcyclic, hR.count⟩
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro S Q hsub hne hcl hn
    by_cases hclosed : ∀ G h, L.flow G h ≠ 0 → P.mate G h ∈ S → h ∈ S
    · obtain ⟨g₀, hg₀⟩ := hne
      have hall : S = P.nodes L.flow := Finset.Subset.antisymm hsub fun h hh => by
        obtain ⟨G, hG⟩ := (mem_nodes L.isMinimalFlow.1).1 hh
        obtain ⟨G₀, hG₀⟩ := (mem_nodes L.isMinimalFlow.1).1 (hsub hg₀)
        have := L.isMinimalFlow.eq_of_constant (φ := fun _ h => if h ∈ S then (1 : ZMod 2) else 0)
          (fun H k hk => if_congr ⟨hclosed H k hk, fun hkS => hclosed H _ (L.flow_mate hk).1
            ((L.flow_mate hk).2.symm ▸ hkS)⟩ rfl rfl) (fun _ _ _ _ _ _ => rfl) hG hG₀
        simpa [hg₀] using this
      exact ⟨Q, hall ▸ hcl⟩
    · simp only [not_forall, exists_prop] at hclosed
      obtain ⟨G, h, hne', hm, hh⟩ := hclosed
      obtain ⟨R, hR⟩ := hcl.exists_insert (node_of hne') hh
        (mem_trianglesAt_of_ne_zero L.isMinimalFlow.1 hne') (hcl.turn G h hne' hh hm)
      refine ih _ ?_ _ R (Finset.insert_subset (node_of hne') hsub) (Finset.insert_nonempty h S) hR
        rfl
      rw [← hn]
      exact Finset.card_lt_card (Finset.ssubset_iff_of_subset (Finset.sdiff_subset_sdiff subset_rfl
        (Finset.subset_insert h S)) |>.2 ⟨h, Finset.mem_sdiff.2 ⟨node_of hne', hh⟩,
          fun e => (Finset.mem_sdiff.1 e).2 (Finset.mem_insert_self h S)⟩)

end Canon.TetraComplex.Pattern.Layering
