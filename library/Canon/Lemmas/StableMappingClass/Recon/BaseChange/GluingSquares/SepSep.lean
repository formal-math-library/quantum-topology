/-
Two separating gluings with one value.
-/
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.GluingSquares.Cut
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.GluingSquares.Labels
import Mathlib.GroupTheory.Perm.Finite

/-!
# The fibre product of separating gluings

Two pairs of curves with one point each glue to one curve only when they are the sides of one
node, up to the order and the labels, or when one side of each is cut by the node of the other.

## Main definitions

* `StableMappingClass.Recon.NodeSplit`: two curves with labelled points and a point each to be
  joined; its `swap`, `relabel` and the pieces `leftPiece`, `rightPiece` of a side cut in two.

## Main results

* `StableMappingClass.Recon.IsGluingHomeomorph.exists_of_point_eq`.
-/

open Function Set Topology AlgebraicTopology StableMappingClass.Moduli
open scoped Manifold

noncomputable section

namespace StableMappingClass.Recon

variable (M : ModuliIntersectionData.{1})

/-- Two curves to be glued at their last points, with the labels of their other points. -/
structure NodeSplit (g n : ℕ) where
  /-- The genus of the first curve. -/
  genusFst : ℕ
  /-- The number of labels of the first curve. -/
  sizeFst : ℕ
  /-- The genus of the second curve. -/
  genusSnd : ℕ
  /-- The number of labels of the second curve. -/
  sizeSnd : ℕ
  genus_eq : genusFst + genusSnd = g
  /-- The labels. -/
  label : Fin sizeFst ⊕ Fin sizeSnd ≃ Fin n
  /-- The first curve. -/
  fst : M.space genusFst (sizeFst + 1)
  /-- The second curve. -/
  snd : M.space genusSnd (sizeSnd + 1)

variable {M} {g n : ℕ}

namespace NodeSplit

/-- The glued curve. -/
def point (s : NodeSplit M g n) : M.space g n :=
  labelGlue M s.genus_eq s.label (s.fst, s.snd)

/-- The sides exchanged. -/
def swap (s : NodeSplit M g n) : NodeSplit M g n :=
  ⟨s.genusSnd, s.sizeSnd, s.genusFst, s.sizeFst, by rw [Nat.add_comm, s.genus_eq],
    (Equiv.sumComm _ _).trans s.label, s.snd, s.fst⟩

/-- The points of the sides renumbered. -/
def relabel (s : NodeSplit M g n) (σ₁ : Equiv.Perm (Fin s.sizeFst))
    (σ₂ : Equiv.Perm (Fin s.sizeSnd)) : NodeSplit M g n :=
  ⟨s.genusFst, s.sizeFst, s.genusSnd, s.sizeSnd, s.genus_eq,
    (σ₁.symm.sumCongr σ₂.symm).trans s.label, M.relabel (extendPerm σ₁) s.fst,
    M.relabel (extendPerm σ₂) s.snd⟩

/-- The piece from a first side cut in two: its part away from the node against the others. -/
def leftPiece (s : NodeSplit M g n) (t : LegSplit s.genusFst s.sizeFst 0 1)
    (w₁ : M.space t.genusFst (t.legs.card + 1))
    (w₂ : M.space t.genusSnd (t.legsᶜ.card + 1 + 1)) : NodeSplit M g n :=
  ⟨t.genusFst, t.legs.card, t.genusSnd + s.genusSnd, t.legsᶜ.card + s.sizeSnd,
    by rw [← Nat.add_assoc, t.genus_eq, s.genus_eq],
    (blockLeft t.label s.sizeSnd).trans (finSumFinEquiv.symm.trans s.label), w₁,
    glueSepLeft M (n₁ := t.legsᶜ.card) rfl rfl (w₂, s.snd)⟩

/-- The piece from a second side cut in two. -/
def rightPiece (s : NodeSplit M g n) (t : LegSplit s.genusSnd s.sizeSnd 0 1)
    (w₁ : M.space t.genusFst (t.legs.card + 1))
    (w₂ : M.space t.genusSnd (t.legsᶜ.card + 1 + 1)) : NodeSplit M g n :=
  ⟨t.genusFst, t.legs.card, s.genusFst + t.genusSnd, s.sizeFst + t.legsᶜ.card,
    by rw [Nat.add_left_comm, t.genus_eq, s.genus_eq],
    (blockRight s.sizeFst t.label).trans (finSumFinEquiv.symm.trans s.label), w₁,
    glueSepRight M (n₂ := t.legsᶜ.card) rfl rfl (s.fst, w₂)⟩

end NodeSplit

variable {e : ∀ g n, M.space g n ≃ₜ StableNodalCurve.Moduli g n} {X : Type} [TopologicalSpace X]
  [ChartedSpace ℂ X] [RiemannSurface X] {P : Set (Sym2 X)} {m : Fin n → X} {U : Set X} {a b : X}
  {V : Set X} {s s' : NodeSplit M g n}

/-- **The sides of one node** differ by the labels alone. -/
theorem IsSplitAt.exists_relabel (he : IsGluingHomeomorph M e)
    (h : IsSplitAt M e s.fst s.snd s.label P m U a b V) {V' : Set X}
    (h' : IsSplitAt M e s'.fst s'.snd s'.label P m U a b V') :
    ∃ σ₁ σ₂, s' = s.relabel σ₁ σ₂ := by
  obtain rfl := h.side_eq he h'
  obtain ⟨g₁, n₁, g₂, n₂, hg, l, x₁, x₂⟩ := s
  obtain ⟨g₁', n₁', g₂', n₂', hg', l', y₁, y₂⟩ := s'
  dsimp only at h h'
  have hcard : n₁ = n₁' := by
    have key : ∀ {k₁ k₂ k₁' k₂' : ℕ} (f : Fin k₁ ⊕ Fin k₂ ≃ Fin n)
        (f' : Fin k₁' ⊕ Fin k₂' ≃ Fin n), (∀ i, m (f (Sum.inl i)) ∈ V) →
        (∀ i, m (f' (Sum.inr i)) ∉ V) → k₁ ≤ k₁' := fun f f' hf hf' => by
      have : ∀ i, ∃ k, f' (Sum.inl k) = f (Sum.inl i) := fun i => by
        obtain ⟨k | k, hk⟩ := f'.surjective (f (Sum.inl i))
        exacts [⟨k, hk⟩, (hf' k (hk ▸ hf i)).elim]
      choose φ hφ using this
      simpa using Fintype.card_le_of_injective φ fun i j hij =>
        Sum.inl_injective (f.injective (by rw [← hφ, ← hφ, hij]))
    exact le_antisymm (key l l' (fun i => by simpa using h.fst.mark_mem i.castSucc)
        fun i => by simpa using fun hi => (h'.snd.mark_mem i.castSucc).2 (by simpa using hi))
      (key l' l (fun i => by simpa using h'.fst.mark_mem i.castSucc)
        fun i => by simpa using fun hi => (h.snd.mark_mem i.castSucc).2 (by simpa using hi))
  obtain rfl : n₂ = n₂' := by
    have := card_labels l
    have := card_labels l'
    omega
  subst hcard
  obtain rfl := h.fst.genus_eq h'.fst
  obtain rfl := h.snd.genus_eq h'.snd
  obtain ⟨⟨σ₁, σ₂⟩, hσ⟩ := Equiv.Perm.mem_sumCongrHom_range_of_perm_mapsTo_inl
    (σ := l'.trans l.symm) (by
      rintro _ ⟨i, rfl⟩
      obtain ⟨k | k, hk⟩ := l.surjective (l' (Sum.inl i))
      · exact ⟨k, by simp [← hk]⟩
      · have h₁ : m (l' (Sum.inl i)) ∈ V := by simpa using h'.fst.mark_mem i.castSucc
        have h₂ : m (l (Sum.inr k)) ∈ U \ V := by simpa using h.snd.mark_mem k.castSucc
        exact (h₂.2 (hk ▸ h₁)).elim)
  have hl : ∀ t, l' t = l (Equiv.sumCongr σ₁ σ₂ t) := fun t => by
    rw [show Equiv.sumCongr σ₁ σ₂ = l'.trans l.symm from hσ]
    simp
  refine ⟨σ₁.symm, σ₂.symm, ?_⟩
  simp only [NodeSplit.relabel, Equiv.symm_symm, NodeSplit.mk.injEq, heq_eq_eq, true_and]
  refine ⟨Equiv.ext hl, h'.fst.eq ((he.presentedIn_relabel h.fst _).congr rfl (fun i => ?_) rfl),
    h'.snd.eq ((he.presentedIn_relabel h.snd _).congr rfl (fun i => ?_) rfl)⟩ <;>
    induction i using Fin.lastCases with
    | last => simp [← extendPerm_symm, extendPerm_last]
    | cast i => simp [← extendPerm_symm, extendPerm_castSucc, hl]

/-- A side cut by another node. -/
theorem IsSplitAt.exists_cut_fst (he : IsGluingHomeomorph M e)
    (h : IsSplitAt M e s.fst s.snd s.label P m U a b V) {c d : X} {V' : Set X}
    (h' : IsSplitAt M e s'.fst s'.snd s'.label P m U c d V') (hne : s(c, d) ≠ s(a, b))
    (hcd : s(c, d) ∈ V.sym2) (haV' : a ∉ V') :
    ∃ (t : LegSplit s.genusFst s.sizeFst 0 1) (w₁ : M.space t.genusFst (t.legs.card + 1))
      (w₂ : M.space t.genusSnd (t.legsᶜ.card + 1 + 1)),
      labelGlue M t.genus_eq (addPoint t.label) (w₁, w₂) = s.fst ∧ V' ⊆ V ∧
        IsSplitAt M e w₁ w₂ (addPoint t.label) ((P \ {s(a, b)}) ∩ V.sym2)
          (Fin.snoc (fun i => m (s.label (Sum.inl i))) a) V c d V' := by
  classical
  have hmem : ∀ u v, s(u, v) ∈ P → s(u, v) ≠ s(c, d) → (u ∈ V' ↔ v ∈ V') := fun u v hu hv =>
    h'.mem_iff_mem ⟨hu, hv⟩
  have hV'V : V' ⊆ V := fun u hu => by_contra fun huV => haV'
    ((hmem a b h.pair_mem hne.symm).2 (h.snd.mem_of_mem h'.fst.isOpen (by
      convert h'.snd.isOpen.inter h.snd.isOpen using 1
      ext u
      simp only [mem_sdiff, mem_inter_iff]
      tauto)
      (fun p q hpq => hmem p q hpq.1.1 fun hpc => (hpq.2.1).2 (by
        rcases Sym2.eq_iff.1 hpc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [hcd.1, hcd.2]))
      ⟨h'.subset hu, huV⟩ hu h.mem_snd))
  let S : Finset (Fin s.sizeFst) := Finset.univ.filter fun i => m (s.label (Sum.inl i)) ∈ V'
  let l : Fin S.card ⊕ Fin Sᶜ.card ≃ Fin s.sizeFst := finSumEquivOfFinset rfl rfl
  have hl₁ : ∀ i, m (s.label (Sum.inl (l (Sum.inl i)))) ∈ V' := fun i =>
    (Finset.mem_filter.1 (Finset.orderEmbOfFin_mem S rfl i)).2
  have hl₂ : ∀ i, m (s.label (Sum.inl (l (Sum.inr i)))) ∉ V' := fun i hi =>
    Finset.mem_compl.1 (Finset.orderEmbOfFin_mem Sᶜ rfl i)
      (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩)
  obtain ⟨g₁, g₂, hg, w₁, w₂, hw, hws⟩ := h.fst.exists_isSplitAt he
    (⟨⟨h'.pair_mem, hne⟩, hcd⟩ : s(c, d) ∈ (P \ {s(a, b)}) ∩ V.sym2) hV'V h'.fst.isOpen (by
      convert h'.snd.isOpen.inter h.fst.isOpen using 1
      ext u
      have := @h.subset u
      simp only [mem_sdiff, mem_inter_iff]
      tauto)
    h'.mem_fst h'.mem_snd.2 (fun u v huv => hmem u v huv.1.1.1 huv.2) (addPoint l)
    (fun i => by simpa [addPoint_inl_apply] using hl₁ i)
    (fun i => by
      induction i using Fin.lastCases with
      | last => simpa [addPoint_inr_last] using haV'
      | cast i => simpa [addPoint_inr_castSucc] using hl₂ i)
  have s₁ := hw.fst.two_lt
  have s₂ := hw.snd.two_lt
  exact ⟨⟨g₁, g₂, S, hg, by omega, by omega⟩, w₁, w₂, hws, hV'V, hw⟩

omit [RiemannSurface X] in
/-- A piece from a first side is split at the node of that side. -/
theorem IsSplitAt.isSplitAt_leftPiece (he : IsGluingHomeomorph M e)
    (h : IsSplitAt M e s.fst s.snd s.label P m U a b V)
    {t : LegSplit s.genusFst s.sizeFst 0 1} {w₁ : M.space t.genusFst (t.legs.card + 1)}
    {w₂ : M.space t.genusSnd (t.legsᶜ.card + 1 + 1)} {c d : X} {W : Set X}
    (hw : IsSplitAt M e w₁ w₂ (addPoint t.label) ((P \ {s(a, b)}) ∩ V.sym2)
      (Fin.snoc (fun i => m (s.label (Sum.inl i))) a) V c d W) (ha : a ∉ W) :
    IsSplitAt M e (s.leftPiece t w₁ w₂).fst (s.leftPiece t w₁ w₂).snd
      (s.leftPiece t w₁ w₂).label P m U c d W := by
  have hV' : (V \ W) ∪ (U \ V) = U \ W := by
    ext u
    have := @h.subset u
    have := @hw.subset u
    simp only [mem_sdiff, mem_union]
    tauto
  have hd : Disjoint (V \ W) (U \ V) := disjoint_left.2 fun u hu hu' => hu'.2 hu.1
  have hglue : IsPresentedIn M e
      (labelGlue M (rfl : t.genusSnd + s.genusSnd = _)
        (blockLabel (show t.legsᶜ.card + 1 + s.sizeSnd = t.legsᶜ.card + s.sizeSnd + 1 by omega))
        (M.relabel (Equiv.swap (Fin.last t.legsᶜ.card).castSucc (Fin.last (t.legsᶜ.card + 1))) w₂,
          s.snd))
      ((((P \ {s(a, b)}) ∩ V.sym2) \ {s(c, d)}) ∩ (V \ W).sym2 ∪
        (P \ {s(a, b)}) ∩ (U \ V).sym2 ∪ {s(a, b)}) _ ((V \ W) ∪ (U \ V)) :=
    (he.presentedIn_labelGlue (he.presentedIn_relabel hw.snd _) h.snd hd rfl _).congr
      (by simp [addPoint_inr_last]) (fun _ => rfl) rfl
  rw [labelGlue_blockLabel] at hglue
  have hsnd := he.presentedIn_relabel hglue
    (Fin.cycleIcc (⟨t.legsᶜ.card, by omega⟩ : Fin (t.legsᶜ.card + s.sizeSnd + 1))
      (Fin.last (t.legsᶜ.card + s.sizeSnd)))⁻¹
  have hab : s(a, b) ∈ (U \ W).sym2 :=
    ⟨⟨h.subset h.mem_fst, ha⟩, h.mem_snd.1, fun hb => h.mem_snd.2 (hw.subset hb)⟩
  have hU : (((P \ {s(a, b)}) ∩ V.sym2) \ {s(c, d)}) ∩ (V \ W).sym2 ∪
      (P \ {s(a, b)}) ∩ (U \ V).sym2 ∪ {s(a, b)} ⊆ (U \ W).sym2 := hV' ▸ hsnd.subset_sym2
  have hunion : (((P \ {s(a, b)}) ∩ V.sym2) \ {s(c, d)}) ∩ W.sym2 ∪
      ((((P \ {s(a, b)}) ∩ V.sym2) \ {s(c, d)}) ∩ (V \ W).sym2 ∪
        (P \ {s(a, b)}) ∩ (U \ V).sym2 ∪ {s(a, b)}) ∪ {s(c, d)} = P := by
    rw [← union_assoc, ← union_assoc, ← inter_union_distrib_left, inter_eq_left.2 hw.cover]
    have hcd := hw.pair_mem
    refine Subset.antisymm ?_ fun z hz => ?_
    · rintro z (((hz | hz) | rfl) | rfl)
      exacts [hz.1.1.1, hz.1.1, h.pair_mem, hcd.1.1]
    · by_cases hzcd : z = s(c, d)
      · exact .inr hzcd
      by_cases hzab : z = s(a, b)
      · exact .inl (.inr hzab)
      rcases h.cover ⟨hz, hzab⟩ with hzV | hzV
      exacts [.inl (.inl (.inl ⟨⟨⟨hz, hzab⟩, hzV⟩, hzcd⟩)), .inl (.inl (.inr ⟨⟨hz, hzab⟩, hzV⟩))]
  obtain ⟨e₁, e₂, hc⟩ := eq_inter_sym2 disjoint_sdiff_right hw.fst.subset_sym2 hU hw.mem_fst
    (⟨h.subset hw.mem_snd.1, hw.mem_snd.2⟩ : d ∈ U \ W) hunion
  dsimp only [NodeSplit.leftPiece]
  refine ⟨hw.subset.trans h.subset, hw.mem_fst, ⟨h.subset hw.mem_snd.1, hw.mem_snd.2⟩,
    hw.pair_mem.1.1, hc, hw.fst.congr e₁.symm (fun i => ?_) rfl,
    hsnd.congr e₂.symm (fun i => ?_) hV'⟩
  · induction i using Fin.lastCases with
    | last => simp
    | cast i =>
      simp [addPoint_inl_apply, blockLeft_inl, finSumFinEquiv_symm_apply_castAdd]
  · rw [Equiv.Perm.inv_def, Equiv.symm_symm]
    induction i using Fin.lastCases with
    | last =>
      rw [Fin.snoc_last, cycleIcc_block_last (show t.legsᶜ.card + 1 + s.sizeSnd = _ by omega),
        Equiv.symm_apply_apply]
      simp
    | cast i =>
      rw [Fin.snoc_castSucc]
      obtain ⟨i | i, rfl⟩ := finSumFinEquiv.surjective i
      · rw [finSumFinEquiv_apply_left,
          cycleIcc_block_castAdd (show t.legsᶜ.card + 1 + s.sizeSnd = _ by omega),
          Equiv.symm_apply_apply]
        simp [swap_last_castSucc, addPoint_inr_castSucc,
          blockLeft_inr_castAdd]
      · rw [finSumFinEquiv_apply_right,
          cycleIcc_block_natAdd (show t.legsᶜ.card + 1 + s.sizeSnd = _ by omega),
          Equiv.symm_apply_apply]
        simp [blockLeft_inr_natAdd]

omit [RiemannSurface X] in
/-- A piece from a second side is split at the node of that side. -/
theorem IsSplitAt.isSplitAt_rightPiece (he : IsGluingHomeomorph M e)
    (h : IsSplitAt M e s.fst s.snd s.label P m U a b V)
    {t : LegSplit s.genusSnd s.sizeSnd 0 1} {w₁ : M.space t.genusFst (t.legs.card + 1)}
    {w₂ : M.space t.genusSnd (t.legsᶜ.card + 1 + 1)} {c d : X} {W : Set X}
    (hw : IsSplitAt M e w₁ w₂ (addPoint t.label) ((P \ {s(a, b)}) ∩ (U \ V).sym2)
      (Fin.snoc (fun i => m (s.label (Sum.inr i))) b) (U \ V) c d W) (hb : b ∉ W) :
    IsSplitAt M e (s.rightPiece t w₁ w₂).fst (s.rightPiece t w₁ w₂).snd
      (s.rightPiece t w₁ w₂).label P m U c d W := by
  have hWU : W ⊆ U := hw.subset.trans sdiff_subset
  have hV' : V ∪ ((U \ V) \ W) = U \ W := by
    ext u
    have := @h.subset u
    have := @hw.subset u
    simp only [mem_sdiff, mem_union] at *
    tauto
  have hd : Disjoint V ((U \ V) \ W) := disjoint_left.2 fun u hu hu' => hu'.1.2 hu
  have hglue : IsPresentedIn M e
      (labelGlue M (rfl : s.genusFst + t.genusSnd = _)
        (blockLabel (show s.sizeFst + (t.legsᶜ.card + 1) = s.sizeFst + t.legsᶜ.card + 1 by omega))
        (s.fst,
          M.relabel (Equiv.swap (Fin.last t.legsᶜ.card).castSucc (Fin.last (t.legsᶜ.card + 1))) w₂))
      ((P \ {s(a, b)}) ∩ V.sym2 ∪
        (((P \ {s(a, b)}) ∩ (U \ V).sym2) \ {s(c, d)}) ∩ ((U \ V) \ W).sym2 ∪ {s(a, b)}) _
      (V ∪ ((U \ V) \ W)) :=
    (he.presentedIn_labelGlue h.fst (he.presentedIn_relabel hw.snd _) hd rfl _).congr
      (by simp [addPoint_inr_last]) (fun _ => rfl) rfl
  rw [labelGlue_blockLabel] at hglue
  have hab : s(a, b) ∈ (U \ W).sym2 :=
    ⟨⟨h.subset h.mem_fst, fun ha => (hw.subset ha).2 h.mem_fst⟩, h.mem_snd.1, hb⟩
  have hU : (P \ {s(a, b)}) ∩ V.sym2 ∪
      (((P \ {s(a, b)}) ∩ (U \ V).sym2) \ {s(c, d)}) ∩ ((U \ V) \ W).sym2 ∪ {s(a, b)} ⊆
        (U \ W).sym2 := hV' ▸ hglue.subset_sym2
  have hunion : (((P \ {s(a, b)}) ∩ (U \ V).sym2) \ {s(c, d)}) ∩ W.sym2 ∪
      ((P \ {s(a, b)}) ∩ V.sym2 ∪
        (((P \ {s(a, b)}) ∩ (U \ V).sym2) \ {s(c, d)}) ∩ ((U \ V) \ W).sym2 ∪ {s(a, b)}) ∪
      {s(c, d)} = P := by
    rw [← union_assoc, union_left_comm, ← inter_union_distrib_left, inter_eq_left.2 hw.cover]
    have hcd := hw.pair_mem
    refine Subset.antisymm ?_ fun z hz => ?_
    · rintro z (((hz | hz) | rfl) | rfl)
      exacts [hz.1.1, hz.1.1.1, h.pair_mem, hcd.1.1]
    · by_cases hzcd : z = s(c, d)
      · exact .inr hzcd
      by_cases hzab : z = s(a, b)
      · exact .inl (.inr hzab)
      rcases h.cover ⟨hz, hzab⟩ with hzV | hzV
      exacts [.inl (.inl (.inl ⟨⟨hz, hzab⟩, hzV⟩)), .inl (.inl (.inr ⟨⟨⟨hz, hzab⟩, hzV⟩, hzcd⟩))]
  obtain ⟨e₁, e₂, hc⟩ := eq_inter_sym2 disjoint_sdiff_right hw.fst.subset_sym2 hU hw.mem_fst
    (⟨hw.mem_snd.1.1, hw.mem_snd.2⟩ : d ∈ U \ W) hunion
  dsimp only [NodeSplit.rightPiece]
  refine ⟨hWU, hw.mem_fst, ⟨hw.mem_snd.1.1, hw.mem_snd.2⟩, hw.pair_mem.1.1, hc,
    hw.fst.congr e₁.symm (fun i => ?_) rfl, hglue.congr e₂.symm (fun i => ?_) hV'⟩
  · induction i using Fin.lastCases with
    | last => simp
    | cast i =>
      simp [addPoint_inl_apply, blockRight_inl, finSumFinEquiv_symm_apply_natAdd]
  · induction i using Fin.lastCases with
    | last =>
      rw [Fin.snoc_last, show Fin.last (s.sizeFst + t.legsᶜ.card) =
        blockLabel (show s.sizeFst + (t.legsᶜ.card + 1) = _ by omega)
          (Sum.inr (Fin.last t.legsᶜ.card)) from Fin.ext (by simp [blockLabel]),
        Equiv.symm_apply_apply]
      simp
    | cast i =>
      rw [Fin.snoc_castSucc]
      obtain ⟨i | i, rfl⟩ := finSumFinEquiv.surjective i
      · rw [finSumFinEquiv_apply_left, show (Fin.castAdd t.legsᶜ.card i).castSucc =
          blockLabel (show s.sizeFst + (t.legsᶜ.card + 1) = _ by omega) (Sum.inl i) from
            Fin.ext (by simp [blockLabel]), Equiv.symm_apply_apply]
        simp [blockRight_inr_castAdd]
      · rw [finSumFinEquiv_apply_right, show (Fin.natAdd s.sizeFst i).castSucc =
          blockLabel (show s.sizeFst + (t.legsᶜ.card + 1) = _ by omega) (Sum.inr i.castSucc) from
            Fin.ext (by simp [blockLabel]), Equiv.symm_apply_apply]
        simp [swap_last_castSucc, addPoint_inr_castSucc,
          blockRight_inr_natAdd]

/-- **Two separating gluings with one value.** -/
theorem IsGluingHomeomorph.exists_of_point_eq (he : IsGluingHomeomorph M e)
    (h : s.point = s'.point) :
    (∃ σ₁ σ₂, s' = s.relabel σ₁ σ₂ ∨ s'.swap = s.relabel σ₁ σ₂) ∨
    (∃ (t : LegSplit s.genusFst s.sizeFst 0 1) (w₁ : M.space t.genusFst (t.legs.card + 1))
      (w₂ : M.space t.genusSnd (t.legsᶜ.card + 1 + 1)),
      labelGlue M t.genus_eq (addPoint t.label) (w₁, w₂) = s.fst ∧
        ∃ σ₁ σ₂, s' = (s.leftPiece t w₁ w₂).relabel σ₁ σ₂ ∨
          s'.swap = (s.leftPiece t w₁ w₂).relabel σ₁ σ₂) ∨
    ∃ (t : LegSplit s.genusSnd s.sizeSnd 0 1) (w₁ : M.space t.genusFst (t.legs.card + 1))
      (w₂ : M.space t.genusSnd (t.legsᶜ.card + 1 + 1)),
      labelGlue M t.genus_eq (addPoint t.label) (w₁, w₂) = s.snd ∧
        ∃ σ₁ σ₂, s' = (s.rightPiece t w₁ w₂).relabel σ₁ σ₂ ∨
          s'.swap = (s.rightPiece t w₁ w₂).relabel σ₁ σ₂ := by
  obtain ⟨C, hC⟩ := exists_isPresentedIn (M := M) (e := e) s.point
  obtain ⟨a, b, V, hs⟩ := he.exists_isSplitAt_of_labelGlue hC
  obtain ⟨c, d, V', hs'⟩ := he.exists_isSplitAt_of_labelGlue (h ▸ hC : IsPresentedIn M e s'.point
    C.nodePairs C.mark univ)
  rcases eq_or_ne s(c, d) s(a, b) with heq | hne
  · rcases Sym2.eq_iff.1 heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · obtain ⟨σ₁, σ₂, hσ⟩ := hs.exists_relabel he hs'
      exact .inl ⟨σ₁, σ₂, .inl hσ⟩
    · obtain ⟨σ₁, σ₂, hσ⟩ := hs.exists_relabel (s' := s'.swap) he hs'.symm
      exact .inl ⟨σ₁, σ₂, .inr hσ⟩
  -- the node of the first gluing is on the second side of the other
  have key : ∀ (r : NodeSplit M g n) c d V', IsSplitAt M e r.fst r.snd r.label C.nodePairs C.mark
      univ c d V' → s(c, d) ≠ s(a, b) → a ∉ V' →
      (∃ (t : LegSplit s.genusFst s.sizeFst 0 1) (w₁ : M.space t.genusFst (t.legs.card + 1))
        (w₂ : M.space t.genusSnd (t.legsᶜ.card + 1 + 1)),
        labelGlue M t.genus_eq (addPoint t.label) (w₁, w₂) = s.fst ∧
          ∃ σ₁ σ₂, r = (s.leftPiece t w₁ w₂).relabel σ₁ σ₂) ∨
      ∃ (t : LegSplit s.genusSnd s.sizeSnd 0 1) (w₁ : M.space t.genusFst (t.legs.card + 1))
        (w₂ : M.space t.genusSnd (t.legsᶜ.card + 1 + 1)),
        labelGlue M t.genus_eq (addPoint t.label) (w₁, w₂) = s.snd ∧
          ∃ σ₁ σ₂, r = (s.rightPiece t w₁ w₂).relabel σ₁ σ₂ := by
    intro r c d V' hr hne haV'
    rcases hs.cover ⟨hr.pair_mem, hne⟩ with hcd | hcd
    · obtain ⟨t, w₁, w₂, hw, -, hW⟩ := hs.exists_cut_fst he hr hne hcd haV'
      exact .inl ⟨t, w₁, w₂, hw, (hs.isSplitAt_leftPiece he hW haV').exists_relabel he hr⟩
    · have hbV' : b ∉ V' := fun hb =>
        haV' ((hr.mem_iff_mem ⟨hs.pair_mem, hne.symm⟩).2 hb)
      obtain ⟨t, w₁, w₂, hw, -, hW⟩ := IsSplitAt.exists_cut_fst (s := s.swap) he hs.symm hr
        (by rwa [Sym2.eq_swap (a := b)]) hcd hbV'
      rw [Sym2.eq_swap (a := b)] at hW
      exact .inr ⟨t, w₁, w₂, hw, (hs.isSplitAt_rightPiece he hW hbV').exists_relabel he hr⟩
  by_cases haV' : a ∈ V'
  · rcases key s'.swap d c (univ \ V') hs'.symm (by rwa [Sym2.eq_swap (a := d)])
      (fun ha => ha.2 haV') with ⟨t, w₁, w₂, hw, σ₁, σ₂, hσ⟩ | ⟨t, w₁, w₂, hw, σ₁, σ₂, hσ⟩
    exacts [.inr (.inl ⟨t, w₁, w₂, hw, σ₁, σ₂, .inr hσ⟩),
      .inr (.inr ⟨t, w₁, w₂, hw, σ₁, σ₂, .inr hσ⟩)]
  · rcases key s' c d V' hs' hne haV' with
      ⟨t, w₁, w₂, hw, σ₁, σ₂, hσ⟩ | ⟨t, w₁, w₂, hw, σ₁, σ₂, hσ⟩
    exacts [.inr (.inl ⟨t, w₁, w₂, hw, σ₁, σ₂, .inl hσ⟩),
      .inr (.inr ⟨t, w₁, w₂, hw, σ₁, σ₂, .inl hσ⟩)]

end StableMappingClass.Recon
