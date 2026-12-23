/-
The pieces of a cut side and the splits of their nodes.
-/
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.GluingSquares.SepSep
import Canon.Lemmas.StableMappingClass.Recon.GraphSum.Transport

/-!
# Pieces and splits

A piece from a side cut in two glues to the curve it comes from.  A pair of sides with labels
gives the split of its labels, and the points with this split are the same pairs with the labels
and the order of the sides of the split.

## Main definitions

* `StableMappingClass.Recon.NodeSplit.ofSplit`: a point of a split as two sides.
* `StableMappingClass.Recon.NodeSplit.legs`: the labels of the first side.

## Main results

* `IsGluingHomeomorph.point_leftPiece`, `point_rightPiece`: pieces glue to the curve.
* `NodeSplit.ofSplit_inj_of_relabel`: the labels determine the point of a split.
* `exists_splitMap`: the map into a split from any labels of its sides.
-/

open Function Set Topology AlgebraicTopology DirectSum ModuliIntersectionData
open StableMappingClass.Moduli

noncomputable section

namespace StableMappingClass.Recon

variable {M : ModuliIntersectionData.{1}} {g n : ℕ}

namespace NodeSplit

/-- A point of a split as two sides. -/
def ofSplit (s : Split g n)
    (p : M.space s.genusFst (s.legs.card + 1) × M.space s.genusSnd (s.legsᶜ.card + 1)) :
    NodeSplit M g n :=
  ⟨s.genusFst, s.legs.card, s.genusSnd, s.legsᶜ.card, s.genus_eq, splitLabel s, p.1, p.2⟩

/-- The labels of the first side. -/
def legs (r : NodeSplit M g n) : Finset (Fin n) :=
  Finset.univ.map ⟨fun i => r.label (.inl i), r.label.injective.comp Sum.inl_injective⟩

/-- A split gives its labels. -/
theorem legs_ofSplit (s : Split g n)
    (p : M.space s.genusFst (s.legs.card + 1) × M.space s.genusSnd (s.legsᶜ.card + 1)) :
    (ofSplit s p).legs = s.legs :=
  Finset.map_orderEmbOfFin_univ s.legs rfl

/-- The exchanged sides have the other labels. -/
theorem legs_swap (r : NodeSplit M g n) : r.swap.legs = r.legsᶜ := by
  ext j
  simp only [legs, swap, Finset.mem_compl, Finset.mem_map]
  obtain ⟨i | i, rfl⟩ := r.label.surjective j
  · exact iff_of_false (fun ⟨k, _, hk⟩ => Sum.inr_ne_inl (r.label.injective hk))
      fun h => h ⟨i, Finset.mem_univ _, rfl⟩
  · exact iff_of_true ⟨i, Finset.mem_univ _, rfl⟩
      fun ⟨k, _, hk⟩ => Sum.inl_ne_inr (r.label.injective hk)

/-- Renumbering keeps the labels of the sides. -/
theorem legs_relabel (r : NodeSplit M g n) (σ₁ : Equiv.Perm (Fin r.sizeFst))
    (σ₂ : Equiv.Perm (Fin r.sizeSnd)) : (r.relabel σ₁ σ₂).legs = r.legs := by
  refine Finset.ext fun j => ?_
  simp only [legs, relabel, Finset.mem_map]
  exact ⟨fun ⟨i, _, hi⟩ => ⟨σ₁.symm i, Finset.mem_univ _, hi⟩,
    fun ⟨i, _, hi⟩ => ⟨σ₁ i, Finset.mem_univ _, (congrArg r.label
      (congrArg Sum.inl (Equiv.symm_apply_apply σ₁ i))).trans hi⟩⟩

/-- Exchanging twice. -/
theorem swap_swap (r : NodeSplit M g n) : r.swap.swap = r := by
  obtain ⟨g₁, n₁, g₂, n₂, hg, l, x₁, x₂⟩ := r
  exact congrArg (fun l => (⟨g₁, n₁, g₂, n₂, hg, l, x₁, x₂⟩ : NodeSplit M g n))
    (Equiv.ext fun x => by cases x <;> rfl)

/-- Exchanging a renumbered pair. -/
theorem swap_relabel (r : NodeSplit M g n) (σ₁ : Equiv.Perm (Fin r.sizeFst))
    (σ₂ : Equiv.Perm (Fin r.sizeSnd)) : (r.relabel σ₁ σ₂).swap = r.swap.relabel σ₂ σ₁ := by
  exact congrArg (fun l => (⟨r.genusSnd, r.sizeSnd, r.genusFst, r.sizeFst,
      by rw [Nat.add_comm, r.genus_eq], l, M.relabel (extendPerm σ₂) r.snd,
      M.relabel (extendPerm σ₁) r.fst⟩ : NodeSplit M g n))
    (Equiv.ext fun x => by cases x <;> rfl)

/-- Renumbered sides glue to the same curve. -/
theorem point_relabel (r : NodeSplit M g n) (σ₁ : Equiv.Perm (Fin r.sizeFst))
    (σ₂ : Equiv.Perm (Fin r.sizeSnd)) : (r.relabel σ₁ σ₂).point = r.point := by
  have hinv : ∀ (k m : ℕ) (σ : Equiv.Perm (Fin m)) (x : M.space k (m + 1)),
      M.relabel (extendPerm σ.symm) (M.relabel (extendPerm σ) x) = x := fun k m σ x => by
    have h : extendPerm σ.symm * extendPerm σ = 1 := Equiv.ext fun i => by
      simp [extendPerm, Equiv.permCongr_apply, Sum.map_map]
    have := congrArg (fun f => TopCat.Hom.hom f x) (M.relabel_mul k (m + 1) (extendPerm σ.symm)
      (extendPerm σ))
    rw [h, M.relabel_one] at this
    exact this.symm
  exact (DFunLike.congr_fun (labelGlue_sumCongr M r.genus_eq r.label σ₁.symm σ₂.symm) _).trans
    (congrArg (labelGlue M r.genus_eq r.label) (Prod.ext (hinv _ _ σ₁ r.fst) (hinv _ _ σ₂ r.snd)))

/-- Exchanged sides glue to the same curve. -/
theorem point_swap (r : NodeSplit M g n) : r.swap.point = r.point :=
  DFunLike.congr_fun (labelGlue_swap M r.genus_eq (by rw [Nat.add_comm, r.genus_eq]) r.label)
    (r.snd, r.fst)

/-- **The labels determine the point of a split.** -/
theorem ofSplit_inj_of_relabel {s : Split g n}
    {p p' : M.space s.genusFst (s.legs.card + 1) × M.space s.genusSnd (s.legsᶜ.card + 1)}
    {r : NodeSplit M g n} {σ₁ τ₁ : Equiv.Perm (Fin r.sizeFst)}
    {σ₂ τ₂ : Equiv.Perm (Fin r.sizeSnd)} (h : ofSplit s p = r.relabel σ₁ σ₂)
    (h' : ofSplit s p' = r.relabel τ₁ τ₂) : p = p' := by
  have hl : (r.relabel σ₁ σ₂).label = (r.relabel τ₁ τ₂).label :=
    eq_of_heq (((congr_arg_heq NodeSplit.label h).symm.trans HEq.rfl).trans
      (show HEq (ofSplit s p).label _ from (congr_arg_heq NodeSplit.label h' :)))
  have hσ : σ₁ = τ₁ ∧ σ₂ = τ₂ := by
    have hl' : ∀ x, Sum.map σ₁.symm σ₂.symm x = Sum.map τ₁.symm τ₂.symm x := fun x =>
      r.label.injective (Equiv.congr_fun hl x)
    exact ⟨Equiv.symm_bijective.injective (Equiv.ext fun i => Sum.inl_injective (hl' (.inl i))),
      Equiv.symm_bijective.injective (Equiv.ext fun i => Sum.inr_injective (hl' (.inr i)))⟩
  rw [← hσ.1, ← hσ.2, ← h] at h'
  simp only [ofSplit, mk.injEq, heq_eq_eq, true_and] at h'
  exact Prod.ext h'.1.symm h'.2.symm

end NodeSplit

variable {e : ∀ g n, M.space g n ≃ₜ StableNodalCurve.Moduli g n}

/-- **A piece from a first side glues to the curve.** -/
theorem IsGluingHomeomorph.point_leftPiece (he : IsGluingHomeomorph M e) (r : NodeSplit M g n)
    (t : LegSplit r.genusFst r.sizeFst 0 1) {w₁ : M.space t.genusFst (t.legs.card + 1)}
    {w₂ : M.space t.genusSnd (t.legsᶜ.card + 1 + 1)}
    (hw : labelGlue M t.genus_eq (addPoint t.label) (w₁, w₂) = r.fst) :
    (r.leftPiece t w₁ w₂).point = r.point := by
  obtain ⟨C, hC⟩ := exists_isPresentedIn (M := M) (e := e) r.point
  obtain ⟨a, b, V, hs⟩ := he.exists_isSplitAt_of_labelGlue hC
  obtain ⟨c, d, W, hW⟩ := he.exists_isSplitAt_of_labelGlue
    (x₁ := w₁) (x₂ := w₂) (hg := t.genus_eq) (l := addPoint t.label) (hw.symm ▸ hs.fst)
  have ha : a ∈ V \ W := by
    simpa [addPoint_inr_last] using hW.snd.mark_mem (Fin.last t.legsᶜ.card).castSucc
  exact ((hs.isSplitAt_leftPiece he hW ha.2).presentedIn he _).eq hC

/-- **A piece from a second side glues to the curve.** -/
theorem IsGluingHomeomorph.point_rightPiece (he : IsGluingHomeomorph M e) (r : NodeSplit M g n)
    (t : LegSplit r.genusSnd r.sizeSnd 0 1) {w₁ : M.space t.genusFst (t.legs.card + 1)}
    {w₂ : M.space t.genusSnd (t.legsᶜ.card + 1 + 1)}
    (hw : labelGlue M t.genus_eq (addPoint t.label) (w₁, w₂) = r.snd) :
    (r.rightPiece t w₁ w₂).point = r.point := by
  obtain ⟨C, hC⟩ := exists_isPresentedIn (M := M) (e := e) r.point
  obtain ⟨a, b, V, hs⟩ := he.exists_isSplitAt_of_labelGlue hC
  obtain ⟨c, d, W, hW⟩ := he.exists_isSplitAt_of_labelGlue
    (x₁ := w₁) (x₂ := w₂) (hg := t.genus_eq) (l := addPoint t.label) (hw.symm ▸ hs.snd)
  have hb : b ∈ (univ \ V) \ W := by
    simpa [addPoint_inr_last] using hW.snd.mark_mem (Fin.last t.legsᶜ.card).castSucc
  exact ((hs.isSplitAt_rightPiece he hW hb.2).presentedIn he _).eq hC

/-- The map into a split from labels of its sides in their order. -/
private theorem exists_splitMap_ordered {g₁ n₁ g₂ n₂ : ℕ} (hg : g₁ + g₂ = g)
    (l : Fin n₁ ⊕ Fin n₂ ≃ Fin n) (h₁ : 2 < 2 * g₁ + (n₁ + 1)) (h₂ : 2 < 2 * g₂ + (n₂ + 1))
    {s : Split g n} (hs : Split.ofLabel hg l h₁ h₂ = s) :
    ∃ T : C(M.space g₁ (n₁ + 1) × M.space g₂ (n₂ + 1),
        M.space s.genusFst (s.legs.card + 1) × M.space s.genusSnd (s.legsᶜ.card + 1)),
      (∀ Y, IsPairFamily M Y → ComplexCohomology.pullback T
          (Y s.genusFst s.legs.card s.genusSnd s.legsᶜ.card s.genus_eq (splitLabel s)) =
        Y g₁ n₁ g₂ n₂ hg l) ∧
      ∀ x, ∃ σ₁ σ₂, NodeSplit.ofSplit s (T x) =
        (⟨g₁, n₁, g₂, n₂, hg, l, x.1, x.2⟩ : NodeSplit M g n).relabel σ₁ σ₂ := by
  subst hs
  suffices key : ∀ a c (l' : Fin a ⊕ Fin c ≃ Fin n), a = n₁ → c = n₂ →
      (∀ i, ∃ j, l' (.inl i) = l (.inl j)) →
      ∃ T : C(M.space g₁ (n₁ + 1) × M.space g₂ (n₂ + 1),
          M.space g₁ (a + 1) × M.space g₂ (c + 1)),
        (∀ Y, IsPairFamily M Y →
          ComplexCohomology.pullback T (Y g₁ a g₂ c hg l') = Y g₁ n₁ g₂ n₂ hg l) ∧
        ∀ x, ∃ σ₁ σ₂, (⟨g₁, a, g₂, c, hg, l', (T x).1, (T x).2⟩ : NodeSplit M g n) =
          (⟨g₁, n₁, g₂, n₂, hg, l, x.1, x.2⟩ : NodeSplit M g n).relabel σ₁ σ₂ by
    refine key _ _ (splitLabel _) ?_ ?_ fun i => ?_
    · simp [Split.ofLabel]
    · have := card_labels l
      rw [Finset.card_compl, Split.ofLabel, Finset.card_map, Finset.card_univ, Fintype.card_fin,
        Fintype.card_fin]
      omega
    · have hmem : splitLabel (Split.ofLabel hg l h₁ h₂) (.inl i) ∈
          (Split.ofLabel hg l h₁ h₂).legs := Finset.orderEmbOfFin_mem _ rfl i
      simp only [Split.ofLabel, Finset.mem_map, Finset.mem_univ, true_and] at hmem
      obtain ⟨j, hj⟩ := hmem
      exact ⟨j, hj.symm⟩
  rintro a c l' rfl rfl hmem
  obtain ⟨σ₁, σ₂, rfl⟩ := exists_sumCongr_trans l' l hmem
  refine ⟨(M.relabel (g := g₁) (extendPerm σ₁.symm)).hom.prodMap
    (M.relabel (g := g₂) (extendPerm σ₂.symm)).hom, fun Y hY => ?_, fun x => ⟨σ₁.symm, σ₂.symm, ?_⟩⟩
  · rw [hY.sumCongr _ _ _ _ hg l h₁ h₂, ComplexCohomology.pullback, ComplexCohomology.pullback,
      singularCohomologyRingMap_map]
    refine (congrArg (fun f => singularCohomologyRingMap ℂ f (Y g₁ a g₂ c hg l))
      (show _ = ContinuousMap.id _ from ?_)).trans (by rw [singularCohomologyRingMap_id]; rfl)
    have hid : ∀ (k m : ℕ) (σ : Equiv.Perm (Fin m)),
        (M.relabel (g := k) (extendPerm σ)).hom.comp (M.relabel (g := k) (extendPerm σ.symm)).hom =
          ContinuousMap.id _ := fun k m σ => by
      have h : extendPerm σ * extendPerm σ.symm = 1 := Equiv.ext fun i => by
        simp [extendPerm, Equiv.permCongr_apply, Sum.map_map]
      have := congrArg TopCat.Hom.hom (M.relabel_mul k (m + 1) (extendPerm σ) (extendPerm σ.symm))
      rw [h, M.relabel_one] at this
      exact this.symm
    exact ContinuousMap.ext fun y => Prod.ext (DFunLike.congr_fun (hid g₁ a σ₁) y.1)
      (DFunLike.congr_fun (hid g₂ c σ₂) y.2)
  · simp [NodeSplit.relabel]

/-- **The map into a split from any labels of its sides**, the sides exchanged if `b`. -/
theorem exists_splitMap {g₁ n₁ g₂ n₂ : ℕ} (hg : g₁ + g₂ = g) (l : Fin n₁ ⊕ Fin n₂ ≃ Fin n)
    (h₁ : 2 < 2 * g₁ + (n₁ + 1)) (h₂ : 2 < 2 * g₂ + (n₂ + 1)) (s : Split g n) (b : Bool)
    (hs : Split.ofLabel hg l h₁ h₂ = if b then s.swap else s) :
    ∃ T : C(M.space g₁ (n₁ + 1) × M.space g₂ (n₂ + 1),
        M.space s.genusFst (s.legs.card + 1) × M.space s.genusSnd (s.legsᶜ.card + 1)),
      (∀ Y, IsPairFamily M Y → ComplexCohomology.pullback T
          (Y s.genusFst s.legs.card s.genusSnd s.legsᶜ.card s.genus_eq (splitLabel s)) =
        Y g₁ n₁ g₂ n₂ hg l) ∧
      ∀ x, ∃ σ₁ σ₂, NodeSplit.ofSplit s (T x) =
        ((if b then NodeSplit.swap else id)
          (⟨g₁, n₁, g₂, n₂, hg, l, x.1, x.2⟩ : NodeSplit M g n)).relabel σ₁ σ₂ := by
  cases b with
  | false => exact exists_splitMap_ordered hg l h₁ h₂ hs
  | true =>
    have hs' : Split.ofLabel (g₁ := g₂) (g₂ := g₁) (show g₂ + g₁ = g by omega)
        ((Equiv.sumComm _ _).trans l) h₂ h₁ = s := by
      have hlegs := congrArg Split.legs hs
      simp only [if_true, Split.swap] at hlegs
      refine Split.ext ?_ ?_ ?_
      · exact congrArg Split.genusSnd hs
      · exact congrArg Split.genusFst hs
      · rw [← compl_compl s.legs, ← hlegs]
        ext j
        obtain ⟨i | i, rfl⟩ := l.surjective j <;> simp [Split.ofLabel]
    obtain ⟨T, hT, hTr⟩ := exists_splitMap_ordered (show g₂ + g₁ = g by omega)
      ((Equiv.sumComm _ _).trans l) h₂ h₁ hs'
    refine ⟨T.comp ContinuousMap.prodSwap, fun Y hY => ?_, fun x => hTr (x.2, x.1)⟩
    have hswap := hY.swap g₁ n₁ g₂ n₂ hg (show g₂ + g₁ = g by omega) l h₁ h₂
    rw [show ComplexCohomology.pullback (T.comp ContinuousMap.prodSwap) _ =
      ComplexCohomology.pullback ContinuousMap.prodSwap (ComplexCohomology.pullback T _) from
        (singularCohomologyRingMap_map ℂ T ContinuousMap.prodSwap _).symm, hT Y hY, hswap,
      ComplexCohomology.pullback, singularCohomologyRingMap_map]
    exact (congrArg (fun f => singularCohomologyRingMap ℂ f (Y g₁ n₁ g₂ n₂ hg l))
      (show ContinuousMap.prodSwap.comp ContinuousMap.prodSwap = ContinuousMap.id _ from rfl)).trans
        (by rw [singularCohomologyRingMap_id]; rfl)

end StableMappingClass.Recon
