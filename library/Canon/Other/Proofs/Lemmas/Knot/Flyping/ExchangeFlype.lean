import Canon.Other.Proofs.Lemmas.Knot.Flyping.CutFlype
import Canon.Other.Proofs.Lemmas.Knot.Flyping.ExchangeCut

/-!
# An exchange is a flype

When turning over some polygons untwists an arc of a system and twists an arc beside it, the code
of the new system is, after exchanging the corners at the crossings of the polygons turned over,
the code of the flype along the cut of the exchange.
-/

open Function

namespace Canon.Flyping

namespace Ribbon.IsExchange

variable {A : Type} [Finite A] {R : Ribbon A} {g : A × Bool → Bool} {a a' : A}
  (h : R.IsExchange g a a')

include h

omit [Finite A] in
theorem mem_switch_iff (b : A) :
    (R.switch g h.isSide).twist b = true ↔ R.withArc a' b = true ∧ b ≠ a :=
  ⟨fun hb => ⟨(h.withArc_iff' b).2 (.inl hb), fun e => by
      rw [e, h.switch_twist_out] at hb
      exact Bool.false_ne_true hb⟩,
    fun ⟨hb, hne⟩ => ((h.withArc_iff' b).1 hb).resolve_right hne⟩

/-- Whether the corners at a crossing of the new system are exchanged. -/
noncomputable def turned (b : A) : Bool :=
  open Classical in
  if b = a' then xor (h.newSide false) (h.oldSide true) else g (b, false)

/-- The corner of the flyped code at a side of the new system. -/
noncomputable def place (y : A × Bool) : Mem R.twist × Bool :=
  h.corner (y.1, xor y.2 (h.turned y.1))

omit [Finite A] in
theorem place_newSide (b : Bool) :
    h.place (a', h.newSide b) = (⟨a, h.twist_out⟩, h.oldSide (!b)) := by
  have hne : R.twist a' ≠ true := by simp [h.twist_in]
  rw [place, turned, if_pos rfl, corner, dif_neg hne]
  refine Prod.ext rfl ?_
  simp only [newSide, oldSide]
  cases b <;> cases g (a', false) <;> cases g (a, false) <;> rfl

omit [Finite A] in
theorem place_of_apply {y : A × Bool} (hy : R.twist y.1 = true) (ha : y.1 ≠ a) :
    h.place y = if g y then Frame.flip (h.corner y) else h.corner y := by
  have ha' : y.1 ≠ a' := fun e => by
    rw [e, h.twist_in] at hy
    exact Bool.false_ne_true hy
  obtain ⟨b, i⟩ := y
  rw [place, turned, if_neg ha', h.apply_flip ha ha' false i, h.corner_of_mem hy]
  cases g (b, i) <;> simp [h.corner_of_mem (x := (b, i)) hy, h.corner_of_mem (x := (b, !i)) hy]

omit [Finite A] in
theorem fst_place {y : A × Bool} (hy : (R.switch g h.isSide).twist y.1 = true) :
    ((h.place y).1.1 = if R.twist y.1 = true then y.1 else a) ∧
      (h.place y).2 = xor y.2 (h.turned y.1) := by
  have := hy
  unfold place corner
  split_ifs <;> exact ⟨rfl, rfl⟩

omit [Finite A] in
theorem place_flip (y : A × Bool) : h.place (y.1, !y.2) = Frame.flip (h.place y) := by
  unfold place corner
  split_ifs <;> exact Prod.ext rfl (Bool.not_xor _ _)

/-- The sides of the new system as the corners of the flyped code. -/
noncomputable def placeEquiv : Mem (R.switch g h.isSide).twist × Bool ≃ Mem R.twist × Bool :=
  open Classical in
  { toFun := fun k => h.place (incl _ k)
    invFun := fun k =>
      let b : Mem (R.switch g h.isSide).twist :=
        if hk : k.1.1 = a then ⟨a', (h.mem_switch_iff _).2
          ⟨(R.withArc_iff a' a').2 (.inr rfl), h.ne.symm⟩⟩
        else ⟨k.1.1, (h.mem_switch_iff _).2 ⟨(R.withArc_iff a' _).2 (.inl k.1.2), hk⟩⟩
      (b, xor k.2 (h.turned b.1))
    left_inv := fun k => by
      obtain ⟨⟨b, hb⟩, i⟩ := k
      obtain ⟨hu, hne⟩ := (h.mem_switch_iff b).1 hb
      have hf := h.fst_place (y := incl _ (⟨b, hb⟩, i)) hb
      have hsnd : (h.place (incl _ (⟨b, hb⟩, i))).2 = xor i (h.turned b) := hf.2
      by_cases ht : R.twist b = true
      · have e : (h.place (incl _ (⟨b, hb⟩, i))).1.1 = b := hf.1.trans (if_pos ht)
        simp only [e, hne, dite_false, hsnd]
        simp
      · have e : (h.place (incl _ (⟨b, hb⟩, i))).1.1 = a := hf.1.trans (if_neg ht)
        have hb' : b = a' := ((R.withArc_iff a' b).1 hu).resolve_left ht
        subst hb'
        simp only [e, dite_true, hsnd]
        simp
    right_inv := fun k => by
      obtain ⟨⟨b, hb⟩, i⟩ := k
      by_cases hba : b = a
      · subst hba
        simp [place, corner, incl, h.twist_in]
      · simp [place, corner, incl, hba, hb] }

variable [Fintype (Mem R.twist)]

/-- The frame of the flyped code. -/
noncomputable def flypedFrame : Frame (Mem R.twist) :=
  ⟨h.placeEquiv.permCongr (R.switch g h.isSide).frame.under⟩

theorem flypedFrame_edge {y z : A × Bool} (hy : (R.switch g h.isSide).twist y.1 = true)
    (e : (R.switch g h.isSide).orderAt (R.switch g h.isSide).twist y = z) :
    h.flypedFrame.code.edge (Frame.numbering (h.place y, false)) =
      Frame.numbering (Frame.flip (h.place z), true) := by
  obtain ⟨k, rfl⟩ := mem_range_incl.2 hy
  rw [orderAt_incl] at e
  subst e
  rw [Frame.code_edge_numbering, Frame.otherEnd_false]
  refine congrArg (fun w => Frame.numbering (w, true)) ?_
  show (h.placeEquiv.permCongr (R.switch g h.isSide).frame.under).symm (h.placeEquiv k) = _
  show h.placeEquiv ((R.switch g h.isSide).frame.under.symm
    (h.placeEquiv.symm (h.placeEquiv k))) = _
  rw [Equiv.symm_apply_apply, frame_under_symm]
  exact h.place_flip (incl _ ((R.switch g h.isSide).order (R.switch g h.isSide).twist k))

/-- The code of the new system is the flyped code. -/
theorem isIso_code_flyped [Fintype (Mem (R.switch g h.isSide).twist)] :
    (R.switch g h.isSide).frame.code.IsIso h.flypedFrame.code := by
  let e : Mem (R.switch g h.isSide).twist ≃ Mem R.twist :=
    { toFun := fun b => (h.placeEquiv (b, false)).1
      invFun := fun c => (h.placeEquiv.symm (c, false)).1
      left_inv := fun b => by
        have : (h.placeEquiv (b, false)).1 =
            (h.placeEquiv (b, h.turned b.1)).1 := Subtype.ext <|
          (h.fst_place b.2).1.trans (h.fst_place (y := incl _ (b, h.turned b.1)) b.2).1.symm
        show (h.placeEquiv.symm ((h.placeEquiv (b, false)).1, false)).1 = b
        rw [this]
        have : ((h.placeEquiv (b, h.turned b.1)).1, false) = h.placeEquiv (b, h.turned b.1) :=
          Prod.ext rfl ((h.fst_place (y := incl _ (b, h.turned b.1)) b.2).2.trans
            (Bool.xor_self _)).symm
        rw [this, Equiv.symm_apply_apply]
      right_inv := fun c => by
        show (h.placeEquiv ((h.placeEquiv.symm (c, false)).1, false)).1 = c
        set w := h.placeEquiv.symm (c, false) with hw
        refine Subtype.ext ?_
        refine (h.fst_place (y := incl _ (w.1, false)) w.1.2).1.trans ?_
        have := congrArg (fun k => k.1.1) (h.placeEquiv.apply_symm_apply (c, false))
        exact ((h.fst_place (y := incl _ w) w.1.2).1.symm.trans this :) }
  refine (R.switch g h.isSide).frame.isIso_code e (fun b => h.turned b.1) fun k => ?_
  have hk : ∀ k : Mem (R.switch g h.isSide).twist × Bool,
      ((e k.1, xor k.2 (h.turned k.1.1)) : Mem R.twist × Bool) = h.placeEquiv k := fun k =>
    Prod.ext (Subtype.ext ((h.fst_place (y := incl _ (k.1, false)) k.1.2).1.trans
      (h.fst_place (y := incl _ k) k.1.2).1.symm)) (h.fst_place (y := incl _ k) k.1.2).2.symm
  rw [hk, hk]
  simp [flypedFrame, Equiv.permCongr_apply]

omit [Fintype (Mem R.twist)] in
/-- Where the common order leaves a side of the old arc, it reaches another arc. -/
theorem fst_orderAt_ne (hred : R.frame.IsReduced) (i : Bool) :
    (R.orderAt (R.withArc a') (a, i)).1 ≠ a ∧ ((R.orderAt (R.withArc a')).symm (a, i)).1 ≠ a := by
  have key : ∀ i l, R.orderAt (R.withArc a') (a, i) ≠ (a, l) := fun i l e => by
    have hg := h.apply_orderAt (a, i)
    rw [e] at hg
    obtain rfl : l = i := not_not.1 fun hn => by
      rw [Bool.eq_not_iff.2 hn, h.apply_not (.inl rfl)] at hg
      simp at hg
    refine h.bothOrder_out_ne hred l (incl_injective _ ?_)
    rw [← R.orderAt_incl]
    exact e
  refine ⟨fun e => key i _ (Prod.ext e rfl), fun e => ?_⟩
  exact key _ i ((congrArg _ (Prod.ext e rfl : (R.orderAt (R.withArc a')).symm (a, i) =
      (a, _))).symm.trans
    (Equiv.apply_symm_apply _ _))

omit [Fintype (Mem R.twist)] in
/-- The rule on the polygons left in place. -/
theorem switch_orderAt_false {y z : A × Bool} (hy : (R.switch g h.isSide).twist y.1 = true)
    (hg : g y = false) (hz : z.1 ≠ a) (e : R.orderAt (R.withArc a') y = z) :
    (R.switch g h.isSide).orderAt (R.switch g h.isSide).twist y = z :=
  orderAt_addArc_of_eq _ h.switch_twist_out h.withArc_iff' hy hz
    (by rw [h.orderAt_switch, hg]; exact e)

omit [Fintype (Mem R.twist)] in
/-- The rule on the polygons turned over. -/
theorem switch_orderAt_true {y z : A × Bool} (hy : (R.switch g h.isSide).twist y.1 = true)
    (hg : g y = true) (hz : z.1 ≠ a) (e : R.orderAt (R.withArc a') z = y) :
    (R.switch g h.isSide).orderAt (R.switch g h.isSide).twist y = z :=
  orderAt_addArc_of_eq _ h.switch_twist_out h.withArc_iff' hy hz
    (by rw [h.orderAt_switch, hg, ← e]; exact Equiv.symm_apply_apply _ _)

omit [Fintype (Mem R.twist)] in
/-- Across the old arc, from the polygons left in place to those turned over and back. -/
theorem switch_orderAt_across (hred : R.frame.IsReduced) :
    (R.switch g h.isSide).orderAt (R.switch g h.isSide).twist
        ((R.orderAt (R.withArc a')).symm (a, h.oldSide false)) =
        (R.orderAt (R.withArc a')).symm (a, h.oldSide true) ∧
      (R.switch g h.isSide).orderAt (R.switch g h.isSide).twist
        (R.orderAt (R.withArc a') (a, h.oldSide true)) =
        R.orderAt (R.withArc a') (a, h.oldSide false) := by
  have hu : R.withArc a' a = true := (R.withArc_iff a' a).2 (.inl h.twist_out)
  constructor
  · refine orderAt_addArc_of_added _ h.switch_twist_out h.withArc_iff' (i := h.oldSide false)
      ((h.mem_switch_iff _).2 ⟨(R.mem_orderAt_symm_iff _ _).2 hu, (h.fst_orderAt_ne hred _).2⟩)
      (h.fst_orderAt_ne hred _).2 ?_ ?_
    · rw [h.orderAt_switch, h.apply_orderAt_symm, h.apply_oldSide]
      exact Equiv.apply_symm_apply _ _
    · rw [h.orderAt_switch, h.not_oldSide, h.apply_oldSide]
      rfl
  · refine orderAt_addArc_of_added _ h.switch_twist_out h.withArc_iff' (i := h.oldSide true)
      ((h.mem_switch_iff _).2 ⟨(R.mem_orderAt_iff _ _).2 hu, (h.fst_orderAt_ne hred _).1⟩)
      (h.fst_orderAt_ne hred _).1 ?_ ?_
    · rw [h.orderAt_switch, h.apply_orderAt, h.apply_oldSide]
      exact Equiv.symm_apply_apply _ _
    · rw [h.orderAt_switch, h.not_oldSide, h.apply_oldSide]
      rfl

omit [Finite A] in
theorem slots_at_cut :
    Frame.numbering (Frame.flip ((⟨a, h.twist_out⟩ : Mem R.twist), h.oldSide false), true) =
        (Fintype.equivFin _ ⟨a, h.twist_out⟩, h.cutSlot) ∧
      Frame.numbering (((⟨a, h.twist_out⟩ : Mem R.twist), h.oldSide false), false) =
        (Fintype.equivFin _ ⟨a, h.twist_out⟩, h.cutSlot + 1) ∧
      Frame.numbering (Frame.flip ((⟨a, h.twist_out⟩ : Mem R.twist), h.oldSide true), true) =
        (Fintype.equivFin _ ⟨a, h.twist_out⟩, h.cutSlot + 2) ∧
      Frame.numbering (((⟨a, h.twist_out⟩ : Mem R.twist), h.oldSide true), false) =
        (Fintype.equivFin _ ⟨a, h.twist_out⟩, h.cutSlot + 3) := by
  simp only [Frame.flip_apply, Frame.numbering_apply, cutSlot,
    show h.oldSide true = !h.oldSide false from (h.not_oldSide false).symm]
  cases h.oldSide false <;> simp

/-- The exchange of two arcs is a flype. -/
theorem isFlype (hp : R.frame.code.IsPlanar) (hr : R.frame.code.IsReduced) :
    R.frame.code.IsFlype h.flypedFrame.code := by
  have hred := R.frame.isReduced_of_code hp hr
  obtain ⟨P, Q, hPQ, hother⟩ := h.exists_sides hred
  obtain ⟨C, hc, hk, hside, hCx, hCy⟩ := h.exists_flypeCut hp hr hPQ hother
  let σ := R.orderAt (R.withArc a')
  have hgP : ∀ b, g (P b) = b := fun b => (hPQ b).2.2.2.2.2.1
  have hgQ : ∀ b, g (Q b) = b := fun b => (hPQ b).2.2.2.2.2.2
  have hσP : ∀ b, σ (P b) = (a', h.newSide b) := fun b => (hPQ b).2.2.1
  have hσQ : ∀ b, σ (a', h.newSide b) = Q b := fun b => (hPQ b).2.2.2.1
  have hmem : ∀ y : A × Bool, R.twist y.1 = true → y.1 ≠ a →
      (R.switch g h.isSide).twist y.1 = true := fun y hy hne =>
    (h.mem_switch_iff _).2 ⟨(R.withArc_iff a' _).2 (.inl hy), hne⟩
  have hnew : (R.switch g h.isSide).twist a' = true :=
    (h.mem_switch_iff _).2 ⟨(R.withArc_iff a' a').2 (.inr rfl), h.ne.symm⟩
  obtain ⟨hk₀, hk₁, hk₂, hk₃⟩ := h.slots_at_cut
  have turnOver : ∀ k o, ((Frame.numbering (k, o)).1, 1 - (Frame.numbering (k, o)).2) =
      Frame.numbering (C := Mem R.twist) (k, !o) := fun k o => (Frame.numbering_not k o).symm
  have edgeD : ∀ y, R.twist y.1 = true →
      R.frame.code.edge (Frame.numbering (h.corner y, false)) =
        Frame.numbering (Frame.flip (h.corner (R.orderAt R.twist y)), true) := fun y hy => by
    rw [← h.whiteNext_corner hy, Frame.code_edge_numbering, Frame.otherEnd_false]
    simp [Frame.whiteNext]
    rfl
  have edgeD' : ∀ z w, R.frame.code.edge z = w → R.frame.code.edge w = z := fun z w e => by
    rw [← e, R.frame.code.edge_edge]
  -- an edge inside a side of the cut, from its white side
  have inner : ∀ (k l : Mem R.twist × Bool) (b : Bool), k.1.1 ≠ a → l.1.1 ≠ a →
      g (incl _ k) = b → g (incl _ l) = b →
      R.frame.code.edge (Frame.numbering (k, false)) = Frame.numbering (Frame.flip l, true) →
      (b = false → h.flypedFrame.code.edge (Frame.numbering (k, false)) =
        Frame.numbering (Frame.flip l, true)) ∧
      (b = true → h.flypedFrame.code.edge (Frame.numbering (Frame.flip l, false)) =
        Frame.numbering (k, true)) := by
    intro k l b hka hla hk' hl' he
    have hτ : R.orderAt R.twist (incl _ k) = incl _ l := by
      rw [R.frame.code_edge_numbering, Frame.otherEnd_false] at he
      have := Frame.numbering.injective he
      rw [R.orderAt_incl]
      simp only [Prod.mk.injEq, and_true, R.frame_under_symm] at this
      rw [Frame.flip.injective this]
    have hσ : σ (incl _ k) = incl _ l := by
      refine (hother _ k.1.2 fun b' e => ?_).trans hτ
      have hQ' := (hPQ b').2.2.2.2.1
      rw [← e, hτ] at hQ'
      have h₁ : g (incl _ l) = !b' := by rw [hQ', hgQ]
      rw [hl', ← hk', e, hgP] at h₁
      simp at h₁
    constructor
    · rintro rfl
      have := h.flypedFrame_edge (hmem _ k.1.2 hka)
        (h.switch_orderAt_false (hmem _ k.1.2 hka) hk' hla hσ)
      rwa [h.place_of_apply (y := incl _ k) k.1.2 hka, h.place_of_apply (y := incl _ l) l.1.2 hla,
        hk', hl', corner_incl, corner_incl] at this
    · rintro rfl
      have := h.flypedFrame_edge (hmem _ l.1.2 hla)
        (h.switch_orderAt_true (hmem _ l.1.2 hla) hl' hka hσ)
      rwa [h.place_of_apply (y := incl _ k) k.1.2 hka, h.place_of_apply (y := incl _ l) l.1.2 hla,
        hk', hl', corner_incl, corner_incl, if_pos rfl, if_pos rfl, Frame.flip_flip] at this
  -- the value of `g` at a slot off the crossing
  have sideOf : ∀ (k : Mem R.twist × Bool) (o : Bool),
      (Frame.numbering (k, o)).1 ≠ Fintype.equivFin _ ⟨a, h.twist_out⟩ →
      k.1.1 ≠ a ∧ ∀ i, g (k.1.1, i) = !h.cutSide (Frame.numbering (k, o)).1 := by
    intro k o hne
    obtain ⟨⟨b, hb⟩, i⟩ := k
    rw [Frame.numbering_apply] at hne ⊢
    have hba : b ≠ a := fun e => hne (by subst e; rfl)
    have hba' : b ≠ a' := fun e => by
      rw [e, h.twist_in] at hb
      exact Bool.false_ne_true hb
    exact ⟨hba, fun j => by simp [cutSide, h.apply_flip hba hba' j false]⟩
  refine C.isFlype (D' := h.flypedFrame.code) (ε := Equiv.refl _) hp rfl rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals simp only [hc, hside, hk]
  -- the side kept
  · intro z w hz hsz hw hsw he
    obtain ⟨⟨k, o⟩, rfl⟩ := (Frame.numbering (C := Mem R.twist)).surjective z
    obtain ⟨⟨l, o'⟩, rfl⟩ := (Frame.numbering (C := Mem R.twist)).surjective w
    obtain ⟨hka, hgk⟩ := sideOf k o hz
    obtain ⟨hla, hgl⟩ := sideOf l o' hw
    have ho := Frame.numbering.injective ((R.frame.code_edge_numbering _).symm.trans he)
    cases o
    · obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ ho
      have := (inner k (Frame.flip (R.frame.under.symm k)) false hka (by simpa using hla)
        ((hgk _).trans (by rw [hsz]; rfl)) ((hgl _).trans (by rw [hsw]; rfl))
        (by rw [Frame.flip_flip]; exact he)).1 rfl
      rw [Frame.flip_flip] at this
      exact this
    · obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ ho
      have := (inner (R.frame.under k) (Frame.flip k) false hla (by simpa using hka)
        ((hgl _).trans (by rw [hsw]; rfl)) ((hgk _).trans (by rw [hsz]; rfl))
        (by rw [Frame.flip_flip]; exact edgeD' _ _ he)).1 rfl
      rw [Frame.flip_flip] at this
      exact (congrArg _ this).symm.trans (h.flypedFrame.code.edge_edge _)
  -- the side turned over
  · intro z w hz hsz hw hsw he
    obtain ⟨⟨k, o⟩, rfl⟩ := (Frame.numbering (C := Mem R.twist)).surjective z
    obtain ⟨⟨l, o'⟩, rfl⟩ := (Frame.numbering (C := Mem R.twist)).surjective w
    obtain ⟨hka, hgk⟩ := sideOf k o hz
    obtain ⟨hla, hgl⟩ := sideOf l o' hw
    have ho := Frame.numbering.injective ((R.frame.code_edge_numbering _).symm.trans he)
    refine (congrArg h.flypedFrame.code.edge (turnOver k o)).trans
        (Eq.trans ?_ (turnOver l o').symm)
    cases o
    · obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ ho
      have := (inner k (Frame.flip (R.frame.under.symm k)) true hka (by simpa using hla)
        ((hgk _).trans (by rw [hsz]; rfl)) ((hgl _).trans (by rw [hsw]; rfl))
        (by rw [Frame.flip_flip]; exact he)).2 rfl
      rw [Frame.flip_flip] at this
      exact (congrArg _ this).symm.trans (h.flypedFrame.code.edge_edge _)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ ho
      have := (inner (R.frame.under k) (Frame.flip k) true hla (by simpa using hka)
        ((hgl _).trans (by rw [hsw]; rfl)) ((hgk _).trans (by rw [hsz]; rfl))
        (by rw [Frame.flip_flip]; exact edgeD' _ _ he)).2 rfl
      rw [Frame.flip_flip] at this
      exact this
  -- the four ends of the edges cut
  · intro hne
    rw [hCx] at hne ⊢
    obtain ⟨hQa, -⟩ := sideOf _ _ hne
    rw [h.corner_of_mem (hPQ false).2.1] at hQa
    have := h.flypedFrame_edge (y := (a', h.newSide false)) hnew
      (h.switch_orderAt_false hnew (h.apply_newSide _) hQa (hσQ false))
    rw [h.place_newSide, h.place_of_apply (hPQ false).2.1 hQa, hgQ, Bool.not_false, hk₃] at this
    exact (congrArg _ this).symm.trans (h.flypedFrame.code.edge_edge _)
  · intro hne
    rw [hCy] at hne ⊢
    obtain ⟨hPa, -⟩ := sideOf _ _ hne
    rw [h.corner_of_mem (hPQ false).1] at hPa
    have := h.flypedFrame_edge (hmem _ (hPQ false).1 hPa) (z := (a', h.newSide false))
      (h.switch_orderAt_false (hmem _ (hPQ false).1 hPa) (hgP _) h.ne.symm (hσP false))
    rw [h.place_newSide, h.place_of_apply (hPQ false).1 hPa, hgP, Bool.not_false, hk₂] at this
    exact this
  · have e : R.frame.code.edge C.x = Frame.numbering (h.corner (P true), false) := by
      rw [hCx]
      exact edgeD' _ _ ((edgeD _ (hPQ true).1).trans (by rw [(hPQ true).2.2.2.2.1]; rfl))
    intro hne
    rw [e] at hne ⊢
    obtain ⟨hPa, -⟩ := sideOf _ _ hne
    rw [h.corner_of_mem (hPQ true).1] at hPa
    have := h.flypedFrame_edge (y := (a', h.newSide true)) hnew
      (h.switch_orderAt_true hnew (h.apply_newSide _) hPa (hσP true))
    rw [h.place_newSide, h.place_of_apply (hPQ true).1 hPa, hgP, if_pos rfl, Frame.flip_flip,
      Bool.not_true, hk₁] at this
    exact (congrArg h.flypedFrame.code.edge (turnOver _ _)).trans
      ((congrArg _ this).symm.trans (h.flypedFrame.code.edge_edge _))
  · have e : R.frame.code.edge C.y = Frame.numbering (Frame.flip (h.corner (Q true)), true) := by
      rw [hCy]
      exact (edgeD _ (hPQ false).1).trans (by rw [(hPQ false).2.2.2.2.1]; rfl)
    intro hne
    rw [e] at hne ⊢
    obtain ⟨hQa, -⟩ := sideOf _ _ hne
    rw [Frame.flip_apply, h.corner_of_mem (hPQ true).2.1] at hQa
    have := h.flypedFrame_edge (hmem _ (hPQ true).2.1 hQa) (z := (a', h.newSide true))
      (h.switch_orderAt_true (hmem _ (hPQ true).2.1 hQa) (hgQ _) h.ne.symm (hσQ true))
    rw [h.place_newSide, h.place_of_apply (hPQ true).2.1 hQa, hgQ, if_pos rfl, Bool.not_true,
      show (⟨a, h.twist_out⟩, h.oldSide false) = ((⟨a, h.twist_out⟩ : Mem R.twist), h.oldSide false)
        from rfl, hk₀] at this
    exact (congrArg h.flypedFrame.code.edge (turnOver _ _)).trans this
  -- across the crossing
  intro j hj
  obtain ⟨hτ₁, hτ₂⟩ := h.switch_orderAt_across hred
  have hu : R.withArc a' a = true := (R.withArc_iff a' a).2 (.inl h.twist_out)
  have hcorner : ∀ i, h.corner (a, i) = ((⟨a, h.twist_out⟩ : Mem R.twist), i) := fun i =>
    h.corner_of_mem h.twist_out
  -- the edge into a side at the old arc, and out of one
  have before : ∀ b, R.twist (σ.symm (a, h.oldSide b)).1 = true →
      R.frame.code.edge (Frame.numbering
          (Frame.flip ((⟨a, h.twist_out⟩ : Mem R.twist), h.oldSide b), true)) =
        Frame.numbering (h.corner (σ.symm (a, h.oldSide b)), false) := fun b hb => by
    refine edgeD' _ _ ((edgeD _ hb).trans ?_)
    rw [← hother _ hb fun b' e => h.ne ?_, Equiv.apply_symm_apply, hcorner]
    exact congrArg Prod.fst ((σ.apply_symm_apply _).symm.trans ((congrArg σ e).trans (hσP b')))
  have after : ∀ b, R.twist (σ (a, h.oldSide b)).1 = true →
      R.frame.code.edge (Frame.numbering (((⟨a, h.twist_out⟩ : Mem R.twist), h.oldSide b), false)) =
        Frame.numbering (Frame.flip (h.corner (σ (a, h.oldSide b))), true) := fun b hb => by
    have hσ : σ (a, h.oldSide b) = R.orderAt R.twist (a, h.oldSide b) := by
      refine hother _ h.twist_out fun b' e => ?_
      rw [e, hσP, h.twist_in] at hb
      exact Bool.false_ne_true hb
    rw [hσ, ← hcorner]
    exact edgeD _ h.twist_out
  have side : ∀ (k : Mem R.twist × Bool) (o : Bool), g (incl _ (slotCorner (k, o))) = false →
      Frame.numbering (k, o) ≠ R.frame.code.edge C.x ∧
        Frame.numbering (k, o) ≠ R.frame.code.edge C.y := fun k o hg => by
    have := h.inSide_numbering (k, o)
    rw [hg, ← hc, ← hk, ← hside] at this
    exact ⟨fun e => by rw [e, C.inSide_edge_x] at this; simp at this,
      fun e => by rw [e, C.inSide_edge_y] at this; simp at this⟩
  have side' : ∀ (k : Mem R.twist × Bool) (o : Bool), g (incl _ (slotCorner (k, o))) = true →
      Frame.numbering (k, o) ≠ C.x ∧ Frame.numbering (k, o) ≠ C.y := fun k o hg => by
    have := h.inSide_numbering (k, o)
    rw [hg, ← hc, ← hk, ← hside] at this
    exact ⟨fun e => by rw [e, C.inSide_x] at this; simp at this,
      fun e => by rw [e, C.inSide_y] at this; simp at this⟩
  have old : ∀ {y : A × Bool}, R.withArc a' y.1 = true → y.1 ≠ a → R.twist y.1 ≠ true →
      y = (a', h.newSide (g y)) := fun {y} hy _ hn => by
    obtain ⟨b, i⟩ := y
    obtain rfl : b = a' := ((R.withArc_iff a' b).1 hy).resolve_left hn
    exact congrArg (Prod.mk b) (h.eq_newSide i)
  have hs₀ : (C.c, C.k) = Frame.numbering
      (Frame.flip ((⟨a, h.twist_out⟩ : Mem R.twist), h.oldSide false), true) := by
    rw [hc, hk]; exact hk₀.symm
  have hs₁ : (C.c, C.k + 1) = Frame.numbering
      (((⟨a, h.twist_out⟩ : Mem R.twist), h.oldSide false), false) := by
    rw [hc, hk]; exact hk₁.symm
  have hs₂ : (C.c, C.k + 2) = Frame.numbering
      (Frame.flip ((⟨a, h.twist_out⟩ : Mem R.twist), h.oldSide true), true) := by
    rw [hc, hk]; exact hk₂.symm
  have hs₃ : (C.c, C.k + 3) = Frame.numbering
      (((⟨a, h.twist_out⟩ : Mem R.twist), h.oldSide true), false) := by
    rw [hc, hk]; exact hk₃.symm
  have reachIn₀ : C.reachIn (R.frame.code.edge (C.c, C.k)) =
      Frame.numbering (h.place (σ.symm (a, h.oldSide false)), false) := by
    have hp' : R.withArc a' (σ.symm (a, h.oldSide false)).1 = true :=
      (R.mem_orderAt_symm_iff _ _).2 hu
    have hg : g (σ.symm (a, h.oldSide false)) = false :=
      (h.apply_orderAt_symm _).trans (h.apply_oldSide _)
    have hne := (h.fst_orderAt_ne hred (h.oldSide false)).2
    rw [hs₀]
    by_cases ht : R.twist (σ.symm (a, h.oldSide false)).1 = true
    · rw [before _ ht, h.place_of_apply ht hne, hg]
      obtain ⟨e₁, e₂⟩ := side (h.corner (σ.symm (a, h.oldSide false))) false (by
        simp only [slotCorner, Bool.false_eq_true, if_false, h.corner_of_mem ht]; exact hg)
      exact (if_neg e₁).trans (if_neg e₂)
    · have e := old hp' hne ht
      rw [hg] at e
      have hx : C.x = Frame.numbering
          (Frame.flip ((⟨a, h.twist_out⟩ : Mem R.twist), h.oldSide false), true) := by
        rw [hCx, ← hσQ, ← e, Equiv.apply_symm_apply, hcorner]
      rw [← hx, e, h.place_newSide, Bool.not_false, hk₃]
      simp [UnorientedDiagram.FlypeCut.reachIn, hc, hk]
      rfl
  have reachOut₀ : C.reachOut (R.frame.code.edge (C.c, C.k + 2)) =
      Frame.numbering (Frame.flip (h.place (σ.symm (a, h.oldSide true))), true) := by
    have hp' : R.withArc a' (σ.symm (a, h.oldSide true)).1 = true :=
      (R.mem_orderAt_symm_iff _ _).2 hu
    have hg : g (σ.symm (a, h.oldSide true)) = true :=
      (h.apply_orderAt_symm _).trans (h.apply_oldSide _)
    have hne := (h.fst_orderAt_ne hred (h.oldSide true)).2
    rw [hs₂]
    by_cases ht : R.twist (σ.symm (a, h.oldSide true)).1 = true
    · rw [before _ ht, h.place_of_apply ht hne, hg, if_pos rfl, Frame.flip_flip]
      obtain ⟨e₁, e₂⟩ := side' (h.corner (σ.symm (a, h.oldSide true))) false (by
        simp only [slotCorner, Bool.false_eq_true, if_false, h.corner_of_mem ht]; exact hg)
      exact ((if_neg e₁).trans (if_neg e₂)).trans (turnOver _ false)
    · have e := old hp' hne ht
      rw [hg] at e
      have hy : R.frame.code.edge (Frame.numbering
          (Frame.flip ((⟨a, h.twist_out⟩ : Mem R.twist), h.oldSide true), true)) = C.y := by
        refine edgeD' _ _ ?_
        rw [hCy, edgeD _ (hPQ false).1, (hPQ false).2.2.2.2.1, Bool.not_false, ← hσQ, ← e,
          Equiv.apply_symm_apply, hcorner]
      rw [hy, e, h.place_newSide, Bool.not_true, hk₀]
      simp [UnorientedDiagram.FlypeCut.reachOut, hc, hk, (C.x_ne_y hp).symm]
      rfl
  have reachIn₁ : C.reachIn (R.frame.code.edge (C.c, C.k + 1)) =
      Frame.numbering (Frame.flip (h.place (σ (a, h.oldSide false))), true) := by
    have hp' : R.withArc a' (σ (a, h.oldSide false)).1 = true := (R.mem_orderAt_iff _ _).2 hu
    have hg : g (σ (a, h.oldSide false)) = false :=
      (h.apply_orderAt _).trans (h.apply_oldSide _)
    have hne := (h.fst_orderAt_ne hred (h.oldSide false)).1
    rw [hs₁]
    by_cases ht : R.twist (σ (a, h.oldSide false)).1 = true
    · rw [after _ ht, h.place_of_apply ht hne, hg]
      obtain ⟨e₁, e₂⟩ := side (Frame.flip (h.corner (σ (a, h.oldSide false)))) true (by
        simp only [slotCorner, if_true, Frame.flip_flip, h.corner_of_mem ht]; exact hg)
      exact (if_neg e₁).trans (if_neg e₂)
    · have e := old hp' hne ht
      rw [hg] at e
      have hy : C.y = Frame.numbering (((⟨a, h.twist_out⟩ : Mem R.twist), h.oldSide false),
          false) := by
        rw [hCy, show P false = (a, h.oldSide false) from σ.injective ((hσP false).trans e.symm),
          hcorner]
      have hxy : R.frame.code.edge C.y ≠ R.frame.code.edge C.x := fun e =>
        C.x_ne_y hp (R.frame.code.edge.injective e).symm
      rw [← hy, e, h.place_newSide, Bool.not_false, hk₂]
      simp [UnorientedDiagram.FlypeCut.reachIn, hc, hk, hxy]
      rfl
  have reachOut₁ : C.reachOut (R.frame.code.edge (C.c, C.k + 3)) =
      Frame.numbering (h.place (σ (a, h.oldSide true)), false) := by
    have hp' : R.withArc a' (σ (a, h.oldSide true)).1 = true := (R.mem_orderAt_iff _ _).2 hu
    have hg : g (σ (a, h.oldSide true)) = true :=
      (h.apply_orderAt _).trans (h.apply_oldSide _)
    have hne := (h.fst_orderAt_ne hred (h.oldSide true)).1
    rw [hs₃]
    by_cases ht : R.twist (σ (a, h.oldSide true)).1 = true
    · rw [after _ ht, h.place_of_apply ht hne, hg, if_pos rfl]
      obtain ⟨e₁, e₂⟩ := side' (Frame.flip (h.corner (σ (a, h.oldSide true)))) true (by
        simp only [slotCorner, if_true, Frame.flip_flip, h.corner_of_mem ht]; exact hg)
      exact ((if_neg e₁).trans (if_neg e₂)).trans (turnOver _ true)
    · have e := old hp' hne ht
      rw [hg] at e
      have hP : P true = (a, h.oldSide true) := σ.injective ((hσP true).trans e.symm)
      have hx : R.frame.code.edge (Frame.numbering
          (((⟨a, h.twist_out⟩ : Mem R.twist), h.oldSide true), false)) = C.x := by
        rw [hCx, ← hcorner, ← hP, edgeD _ (hPQ true).1, (hPQ true).2.2.2.2.1, Bool.not_true]
      rw [hx, e, h.place_newSide, Bool.not_true, hk₁]
      simp [UnorientedDiagram.FlypeCut.reachOut, hc, hk]
      rfl
  rcases hj with rfl | rfl
  · rw [← hk, ← hc, reachIn₀, reachOut₀]
    exact h.flypedFrame_edge ((h.mem_switch_iff _).2 ⟨(R.mem_orderAt_symm_iff _ _).2 hu,
      (h.fst_orderAt_ne hred _).2⟩) hτ₁
  · rw [← hk, ← hc, reachIn₁, show C.k + 1 + 2 = C.k + 3 by rw [add_assoc]; rfl, reachOut₁]
    have := h.flypedFrame_edge ((h.mem_switch_iff _).2 ⟨(R.mem_orderAt_iff _ _).2 hu,
      (h.fst_orderAt_ne hred _).1⟩) hτ₂
    exact (congrArg _ this).symm.trans (h.flypedFrame.code.edge_edge _)

end Ribbon.IsExchange

end Canon.Flyping
