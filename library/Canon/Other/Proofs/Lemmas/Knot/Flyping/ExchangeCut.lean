import Canon.Other.Proofs.Lemmas.Knot.Flyping.Cut
import Canon.Other.Proofs.Lemmas.Knot.Flyping.OrderAt
import Canon.Other.Proofs.Lemmas.Knot.Flyping.ReducedCode

/-!
# The cut of an exchange

When turning over some polygons untwists an arc `a` of a system and twists an arc `a'` beside it,
the code of the system has a cut: the circle runs through the crossing `a` and along `a'`. The
polygons left in place are on the side of the cut.
-/

open Function

namespace Canon.Flyping

namespace Frame

variable {C : Type*} [Fintype C] (F : Frame C)

theorem numbering_apply (c : C) (i o : Bool) : numbering ((c, i), o) =
    (Fintype.equivFin C c, if o then (if i then 3 else 1) else (if i then 2 else 0)) := by
  cases i <;> cases o <;> rfl

theorem numbering_flip (k : C × Bool) (o : Bool) :
    numbering (flip k, o) = ((numbering (k, o)).1, (numbering (k, o)).2 + 2) := by
  obtain ⟨c, i⟩ := k
  cases i <;> cases o <;> exact Prod.ext rfl (by simp [numbering_apply])

theorem numbering_not (k : C × Bool) (o : Bool) :
    numbering (k, !o) = ((numbering (k, o)).1, 1 - (numbering (k, o)).2) := by
  obtain ⟨c, i⟩ := k
  cases i <;> cases o <;> exact Prod.ext rfl (by simp [numbering_apply])

theorem turn_numbering_false (k : C × Bool) :
    F.code.turn (numbering (k, false)) = numbering (k, true) := by
  obtain ⟨c, i⟩ := k
  cases i <;> exact Prod.ext rfl (by simp [numbering_apply, UnorientedDiagram.turn])

theorem turn_numbering_true (k : C × Bool) :
    F.code.turn (numbering (k, true)) = numbering (flip k, false) := by
  obtain ⟨c, i⟩ := k
  cases i <;> exact Prod.ext rfl (by simp [numbering_apply, UnorientedDiagram.turn])

/-- What is unchanged along the edges and across the crossings of a connected code is constant. -/
theorem eq_of_isConnected_code (hc : F.code.IsConnected) {α : Type*} (φ : C × Bool → α)
    (hu : ∀ k, φ (F.under k) = φ k) (hf : ∀ k, φ (flip k) = φ k) (k l : C × Bool) :
    φ k = φ l := by
  let ζ : Fin F.code.numCrossings × Fin 4 → α := fun z => φ (numbering.symm z).1
  have hζ : ∀ k o, ζ (numbering (k, o)) = φ k := fun k o =>
    congrArg (fun w => φ w.1) (numbering.symm_apply_apply (k, o))
  have hedge : ∀ z, ζ (F.code.edge z) = ζ z := fun z => by
    obtain ⟨⟨k, o⟩, rfl⟩ := (numbering (C := C)).surjective z
    rw [code_edge_numbering]
    cases o
    · exact (hζ _ _).trans ((hu (F.under.symm k)).symm.trans
        ((congrArg φ (F.under.apply_symm_apply k)).trans (hζ k false).symm))
    · exact (hζ _ _).trans ((hu k).trans (hζ _ _).symm)
  have hturn : ∀ z, ζ (F.code.turn z) = ζ z := fun z => by
    obtain ⟨⟨k, o⟩, rfl⟩ := (numbering (C := C)).surjective z
    cases o
    · rw [turn_numbering_false, hζ, hζ]
    · rw [turn_numbering_true, hζ, hζ]
      exact hf k
  have h1 : Nat.card (Quotient F.code.pieceSetoid) = 1 := by
    rw [← numClassesUnder_eq_card_quotient F.code.edge.injective F.code.turn_injective]
    exact hc
  obtain ⟨hs, -⟩ := Nat.card_eq_one_iff_unique.1 h1
  have hle : F.code.pieceSetoid ≤ Setoid.ker ζ := by
    refine Setoid.eqvGen_le ?_
    rintro x y (rfl | rfl)
    exacts [(hedge x).symm, (hturn x).symm]
  have := hle (Quotient.exact (hs.elim
    (Quotient.mk F.code.pieceSetoid (numbering (k, false)))
    (Quotient.mk F.code.pieceSetoid (numbering (l, false)))))
  exact (hζ k false).symm.trans ((this : ζ _ = ζ _).trans (hζ l false))

/-- The black face and the white face of a slot. -/
theorem faceAt_eq_of_sameCycle {k l : C × Bool} (o : Bool)
    (h : (if o then F.under else F.whiteNext).SameCycle k l) :
    F.code.faceAt (numbering (k, o)) = F.code.faceAt (numbering (l, o)) := by
  obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
  clear h
  rw [Equiv.Perm.coe_pow]
  induction n with
  | zero => rfl
  | succ n ih =>
    refine ih.trans ?_
    rw [iterate_succ_apply']
    refine (F.code.faceAt_turn_edge _).symm.trans
      ((congrArg F.code.faceAt (F.turn_edge_numbering _ o)).trans ?_)
    cases o <;> rfl

end Frame

namespace Ribbon.IsExchange

variable {A : Type} [Finite A] {R : Ribbon A} {g : A × Bool → Bool} {a a' : A}
  (h : R.IsExchange g a a')

/-- The side of the new arc with a given value. -/
def newSide (_ : R.IsExchange g a a') (b : Bool) : Bool := xor b (g (a', false))

/-- The side of the old arc with a given value. -/
def oldSide (_ : R.IsExchange g a a') (b : Bool) : Bool := xor b (g (a, false))

include h

omit [Finite A] in
theorem apply_newSide (b : Bool) : g (a', h.newSide b) = b := by
  have := h.apply_not (.inr rfl) false
  revert this
  cases b <;> cases h0 : g (a', false) <;> simp [newSide, h0]

omit [Finite A] in
theorem apply_oldSide (b : Bool) : g (a, h.oldSide b) = b := by
  have := h.apply_not (.inl rfl) false
  revert this
  cases b <;> cases h0 : g (a, false) <;> simp [oldSide, h0]

omit [Finite A] in
theorem not_oldSide (b : Bool) : (!h.oldSide b) = h.oldSide (!b) := by
  cases b <;> cases g (a, false) <;> simp [oldSide]

omit [Finite A] in
theorem not_newSide (b : Bool) : (!h.newSide b) = h.newSide (!b) := by
  cases b <;> cases g (a', false) <;> simp [newSide]

omit [Finite A] in
theorem eq_newSide (i : Bool) : i = h.newSide (g (a', i)) := by
  have := h.apply_not (.inr rfl) false
  revert this
  cases i <;> cases h0 : g (a', false) <;> simp_all [newSide]

/-- A side as a corner of the code, with the new arc at the old one's place. -/
noncomputable def corner (x : A × Bool) : Mem R.twist × Bool :=
  open Classical in
  if hx : R.twist x.1 = true then (⟨x.1, hx⟩, x.2) else (⟨a, h.twist_out⟩, x.2)

omit [Finite A] in
theorem corner_incl (k : Mem R.twist × Bool) : h.corner (incl _ k) = k :=
  dif_pos k.1.2

omit [Finite A] in
theorem corner_of_mem {x : A × Bool} (hx : R.twist x.1 = true) :
    h.corner x = (⟨x.1, hx⟩, x.2) :=
  dif_pos hx

theorem whiteNext_corner {x : A × Bool} (hx : R.twist x.1 = true) :
    R.frame.whiteNext (h.corner x) = h.corner (R.orderAt R.twist x) := by
  obtain ⟨k, rfl⟩ := mem_range_incl.2 hx
  rw [R.orderAt_incl, corner_incl, corner_incl, frame_whiteNext]

/-- The ends of the new arc among the sides of the system, by their values: `P b` comes before
it and `Q b` after it. -/
theorem exists_sides (hred : R.frame.IsReduced) : ∃ P Q : Bool → A × Bool,
    (∀ b, R.twist (P b).1 = true ∧ R.twist (Q b).1 = true ∧
      R.orderAt (R.withArc a') (P b) = (a', h.newSide b) ∧
      R.orderAt (R.withArc a') (a', h.newSide b) = Q b ∧
      R.orderAt R.twist (P b) = Q (!b) ∧ g (P b) = b ∧ g (Q b) = b) ∧
    ∀ x, R.twist x.1 = true → (∀ b, x ≠ P b) →
      R.orderAt (R.withArc a') x = R.orderAt R.twist x := by
  obtain ⟨P, Q, h₁, h₂⟩ := h.exists_ends hred
  refine ⟨fun b => incl _ (P (h.newSide b)), fun b => incl _ (Q (h.newSide b)), fun b => ?_,
    fun x hx hP => ?_⟩
  · obtain ⟨e₁, e₂, e₃, e₄, e₅⟩ := h₁ (h.newSide b)
    have hu : ∀ k, incl R.twist k = incl _ (toLarger (R.withArc_iff a') k) := fun _ => rfl
    have ha : ∀ j, (a', j) = incl _ (addedSide (R.withArc_iff a') j) := fun _ => rfl
    refine ⟨(P _).1.2, (Q _).1.2, ?_, ?_, ?_, e₄.trans (h.apply_newSide b),
      e₅.trans (h.apply_newSide b)⟩
    all_goals dsimp only
    · rw [hu, ha, R.orderAt_incl, e₁]
    · rw [hu, ha, R.orderAt_incl, e₂]
    · rw [R.orderAt_incl, e₃, h.not_newSide]
  · obtain ⟨k, rfl⟩ := mem_range_incl.2 hx
    have e := h₂ k fun i hi => hP (g (a', i))
      (by rw [hi]; exact congrArg (fun l => incl _ (P l)) (h.eq_newSide i))
    rw [show incl R.twist k = incl _ (toLarger (R.withArc_iff a') k) from rfl, R.orderAt_incl, e]
    exact (R.orderAt_incl _ _).symm

/-- On its side, the side after the new arc runs on to the side before it. -/
theorem sameCycle_ends {P Q : Bool → A × Bool}
    (hPQ : ∀ b, R.orderAt (R.withArc a') (P b) = (a', h.newSide b) ∧
      R.orderAt (R.withArc a') (a', h.newSide b) = Q b ∧ g (P b) = b ∧ g (Q b) = b)
    (hother : ∀ x, R.twist x.1 = true → (∀ b, x ≠ P b) →
      R.orderAt (R.withArc a') x = R.orderAt R.twist x)
    (b : Bool) (hQ : R.twist (Q b).1 = true) :
    R.frame.whiteNext.SameCycle (h.corner (Q b)) (h.corner (P b)) := by
  have hc : (R.orderAt (R.withArc a')).SameCycle (Q b) (P b) := by
    rw [← (hPQ b).2.1, ← (hPQ b).1]
    exact Equiv.Perm.sameCycle_apply_left.2 (Equiv.Perm.sameCycle_apply_left.2 (.refl _ _))
  have hg : g (Q b) = b := (hPQ b).2.2.2
  obtain ⟨n, hn⟩ := hc.exists_nat_pow_eq
  rw [Equiv.Perm.coe_pow] at hn
  generalize Q b = x at hQ hn hg
  induction n generalizing x with
  | zero => rw [show x = P b from hn]
  | succ n ih =>
    by_cases hx : x = P b
    · rw [hx]
    have hP : ∀ b', x ≠ P b' := fun b' e => by
      have hb : b' = b := by rw [← (hPQ b').2.2.1, ← e, hg]
      exact hx (hb ▸ e)
    have e := hother x hQ hP
    rw [iterate_succ_apply] at hn
    have := ih (R.orderAt (R.withArc a') x) (by rw [e]; exact (R.mem_orderAt_iff _ _).2 hQ) hn
      ((h.apply_orderAt x).trans hg)
    rw [e, ← h.whiteNext_corner hQ] at this
    exact Equiv.Perm.sameCycle_apply_left.1 this

omit [Finite A] in
/-- At the old arc the two edges on the side leave for the polygons left in place. -/
theorem apply_eq_false_iff (i : Bool) : g (a, i) = false ↔ i = h.oldSide false := by
  have h₁ := h.apply_oldSide false
  have h₂ := h.apply_oldSide true
  rw [← Bool.not_false, ← h.not_oldSide] at h₂
  revert h₁ h₂
  cases i <;> cases h.oldSide false <;> simp_all

/-- The corner whose white side a slot is on. -/
def slotCorner (z : (Mem R.twist × Bool) × Bool) : Mem R.twist × Bool :=
  if z.2 then Frame.flip z.1 else z.1

variable [Fintype (Mem R.twist)]

/-- The slot that opens the side of the cut at the old arc. -/
noncomputable def cutSlot : Fin 4 :=
  if h.oldSide true then 3 else 1

/-- The crossings of the polygons left in place. -/
noncomputable def cutSide (_ : R.IsExchange g a a') (d : Fin (Fintype.card (Mem R.twist))) :
    Bool :=
  !g (((Fintype.equivFin (Mem R.twist)).symm d).1, false)

theorem inSide_numbering (z : (Mem R.twist × Bool) × Bool) :
    R.frame.code.inSide (Fintype.equivFin (Mem R.twist) ⟨a, h.twist_out⟩) h.cutSlot h.cutSide
      (Frame.numbering z) = !g (incl _ (slotCorner z)) := by
  obtain ⟨⟨⟨b, hb⟩, i⟩, o⟩ := z
  rw [Frame.numbering_apply]
  unfold UnorientedDiagram.inSide
  dsimp only
  by_cases hba : b = a
  · subst hba
    refine (if_pos rfl).trans ?_
    have h₁ := h.apply_eq_false_iff i
    have h₂ := h.apply_eq_false_iff (!i)
    simp only [cutSlot, slotCorner, incl, Frame.flip_apply,
      show h.oldSide true = !h.oldSide false from (h.not_oldSide false).symm]
    generalize h.oldSide false = j at h₁ h₂
    cases i <;> cases o <;> cases j <;> simp at h₁ h₂ <;> simp [h₁, h₂]
  · refine (if_neg fun e => hba (congrArg Subtype.val ((Fintype.equivFin (Mem R.twist)).injective
      (show (Fintype.equivFin (Mem R.twist)) ⟨b, hb⟩ = _ from e)))).trans ?_
    have hb' : b ≠ a' := fun e => by
      rw [e, h.twist_in] at hb
      exact Bool.false_ne_true hb
    simp only [cutSide, Equiv.symm_apply_apply]
    cases o <;> simp [slotCorner, incl] <;> exact h.apply_flip hba hb' _ _

/-- The cut through the old arc and along the new one. -/
theorem exists_flypeCut (hp : R.frame.code.IsPlanar) (hr : R.frame.code.IsReduced)
    {P Q : Bool → A × Bool}
    (hPQ : ∀ b, R.twist (P b).1 = true ∧ R.twist (Q b).1 = true ∧
      R.orderAt (R.withArc a') (P b) = (a', h.newSide b) ∧
      R.orderAt (R.withArc a') (a', h.newSide b) = Q b ∧
      R.orderAt R.twist (P b) = Q (!b) ∧ g (P b) = b ∧ g (Q b) = b)
    (hother : ∀ x, R.twist x.1 = true → (∀ b, x ≠ P b) →
      R.orderAt (R.withArc a') x = R.orderAt R.twist x) :
    ∃ C : R.frame.code.FlypeCut, C.c = Fintype.equivFin (Mem R.twist) ⟨a, h.twist_out⟩ ∧
      C.k = h.cutSlot ∧ C.side = h.cutSide ∧
      C.x = Frame.numbering (Frame.flip (h.corner (Q false)), true) ∧
      C.y = Frame.numbering (h.corner (P false), false) := by
  classical
  have hred := R.frame.isReduced_of_code hp hr
  have hτ : ∀ b, R.frame.whiteNext (h.corner (P b)) = h.corner (Q (!b)) := fun b => by
    rw [h.whiteNext_corner (hPQ b).1, (hPQ b).2.2.2.2.1]
  have hE : ∀ b, R.frame.code.edge (Frame.numbering (h.corner (P b), false)) =
      Frame.numbering (Frame.flip (h.corner (Q (!b))), true) := fun b => by
    rw [Frame.code_edge_numbering, Frame.otherEnd_false, R.frame_under_symm,
      ← R.frame_whiteNext, hτ]
  have hgP : ∀ b, g (incl _ (h.corner (P b))) = b := fun b => by
    rw [h.corner_of_mem (hPQ b).1]; exact (hPQ b).2.2.2.2.2.1
  have hgQ : ∀ b, g (incl _ (h.corner (Q b))) = b := fun b => by
    rw [h.corner_of_mem (hPQ b).2.1]; exact (hPQ b).2.2.2.2.2.2
  have hstep : ∀ k, g (incl _ (R.frame.whiteNext k)) ≠ g (incl _ k) ↔
      ∃ b, k = h.corner (P b) := fun k => by
    constructor
    · intro hk
      by_contra hn
      refine hk ?_
      have e := hother (incl _ k) k.1.2 fun b hb => hn ⟨b, by rw [← hb, corner_incl]⟩
      rw [R.frame_whiteNext, ← R.orderAt_incl, ← e, h.apply_orderAt]
    · rintro ⟨b, rfl⟩
      rw [hτ, hgQ, hgP]
      cases b <;> simp
  let c := Fintype.equivFin (Mem R.twist) ⟨a, h.twist_out⟩
  let c₁ : Mem R.twist × Bool := (⟨a, h.twist_out⟩, h.oldSide true)
  have hslot : Frame.numbering (c₁, true) = (c, h.cutSlot) := Frame.numbering_apply _ _ _
  have hslot₂ : Frame.numbering (Frame.flip c₁, true) = (c, h.cutSlot + 2) := by
    rw [Frame.numbering_flip, hslot]
  have face : ∀ i j, g (a, !i) = g (a', j) →
      R.frame.under.SameCycle (⟨a, h.twist_out⟩, i) (Frame.flip (h.corner (Q (g (a', j))))) := by
    intro i j hij
    have hP' : ∀ l, h.newSide (g (a', l)) = l := fun l => (h.eq_newSide l).symm
    refine h.sameCycle_face hred (P := fun l => h.corner (P (g (a', l))))
      (Q := fun l => h.corner (Q (g (a', l)))) (fun l => ⟨?_, hgP _, hgQ _⟩) (fun k hk => ?_) hij
    · rw [← R.frame_whiteNext, hτ, h.apply_not (.inr rfl)]
    · rw [← R.frame_whiteNext]
      by_contra hc
      obtain ⟨b, rfl⟩ := (hstep k).1 hc
      exact hk (h.newSide b) (by rw [h.apply_newSide])
  refine ⟨
    { c := c
      k := h.cutSlot
      side := h.cutSide
      x := Frame.numbering (Frame.flip (h.corner (Q false)), true)
      y := Frame.numbering (h.corner (P false), false)
      inSide_x := by rw [h.inSide_numbering]; simp [slotCorner, hgQ, -Frame.flip_apply,
        Frame.flip_flip]
      inSide_y := by rw [h.inSide_numbering]; simp [slotCorner, hgP]
      cut_iff := fun z => ?_
      faceAt_x := ?_
      faceAt_turn_x := ?_
      faceAt_turn_y := ?_
      faceAt_ne := fun e => hp.not_faceSetoid_opposite (hr c) h.cutSlot (Quotient.exact e) },
    rfl, rfl, rfl, rfl, rfl⟩
  · have hx : R.frame.code.edge (Frame.numbering (Frame.flip (h.corner (Q false)), true)) =
        Frame.numbering (h.corner (P true), false) := by
      exact (congrArg R.frame.code.edge (hE true)).symm.trans (R.frame.code.edge_edge _)
    rw [hx, hE false]
    obtain ⟨⟨k, o⟩, rfl⟩ := (Frame.numbering (C := Mem R.twist)).surjective z
    rw [R.frame.code_edge_numbering, h.inSide_numbering, h.inSide_numbering]
    have hn : ∀ u v : (Mem R.twist × Bool) × Bool,
        (Eq (α := Fin R.frame.code.numCrossings × Fin 4) (Frame.numbering u) (Frame.numbering v)) ↔
          u = v := fun u v => Frame.numbering.injective.eq_iff
    simp only [ne_eq, Bool.not_inj_iff, hn, Prod.mk.injEq, Bool.not_false]
    cases o
    · have e : slotCorner (R.frame.otherEnd (k, false)) = R.frame.whiteNext k := by
        simp [slotCorner, Frame.whiteNext]
      rw [e, show slotCorner (k, false) = k from rfl]
      refine (hstep k).trans ?_
      simp [Bool.exists_bool]
    · have e : slotCorner (R.frame.otherEnd (k, true)) = R.frame.under k := rfl
      have e' : slotCorner (k, true) = R.frame.whiteNext (R.frame.under k) := by
        rw [R.frame_whiteNext, R.order_under]; rfl
      rw [e, e']
      refine Iff.trans ⟨Ne.symm, Ne.symm⟩ ((hstep _).trans ?_)
      have hl : ∀ b, R.frame.under k = h.corner (P b) ↔
          k = Frame.flip (h.corner (Q (!b))) := fun b => by
        rw [← hτ b, R.frame_whiteNext, ← R.frame.whiteNext.injective.eq_iff, R.frame_whiteNext,
          R.order_under]
        constructor
        · intro e; rw [← e, Frame.flip_flip]
        · intro e; rw [e, Frame.flip_flip]
      simp [Bool.exists_bool, hl, or_comm]
  · refine Eq.trans (R.frame.faceAt_eq_of_sameCycle true ?_).symm
      (congrArg R.frame.code.faceAt hslot)
    have := face (h.oldSide true) (h.newSide false)
      (by rw [h.apply_newSide, h.not_oldSide, h.apply_oldSide]; rfl)
    rwa [h.apply_newSide] at this
  · rw [R.frame.turn_numbering_true, Frame.flip_flip]
    exact R.frame.faceAt_eq_of_sameCycle false (h.sameCycle_ends (fun b => ⟨(hPQ b).2.2.1,
      (hPQ b).2.2.2.1, (hPQ b).2.2.2.2.2⟩) hother false (hPQ false).2.1)
  · rw [R.frame.turn_numbering_false]
    refine Eq.trans (R.frame.faceAt_eq_of_sameCycle true ?_) (congrArg R.frame.code.faceAt hslot₂)
    have := face (h.oldSide false) (h.newSide true)
      (by rw [h.apply_newSide, h.not_oldSide, h.apply_oldSide]; rfl)
    rw [h.apply_newSide] at this
    have e : R.frame.under (Frame.flip (h.corner (Q true))) = h.corner (P false) := by
      apply R.frame.whiteNext.injective
      rw [hτ, R.frame_whiteNext, R.order_under, Frame.flip_flip]
      rfl
    simp only [if_true]
    rw [← e, Equiv.Perm.sameCycle_apply_left]
    refine this.symm.trans ?_
    simp [c₁, h.not_oldSide, Equiv.Perm.SameCycle.refl]

end Ribbon.IsExchange

end Canon.Flyping
