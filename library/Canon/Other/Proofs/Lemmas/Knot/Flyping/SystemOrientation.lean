import Canon.Other.Proofs.Lemmas.Knot.Flyping.Existence
import Canon.Other.Proofs.Lemmas.Knot.Flyping.SystemChain
import Canon.Other.Proofs.Lemmas.Knot.Flyping.TopRotation

/-!
# Orientations of systems

In a spherical frame and a noncrossing system, parities that sum to zero round every black face
are the jumps of a function of the gaps. So marks on a system are oriented when round each black
face the marked items and the corners at crossings that are no marked bands are even in number,
and there is a function of the sides jumping at a set of arcs and bands when these are even there.

## Main results

* `Canon.Flyping.ArcSystem.exists_gapJump`
* `Canon.Flyping.ArcSystem.exists_isOrientation`, `Canon.Flyping.ArcSystem.exists_isJump`
-/

open Function Finset

namespace Canon.Flyping

/-- What changes by one involution at each step of the link and at each end passed changes so
along the link between marked halves. -/
theorem apply_passLink {H α : Type} [Finite H] {link turn : Equiv.Perm H} {t : H → Bool}
    (hl : ∀ h, link (link h) = h) (ht : ∀ h, turn (turn h) = h) (hm : ∀ h, t (turn h) = t h)
    (f : H → α) {φ : α → α} (hφ : ∀ a, φ (φ a) = a) (hlink : ∀ h, f (link h) = φ (f h))
    (hturn : ∀ h, t h = false → f (turn h) = φ (f h)) (x : {h // t h = true}) :
    f (passLink link turn t hl ht hm x).1 = φ (f x.1) := by
  obtain ⟨n, hn, hn', hj⟩ := exists_iterate_passLink link turn t hl ht hm x
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have key : ∀ j, j ≤ m → f ((link.trans turn)^[j] x.1) = f x.1 := fun j hjm => by
    induction j with
    | zero => rfl
    | succ j ih =>
      have := hj (j + 1) (by omega) (by omega)
      rw [iterate_succ_apply', Equiv.trans_apply] at this ⊢
      rw [hturn _ (by rwa [hm] at this), hlink, hφ, ih (by omega)]
  rw [iterate_succ_apply', Equiv.trans_apply, turn.injective.eq_iff] at hn'
  rw [← hn', hlink, key m le_rfl]

variable {C : Type} {F : Frame C}

namespace ArcSystem

open scoped Classical

variable (S : ArcSystem F) [Fintype C]

/-- The number mod two, round a black face, of marked items and of corners at marked crossings. -/
noncomputable def faceParity (u : S.FaceItem → Bool) (γ : C → Bool) (r : F.BlackFace) : ZMod 2 :=
  (∑ p : S.FaceItem with F.blackFace (S.blackCorner p) = r, if u p then 1 else 0) +
    ∑ k with F.blackFace k = r, if γ k.1 then 1 else 0

/-- A marking of the items that is one on each arc. -/
def IsArcLabel {α : Type*} (u : S.FaceItem → α) : Prop :=
  (∀ p, u (S.faceMate p) = u p) ∧ ∀ v, u (.inr (S.eventFlip v)) = u (.inr v)

omit [Fintype C] in
theorem IsArcLabel.eq {α : Type*} {u : S.FaceItem → α} (hu : S.IsArcLabel u) {p q : S.FaceItem}
    (h : S.arcOf p = S.arcOf q) : u p = u q :=
  S.eq_of_arcOf_eq u hu.1 hu.2 h

/-- The items of the arcs that count in the code of a system: those with ends and a row. -/
noncomputable def systemArc : S.FaceItem → Bool :=
  fun p => decide (S.HasEnd (S.arcOf p) ∧ S.row (S.arcOf p) ≠ 0)

theorem isArcLabel_systemArc : S.IsArcLabel S.systemArc :=
  ⟨fun p => by simp only [systemArc, arcOf_faceMate],
    fun v => by simp only [systemArc, arcOf_eventFlip]⟩

/-- **Jumps with even sums round the black faces have a potential.** -/
theorem exists_gapJump (hF : F.IsSpherical) (hS : S.IsNonCrossing) {u : S.FaceItem → Bool}
    (hu : S.IsArcLabel u) {γ : C → Bool} (hsum : ∀ r, S.faceParity u γ r = 0) :
    ∃ o : S.Gap → ZMod 2, (∀ g g', S.FaceSeam g g' → o g = o g') ∧
      (∀ g g', S.FaceStep g g' → o g = o g') ∧
      (∀ p, o (S.faceAfter p) = o (S.faceBefore p) + if u p then 1 else 0) ∧
      ∀ k i, o (.corner (Frame.flip k) i) = o (.corner k i) + if γ k.1 then 1 else 0 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let ε : S.FaceItem → ZMod 2 := fun p => if u p then 1 else 0
  let g : C × Bool → ZMod 2 := fun k => if γ k.1 then 1 else 0
  let J : ∀ e : C × Bool, Fin (S.numEnds e + 1) → ZMod 2 := fun e =>
    Fin.partialSum fun j => ε (.inl ⟨e, j⟩)
  let E : ∀ k : C × Bool, Fin (S.numEvents k.1 + 1) → ZMod 2 := fun k =>
    Fin.partialSum fun j => ε (.inr ⟨k, j⟩)
  have hJ : ∀ e, J e (Fin.last _) = ∑ j, ε (.inl ⟨e, j⟩) := fun e => by
    simp only [J, Fin.partialSum, Fin.val_last]
    rw [List.take_of_length_le (by simp), List.sum_ofFn]
  have hE : ∀ k, E k (Fin.last _) = ∑ j, ε (.inr ⟨k, j⟩) := fun k => by
    simp only [E, Fin.partialSum, Fin.val_last]
    rw [List.take_of_length_le (by simp), List.sum_ofFn]
  have hEflip : ∀ (k : C × Bool) i, E (Frame.flip k) i = E k i := fun k i => by
    simp only [E]
    refine congrArg (fun f => Fin.partialSum f i) (funext fun j => ?_)
    exact congrArg (fun b : Bool => if b then (1 : ZMod 2) else 0) (hu.2 ⟨k, j⟩)
  let f : C × Bool → ZMod 2 := fun k =>
    J k (Fin.last _) + g (F.under k) + E (F.under k) (Fin.last _)
  have hblack : ∀ r, ∑ k with F.blackFace k = r, f k = 0 := fun r => by
    refine Eq.trans ?_ (hsum r)
    simp only [f, sum_add_distrib, F.sum_blackFace_under g,
      F.sum_blackFace_under (fun k => E k (Fin.last _)), faceParity]
    conv_rhs => rw [sum_filter, Fintype.sum_sum_type, Fintype.sum_sigma, Fintype.sum_sigma]
    have e₁ : ∑ k with F.blackFace k = r, J k (Fin.last _) = ∑ k : C × Bool, ∑ j,
        if F.blackFace k = r then ε (.inl ⟨k, j⟩) else 0 := by
      rw [sum_filter]
      refine sum_congr rfl fun k _ => ?_
      rw [hJ]
      split_ifs <;> simp
    have e₂ : ∑ k with F.blackFace k = r, E k (Fin.last _) = ∑ k : C × Bool, ∑ j,
        if F.blackFace k = r then ε (.inr ⟨k, j⟩) else 0 := by
      rw [sum_filter]
      refine sum_congr rfl fun k _ => ?_
      rw [hE]
      split_ifs <;> simp
    rw [e₁, e₂, add_right_comm]
    rfl
  have hwhite : ∀ r, ∑ k with F.whiteFace k = r,
      (g (F.under.symm k) - f (F.under.symm k)) = 0 := fun r => by
    have hg : ∀ k, g (F.under.symm k) = g (F.whiteNext k) := fun k => by
      simp [g, Frame.whiteNext]
    have hsum' : ∑ k with F.whiteFace k = r, g (F.whiteNext k) =
        ∑ k with F.whiteFace k = r, g k :=
      sum_equiv F.whiteNext (fun k => by simp [F.whiteFace_whiteNext]) fun k _ => rfl
    have hitems : ∑ k with F.whiteFace k = r,
        (J (F.under.symm k) (Fin.last _) + E k (Fin.last _)) = 0 := by
      have h0 : (∑ p : S.FaceItem with F.whiteFace (S.faceCorner p) = r, ε p) = 0 := by
        refine sum_involution (fun p _ => S.faceMate p) (fun p _ => ?_)
          (fun p _ _ => S.faceMate_ne p) (fun p hp => ?_) fun p _ => S.faceMate_mate p
        · simp only [ε, hu.1]
          exact CharTwo.add_self_eq_zero _
        · simp only [mem_filter, mem_univ, true_and] at hp ⊢
          rw [← hp]
          exact (Quotient.sound (S.faceMate_same p)).symm
      refine Eq.trans ?_ h0
      conv_rhs => rw [sum_filter, Fintype.sum_sum_type, Fintype.sum_sigma, Fintype.sum_sigma,
        ← Equiv.sum_comp F.under.symm, ← sum_add_distrib]
      rw [sum_filter]
      refine sum_congr rfl fun k _ => ?_
      simp only [Marks.faceCorner, F.under.apply_symm_apply, hJ, hE]
      by_cases hk : F.whiteFace k = r <;> simp [hk]
    have hEu : ∀ k, E (F.under (F.under.symm k)) (Fin.last _) = E k (Fin.last _) := fun k =>
      congrArg (fun k => E k (Fin.last _)) (F.under.apply_symm_apply k)
    simp only [f, hEu, F.under.apply_symm_apply, sum_sub_distrib, sum_add_distrib, hg, hsum']
      at hitems ⊢
    linear_combination -hitems
  obtain ⟨φ, hφ⟩ := Frame.exists_potential hF f g
    (fun k => by simp [g, ZMod.neg_eq_self_mod_two]) hblack hwhite
  let o : S.Gap → ZMod 2
    | .corner k i => φ (Frame.flip k) + E k i
    | .whiteSide e i => φ e + J e i
    | .blackSide _ _ => 0
  have hseam : ∀ a b, S.FaceSeam a b → o a = o b := by
    rintro _ _ (k | k)
    · show φ (Frame.flip k) + E k (Fin.last _) =
        φ (F.under.symm k) + J (F.under.symm k) (Fin.last _)
      have h₁ := (hφ (F.under.symm k)).1
      simp only [f, F.under.apply_symm_apply] at h₁
      rw [(hφ k).2, h₁]
      linear_combination CharTwo.add_self_eq_zero (g k) + CharTwo.add_self_eq_zero
          (E k (Fin.last _)) +
        congrArg (fun k => E k (Fin.last _)) (F.under.apply_symm_apply k)
    · show φ (Frame.flip k) + J _ 0 = φ (Frame.flip k) + E k 0
      rw [show J (Frame.flip k) 0 = 0 from Fin.partialSum_zero _,
        show E k 0 = 0 from Fin.partialSum_zero _]
  have hjump : ∀ p, o (S.faceAfter p) = o (S.faceBefore p) + ε p := by
    rintro (⟨e, j⟩ | ⟨k, j⟩)
    · show φ e + J e j.castSucc = φ e + J e j.succ + _
      simp only [J, Fin.partialSum_succ]
      linear_combination -CharTwo.add_self_eq_zero (ε (.inl ⟨e, j⟩))
    · show φ (Frame.flip k) + E k j.succ = φ (Frame.flip k) + E k j.castSucc + _
      simp only [E, Fin.partialSum_succ]
      ring
  refine ⟨o, hseam, fun a b hab => S.eq_of_faceStep hS o hseam (fun p => ?_) hab, hjump,
    fun k i => ?_⟩
  · rw [hjump, hjump]
    simp only [ε, hu.1, add_sub_cancel_left]
    exact (ZMod.neg_eq_self_mod_two _).symm
  · show φ (Frame.flip (Frame.flip k)) + E (Frame.flip k) i = φ (Frame.flip k) + E k i + g k
    rw [Frame.flip_flip, hEflip, (hφ k).2]
    linear_combination -CharTwo.add_self_eq_zero (g k)

variable {S}

/-- The marks on halves given by marks on arcs and on crossings. -/
def halfLabel {α : Type*} (u : S.FaceItem → α) (ub : C → α) : S.Half → α :=
  Sum.elim (fun x => u (.inl x.1)) fun x => ub x.1.1

theorem isLabel_halfLabel {α : Type*} {u : S.FaceItem → α} (hu : S.IsArcLabel u) (ub : C → α) :
    S.chain.IsLabel fun x => halfLabel u ub x.1 := by
  rintro ⟨x | ⟨k, o⟩, hx⟩
  · exact ⟨rfl, (hu.eq S (S.otherSide_spec x).2.1.arcOf_eq).symm⟩
  · exact ⟨rfl, rfl⟩

/-- The parity of a gap at a half. -/
noncomputable def halfParity (o : S.Gap → ZMod 2) (h : S.Half) : Bool :=
  decide (o (S.halfGap h) = 1)

omit [Fintype C] in
theorem sameSide_gap {o : S.Gap → ZMod 2} (hstep : ∀ g g', S.FaceStep g g' → o g = o g')
    {γ : C → Bool} (hc : ∀ k i, o (.corner (Frame.flip k) i) =
      o (.corner k i) + if γ k.1 then 1 else 0) (x : S.FaceItem × Bool) :
    o (if (S.sideMate x).2 then S.faceAfter (S.sideMate x).1 else S.faceBefore (S.sideMate x).1) =
        o (if x.2 then S.faceAfter x.1 else S.faceBefore x.1) ∧
      ∀ v b, x = (.inr v, b) →
        o (if b then S.faceAfter (.inr (S.eventFlip v)) else S.faceBefore (.inr (S.eventFlip v))) =
          o (if b then S.faceAfter (.inr v) else S.faceBefore (.inr v)) +
            if γ v.1.1 then 1 else 0 := by
  refine ⟨?_, ?_⟩
  · obtain ⟨p, _ | _⟩ := x
    · exact (hstep _ _ (.inr ⟨p, rfl, rfl⟩)).symm
    · exact hstep _ _ (.inr ⟨S.faceMate p, rfl, by rw [S.faceMate_mate]; rfl⟩)
  · rintro ⟨k, j⟩ b -
    cases b <;> exact hc k _

omit [Fintype C] in
theorem halfGap_inl (x : S.Endpoint × Bool) :
    S.halfGap (.inl x) = if x.2 then S.faceAfter (.inl x.1) else S.faceBefore (.inl x.1) := by
  obtain ⟨⟨e, j⟩, _ | _⟩ := x <;> rfl

omit [Fintype C] in
theorem gap_inr {o : S.Gap → ZMod 2} (hseam : ∀ g g', S.FaceSeam g g' → o g = o g')
    (k : C × Bool) : o (S.halfGap (.inr (k, false))) = o (.corner (Frame.flip k) 0) ∧
      o (S.halfGap (.inr (k, true))) = o (.corner k (Fin.last _)) := by
  refine ⟨?_, ?_⟩
  · have := hseam _ _ (Marks.FaceSeam.over (S := S.toMarks) (Frame.flip k))
    rwa [S.whiteSide_flip_flip] at this
  · exact (hseam _ _ (Marks.FaceSeam.under (S := S.toMarks) k)).symm

omit [Fintype C] in
theorem gap_turn_inr {o : S.Gap → ZMod 2} (hseam : ∀ g g', S.FaceSeam g g' → o g = o g')
    {γ : C → Bool} (hc : ∀ k i, o (.corner (Frame.flip k) i) =
      o (.corner k i) + if γ k.1 then 1 else 0) (x : (C × Bool) × Bool) :
    o (S.halfGap (S.halfTurn (.inr x))) =
      o (S.halfGap (.inr x)) + if γ x.1.1 then 1 else 0 := by
  obtain ⟨k, b⟩ := x
  show o (S.halfGap (.inr (Frame.flip k, b))) = _
  cases b
  · rw [(gap_inr hseam _).1, (gap_inr hseam _).1]
    exact hc (Frame.flip k) 0
  · rw [(gap_inr hseam _).2, (gap_inr hseam _).2]
    exact hc k _

omit [Fintype C] in
theorem gap_across_inr {o : S.Gap → ZMod 2} (hseam : ∀ g g', S.FaceSeam g g' → o g = o g')
    (x : (C × Bool) × Bool) (hx : S.band x.1.1 = true) :
    o (S.halfGap (.inr (Frame.flip x.1, !x.2))) = o (S.halfGap (.inr x)) := by
  have h0 : ∀ (k : C × Bool), S.band k.1 = true →
      o (.corner k (Fin.last _)) = o (.corner k 0) := fun k hk => by
    congr
    exact Fin.ext (by simp [S.numEvents_eq_zero _ hk])
  obtain ⟨k, _ | _⟩ := x
  · rw [(gap_inr hseam k).1, show (!false) = true from rfl, (gap_inr hseam _).2]
    exact h0 (Frame.flip k) hx
  · rw [(gap_inr hseam k).2, show (!true) = false from rfl, (gap_inr hseam _).1, Frame.flip_flip]
    exact (h0 k hx).symm

theorem decide_add_ite (x : ZMod 2) (b : Bool) :
    decide (x + (if b then 1 else 0) = 1) = xor (decide (x = 1)) b := by
  revert x; cases b <;> decide

variable (S)

/-- **Orientations.** Marks with even sums round the black faces are oriented. -/
theorem exists_isOrientation (hF : F.IsSpherical) (hS : S.IsNonCrossing) {u : S.FaceItem → Bool}
    (hu : S.IsArcLabel u) {ub : C → Bool} (hub : ∀ c, ub c = true → S.band c = true)
    (hsum : ∀ r, S.faceParity u (fun c => !ub c) r = 0) :
    ∃ η, S.chain.IsOrientation (fun x => halfLabel u ub x.1) η := by
  obtain ⟨o, hseam, hstep, hjump, hc⟩ := S.exists_gapJump hF hS hu hsum
  let f : S.Half → Bool := fun h => xor (S.dartEquiv h).2 (halfParity o h)
  have hlink : ∀ h, f (S.halfLink h) = !f h := fun h => by
    simp only [f, halfParity, halfGap_halfLink, dartEquiv_halfLink]
    cases (S.dartEquiv h).2 <;> simp
  have hturn : ∀ h, f (S.halfTurn h) = xor (!f h) (halfLabel u ub h) := by
    rintro (⟨p, b⟩ | ⟨k, b⟩)
    · show xor (S.dartEquiv (.inl (p, !b))).2 (decide (o (S.halfGap (.inl (p, !b))) = 1)) =
        xor (!(xor (S.dartEquiv (.inl (p, b))).2 (decide (o (S.halfGap (.inl (p, b))) = 1))))
          (u (.inl p))
      rw [halfGap_inl, halfGap_inl]
      obtain ⟨e, j⟩ := p
      have h₁ := hjump (.inl ⟨e, j⟩)
      cases b
      · simp only [Bool.not_false, if_true, Bool.false_eq_true, if_false, h₁, decide_add_ite]
        simp [dartEquiv]
      · simp only [Bool.not_true, if_true, Bool.false_eq_true, if_false, h₁, decide_add_ite]
        simp [dartEquiv]
    · show xor (S.dartEquiv (.inr (Frame.flip k, b))).2
          (decide (o (S.halfGap (S.halfTurn (.inr (k, b)))) = 1)) =
        xor (!(xor (S.dartEquiv (.inr (k, b))).2 (decide (o (S.halfGap (.inr (k, b))) = 1))))
          (ub k.1)
      rw [gap_turn_inr hseam (γ := fun c => !ub c) hc, decide_add_ite]
      cases b <;> simp [dartEquiv]
  refine ⟨fun x => f x.1, fun x => ⟨?_, ?_, ?_⟩⟩
  · rw [chain_link]
    refine apply_passLink _ _ _ f Bool.not_not hlink (fun h hh => ?_) x
    rw [hturn h]
    rcases h with h | ⟨k, b⟩
    · simp [IsSystemHalf] at hh
    · have hk : ub k.1 = false := Bool.eq_false_of_not_eq_true fun h' => by
        simp [IsSystemHalf, hub _ h'] at hh
      simp [halfLabel, hk]
  · show f (S.halfAcross x.1) = !f x.1
    obtain ⟨y | ⟨k, b⟩, hy⟩ := x
    · let s : S.FaceItem × Bool → ℤ := fun a =>
        if xor a.2 (decide (o (if a.2 then S.faceAfter a.1 else S.faceBefore a.1) = 1))
        then 1 else -1
      have hμ : ∀ a, s (S.sideMate a) = -s a := fun a => by
        simp only [s, (sameSide_gap hstep (γ := fun c => !ub c) hc a).1]
        obtain ⟨i, b⟩ := a
        simp only [sideMate]
        cases b <;> simp only [Bool.not_false, Bool.not_true, Bool.false_xor, Bool.true_xor] <;>
          cases decide (o _ = 1) <;> simp
      have hρ : ∀ v b, s (.inr (S.eventFlip v), b) = -s (.inr v, b) := fun v b => by
        have hband : ub v.1.1 = false := Bool.eq_false_of_not_eq_true fun h' => by
          have := v.2.isLt
          simp [S.numEvents_eq_zero _ (hub _ h')] at this
        simp only [s, (sameSide_gap hstep (γ := fun c => !ub c) hc (.inr v, b)).2 v b rfl, hband,
            Bool.not_false]
        simp only [if_true, show ∀ x : ZMod 2, decide (x + 1 = 1) = !decide (x = 1) by decide]
        cases b <;> cases decide (o _ = 1) <;> simp
      let x₀ : S.FaceItem × Bool := (.inl y.1, y.2)
      let y₀ : S.FaceItem × Bool := (.inl (S.otherSide y).1, (S.otherSide y).2)
      let K : Finset (S.FaceItem × Bool) := {a | S.SameSide x₀ a}
      have hK : ∀ a b, (S.sideMate a = b ∨ S.sideFlip a = b) → a ∈ K → b ∈ K := fun a b hab ha => by
        simp only [K, mem_filter, mem_univ, true_and] at ha ⊢
        exact ha.trans _ _ _ (Relation.EqvGen.rel _ _ hab)
      have h₁ : ∑ a ∈ K, s a = 0 :=
        sum_involution (fun a _ => S.sideMate a) (fun a _ => by simp [hμ])
          (fun a _ _ h => S.faceMate_ne a.1 (congrArg Prod.fst h))
          (fun a ha => hK _ _ (.inl rfl) ha) fun a _ => by simp [sideMate, S.faceMate_mate]
      have h₂ : ∑ a ∈ K, (if S.sideFlip a = a then 0 else s a) = 0 := by
        refine sum_involution (fun a _ => S.sideFlip a) (fun a _ => ?_) (fun a _ ha h => ?_)
          (fun a ha => hK _ _ (.inr rfl) ha)
          fun a _ => Prod.ext (S.flipItem_involutive a.1) rfl
        · obtain ⟨p | v, b⟩ := a
          · have hpb : S.sideFlip (.inl p, b) = (.inl p, b) := rfl
            simp [hpb]
          · have hne : ∀ w : S.Event, S.sideFlip (.inr w, b) ≠ (.inr w, b) := fun w h => by
              obtain ⟨p, hp⟩ := (S.sideFlip_eq_self_iff _).1 h
              cases hp
            have hfl : S.sideFlip (.inr v, b) = (.inr (S.eventFlip v), b) := rfl
            rw [if_neg (hne v), hfl, if_neg (hne _), hρ]
            simp
        · rw [if_pos h] at ha
          exact ha rfl
      have h₃ : ∑ a ∈ K with S.sideFlip a = a, s a = 0 := by
        rw [sum_filter]
        have : ∀ a, (if S.sideFlip a = a then s a else 0) =
            s a - if S.sideFlip a = a then 0 else s a := fun a => by split <;> simp
        rw [sum_congr rfl fun a _ => this a, sum_sub_distrib, h₁, h₂, sub_zero]
      have hpair : K.filter (fun a => S.sideFlip a = a) = {x₀, y₀} := by
        ext a
        simp only [K, mem_filter, mem_univ, true_and, sideFlip_eq_self_iff, mem_insert,
          mem_singleton]
        constructor
        · obtain ⟨i, b⟩ := a
          rintro ⟨ha, p, hp⟩
          obtain rfl : i = .inl p := hp
          rcases (S.otherSide_spec y).2.2 (p, b) ha with h | h
          · exact .inl (congrArg (fun z : S.Endpoint × Bool =>
                ((.inl z.1, z.2) : S.FaceItem × Bool)) h)
          · exact .inr (congrArg (fun z : S.Endpoint × Bool =>
                ((.inl z.1, z.2) : S.FaceItem × Bool)) h)
        · rintro (rfl | rfl)
          exacts [⟨Relation.EqvGen.refl _, _, rfl⟩, ⟨(S.otherSide_spec y).2.1, _, rfl⟩]
      rw [hpair, sum_pair fun h => (S.otherSide_spec y).1
        (Sum.inl.inj (congrArg Prod.fst h)).symm] at h₃
      have hf : ∀ z : S.Endpoint × Bool, s (.inl z.1, z.2) = if f (.inl z) then 1 else -1 := by
        rintro ⟨⟨e, j⟩, _ | _⟩ <;> rfl
      rw [hf, hf] at h₃
      show f (.inl (S.otherSide y)) = !f (.inl y)
      revert h₃
      cases f (.inl y) <;> cases f (.inl (S.otherSide y)) <;> simp
    · show xor (S.dartEquiv (.inr (Frame.flip k, !b))).2
          (decide (o (S.halfGap (.inr (Frame.flip k, !b))) = 1)) = !f (.inr (k, b))
      rw [gap_across_inr hseam (k, b) hy]
      cases b <;> simp [f, dartEquiv, halfParity]
  · exact hturn x.1

/-- **Functions of the sides.** Arcs and bands with even sums round the black faces are the jumps
of a function of the sides. -/
theorem exists_isJump (hF : F.IsSpherical) (hS : S.IsNonCrossing) {u : S.FaceItem → Bool}
    (hu : S.IsArcLabel u) {ub : C → Bool} (hub : ∀ c, ub c = true → S.band c = true)
    (hsum : ∀ r, S.faceParity u ub r = 0) :
    ∃ g, S.chain.IsJump (fun x => halfLabel u ub x.1) g := by
  obtain ⟨o, hseam, hstep, hjump, hc⟩ := S.exists_gapJump hF hS hu hsum
  let f : S.Half → Bool := halfParity o
  have hlink : ∀ h, f (S.halfLink h) = id (f h) := fun h => by
    simp only [f, halfParity, halfGap_halfLink, id]
  have hturn : ∀ h, f (S.halfTurn h) = xor (f h) (halfLabel u ub h) := by
    rintro (⟨p, b⟩ | ⟨k, b⟩)
    · show decide (o (S.halfGap (.inl (p, !b))) = 1) =
        xor (decide (o (S.halfGap (.inl (p, b))) = 1)) (u (.inl p))
      rw [halfGap_inl, halfGap_inl]
      have h₁ := hjump (.inl p)
      cases b
      · simp only [Bool.not_false, if_true, Bool.false_eq_true, if_false, h₁, decide_add_ite]
      · simp only [Bool.not_true, if_true, Bool.false_eq_true, if_false, h₁, decide_add_ite]
        cases u (.inl p) <;> simp
    · show decide (o (S.halfGap (S.halfTurn (.inr (k, b)))) = 1) = _
      rw [gap_turn_inr hseam hc, decide_add_ite]
      rfl
  refine ⟨fun x => f x.1, fun x => ⟨?_, ?_, hturn x.1⟩⟩
  · rw [chain_link]
    refine apply_passLink _ _ _ f (fun _ => rfl) hlink (fun h hh => ?_) x
    rw [hturn h]
    rcases h with h | ⟨k, b⟩
    · simp [IsSystemHalf] at hh
    · have hk : ub k.1 = false := Bool.eq_false_of_not_eq_true fun h' => by
        simp [IsSystemHalf, hub _ h'] at hh
      simp [halfLabel, hk]
  · show f (S.halfAcross x.1) = f x.1
    obtain ⟨y | k, hy⟩ := x
    · have key : ∀ a b, S.SameSide a b →
          o (if a.2 then S.faceAfter a.1 else S.faceBefore a.1) =
            o (if b.2 then S.faceAfter b.1 else S.faceBefore b.1) := by
        intro a b hab
        induction hab with
        | rel a b hab =>
          rcases hab with rfl | rfl
          · exact ((sameSide_gap hstep hc a).1).symm
          · obtain ⟨p | v, i⟩ := a
            · rfl
            · have hband : ub v.1.1 = false := Bool.eq_false_of_not_eq_true fun h' => by
                have := v.2.isLt
                simp [S.numEvents_eq_zero _ (hub _ h')] at this
              have := (sameSide_gap hstep hc (.inr v, i)).2 v i rfl
              simp only [hband, Bool.false_eq_true, if_false, add_zero] at this
              exact this.symm
        | refl a => rfl
        | symm a b _ ih => exact ih.symm
        | trans a b c _ _ i₁ i₂ => exact i₁.trans i₂
      have h := key _ _ (S.otherSide_spec y).2.1
      show decide (o (S.halfGap (.inl (S.otherSide y))) = 1) = decide (o (S.halfGap (.inl y)) = 1)
      rw [halfGap_inl, halfGap_inl, h]
    · show decide (o (S.halfGap (.inr (Frame.flip k.1, !k.2))) = 1) = _
      rw [gap_across_inr hseam k hy]
      rfl

end ArcSystem

end Canon.Flyping
