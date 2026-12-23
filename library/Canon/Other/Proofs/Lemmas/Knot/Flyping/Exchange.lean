import Canon.Other.Proofs.Lemmas.Knot.FlypeInvariance
import Canon.Other.Proofs.Lemmas.Knot.Flyping.EntireFlype
import Canon.Other.Proofs.Lemmas.Knot.Flyping.ExchangeFlype

/-!
# Systems with the same classes give flype-related codes

Two arcs are in one class when turning over some polygons changes just these two. If turning over
polygons leads from one system to another that has as many arcs of each class, exchanging one pair
of arcs of one class at a time leads there by flypes, and at the end the code may be turned over.

## Main results

* `Canon.Flyping.Ribbon.flypeEquiv_code_switch`
-/

open Function

namespace Canon.Flyping

namespace Ribbon

variable {A : Type} [Finite A] (R : Ribbon A)

/-- Turning over polygons without changing a twist keeps the code or turns it over. -/
theorem flypeEquiv_code_switch_of_apply_eq {f : A × Bool → Bool} (hf : IsSide R.next f)
    (heq : ∀ b, f (b, false) = f (b, true)) (hp : R.code.IsPlanar) (hc : R.code.IsConnected) :
    R.code.FlypeEquiv (R.switch f hf).code := by
  let _ := Fintype.ofFinite (Mem R.twist)
  let _ := Fintype.ofFinite (Mem (R.switch f hf).twist)
  change R.frame.code.IsPlanar at hp
  change R.frame.code.IsConnected at hc
  change R.frame.code.FlypeEquiv (R.switch f hf).frame.code
  have hflip : ∀ b i j, f (b, i) = f (b, j) := fun b i j => by
    cases i <;> cases j <;> simp [heq]
  have hgl : ∀ (t : A → Bool) p, f (glue t p) = f p := fun t p => hflip _ _ _
  have ht : ∀ b, (R.switch f hf).twist b = R.twist b := fun b => by simp [switch, heq]
  have hts : (R.switch f hf).twist = R.twist := funext ht
  let e : Mem R.twist ≃ Mem (R.switch f hf).twist :=
    Equiv.subtypeEquivRight fun b => by rw [ht]
  have hord : ∀ k : Mem R.twist × Bool,
      (R.switch f hf).order (R.switch f hf).twist (e k.1, k.2) =
        (e ((switchPerm (R.order R.twist) (f ∘ incl _) (R.apply_order hf (hgl _))) k).1,
          ((switchPerm (R.order R.twist) (f ∘ incl _) (R.apply_order hf (hgl _))) k).2) :=
            fun k => by
    refine incl_injective _ ?_
    rw [← orderAt_incl]
    show (R.switch f hf).orderAt (R.switch f hf).twist (incl R.twist k) = incl R.twist _
    rw [hts, R.orderAt_switch hf (hgl _), switchPerm_apply, R.orderAt_symm_incl, R.orderAt_incl]
    simp only [comp_apply]
    split <;> rfl
  -- the value of `f` is one throughout a connected code
  have hconst : ∀ k l : Mem R.twist × Bool, f (incl _ k) = f (incl _ l) :=
    R.frame.eq_of_isConnected_code hc (fun k => f (incl _ k))
      (fun k => by
        rw [← R.apply_order hf (hgl _) (R.frame.under k), R.order_under]
        exact hflip _ _ _)
      fun k => hflip _ _ _
  have hn : Nonempty (Mem R.twist) := by
    by_contra hn
    rw [not_nonempty_iff] at hn
    have h0 : IsEmpty (Fin R.frame.code.numCrossings × Fin 4) :=
      Frame.numbering.symm.isEmpty
    rw [UnorientedDiagram.IsConnected, UnorientedDiagram.numPieces,
      numClassesUnder_eq_card_quotient R.frame.code.edge.injective R.frame.code.turn_injective,
      Nat.card_of_isEmpty] at hc
    exact absurd hc (by simp [Frame.code])
  obtain ⟨c⟩ := hn
  cases hv : f (incl _ (c, false))
  · refine Relation.EqvGen.rel _ _ (Or.inl (Frame.isIso_code _ e (fun _ => false) fun k => ?_))
    simp only [Bool.xor_false]
    apply (R.switch f hf).frame.whiteNext.injective
    rw [frame_whiteNext, order_under, hord, switchPerm_apply]
    simp only [comp_apply, hconst _ (c, false), hv, Bool.false_eq_true, if_false, R.order_under]
    rfl
  · let G : Frame (Mem R.twist) := ⟨R.frame.under.symm⟩
    have hG : R.frame.code.FlypeEquiv G.code :=
      hp.flypeEquiv_turnedOver rfl
        (have : Nonempty (Mem R.twist) := ⟨c⟩
          show Fintype.card (Mem R.twist) ≠ 0 from Fintype.card_ne_zero)
        rfl (Equiv.refl _) fun d s => R.frame.code_edge_symm d s
    refine Relation.EqvGen.trans _ _ _ hG (Relation.EqvGen.rel _ _ (Or.inl
      (Frame.isIso_code _ e (fun _ => true) fun k => ?_)))
    simp only [Bool.xor_true]
    apply (R.switch f hf).frame.whiteNext.injective
    rw [frame_whiteNext, order_under, hord ((G.under k).1, !(G.under k).2), switchPerm_apply]
    simp only [comp_apply, hconst _ (c, false), hv, if_true, G]
    have hs : (R.order R.twist).symm ((R.frame.under.symm k).1, !(R.frame.under.symm k).2) = k := by
      rw [Equiv.symm_apply_eq, R.frame_under_symm]
      simp
    rw [hs]
    simp

/-- Two arcs are in one class when turning over some polygons changes just their twists. -/
def SameClass (b b' : A) : Prop :=
  ∃ g, IsSide R.next g ∧ ∀ x, g (x, false) ≠ g (x, true) ↔ Xor (x = b) (x = b')

/-- A system leads to each one with as many arcs of each class by flypes and a turn over. -/
theorem flypeEquiv_code_switch {K : Type*} (cls : A → K)
    (hcls : ∀ b b', cls b = cls b' → R.SameClass b b') {f : A × Bool → Bool}
    (hf : IsSide R.next f)
    (hcount : ∀ k, Nat.card {b // R.twist b = true ∧ cls b = k} =
      Nat.card {b // (R.switch f hf).twist b = true ∧ cls b = k})
    (hp : R.code.IsPlanar) (hc : R.code.IsConnected) (hr : R.code.IsReduced) :
    R.code.FlypeEquiv (R.switch f hf).code := by
  induction hN : Nat.card {b // f (b, false) ≠ f (b, true)} using Nat.strong_induction_on
    generalizing R f with
  | _ N ih =>
  by_cases heq : ∀ b, f (b, false) = f (b, true)
  · exact R.flypeEquiv_code_switch_of_apply_eq hf heq hp hc
  classical
  have := Fintype.ofFinite A
  simp only [not_forall] at heq
  have hts : ∀ b, (R.switch f hf).twist b = R.twist b ↔ f (b, false) = f (b, true) := fun b => by
    simp only [switch]
    cases R.twist b <;> cases f (b, false) <;> cases f (b, true) <;> simp
  -- two arcs of one class on which the systems differ
  obtain ⟨a, a', ha, ha', ha₁, ha₁', hK⟩ : ∃ a a', R.twist a = true ∧ R.twist a' = false ∧
      (R.switch f hf).twist a = false ∧ (R.switch f hf).twist a' = true ∧ cls a = cls a' := by
    obtain ⟨b, hb⟩ := heq
    have h₁ := hcount (cls b)
    rw [Nat.subtype_card (Finset.univ.filter fun x => R.twist x = true ∧ cls x = cls b) (by simp),
      Nat.subtype_card (Finset.univ.filter fun x => (R.switch f hf).twist x = true ∧ cls x = cls b)
        (by simp)] at h₁
    rw [← Finset.card_sdiff_eq_card_sdiff_iff] at h₁
    have hb' := mt (hts b).1 hb
    cases hTb : R.twist b <;> cases hTb' : (R.switch f hf).twist b <;>
      try simp [hTb, hTb'] at hb'
    · obtain ⟨a, ha⟩ := Finset.card_pos.1
        (h₁.trans_gt (Finset.card_pos.2 ⟨b, by simp [hTb, hTb']⟩))
      simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and, not_and] at ha
      exact ⟨a, b, ha.1.1, hTb, Bool.eq_false_iff.2 fun e => ha.2 e ha.1.2, hTb', ha.1.2⟩
    · obtain ⟨a', ha'⟩ := Finset.card_pos.1
        (h₁.symm.trans_gt (Finset.card_pos.2 ⟨b, by simp [hTb, hTb']⟩))
      simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and, not_and] at ha'
      exact ⟨b, a', hTb, Bool.eq_false_iff.2 fun e => ha'.2 e ha'.1.2, hTb', ha'.1.1,
        ha'.1.2.symm⟩
  obtain ⟨g, hg, hne⟩ := hcls a a' hK
  have hd : a ≠ a' := fun e => by
    rw [← e, ha] at ha'
    exact Bool.false_ne_true ha'.symm
  have h : R.IsExchange g a a' := ⟨hg, ha, ha', fun x => (hne x).trans
    ⟨fun hx => hx.elim (fun e => .inl e.1) fun e => .inr e.1, fun hx => hx.elim
      (fun e => .inl ⟨e, fun e' => hd (e.symm.trans e')⟩)
      fun e => .inr ⟨e, fun e' => hd (e'.symm.trans e)⟩⟩⟩
  -- one flype
  let _ := Fintype.ofFinite (Mem R.twist)
  let _ := Fintype.ofFinite (Mem (R.switch g hg).twist)
  have hstep : R.code.FlypeEquiv (R.switch g hg).code :=
    .trans _ h.flypedFrame.code _ (.rel _ _ (.inr (h.isFlype hp hr)))
      (.rel _ _ (.inl h.isIso_code_flyped.symm))
  obtain ⟨-, -, -, hplanar, hreduced, -⟩ := hstep.invariants
  have hfg : IsSide (R.switch g hg).next fun x => Bool.xor (f x) (g x) :=
    (R.isSide_switch_iff hg).2 (hf.xor hg)
  have hswitch : (R.switch g hg).switch (fun x => Bool.xor (f x) (g x)) hfg = R.switch f hf := by
    rw [R.switch_switch hg hfg]
    congr 1
    funext x
    cases f x <;> cases g x <;> rfl
  have htw : ∀ x, (R.switch g hg).twist x = if x = a then false else if x = a' then true
      else R.twist x := fun x => by
    have := hne x
    simp only [switch]
    by_cases hxa : x = a
    · subst hxa
      revert this
      simp only [ha, hd, Xor, if_true]
      cases g (x, false) <;> cases g (x, true) <;> simp
    by_cases hxa' : x = a'
    · subst hxa'
      revert this
      simp only [ha', hxa, Xor, if_true, if_false]
      cases g (x, false) <;> cases g (x, true) <;> simp
    · revert this
      simp only [hxa, hxa', Xor, if_false]
      cases g (x, false) <;> cases g (x, true) <;> simp
  refine .trans _ _ _ hstep ?_
  rw [← hswitch]
  refine ih _ ?_ (R.switch g hg) ?_ hfg ?_ (hplanar.1 hp) (hstep.isConnected_iff.1 hc)
    (hreduced.1 hr) rfl
  · subst hN
    rw [Nat.subtype_card (Finset.univ.filter fun x => Bool.xor (f (x, false)) (g (x, false)) ≠
      Bool.xor (f (x, true)) (g (x, true))) (by simp),
      Nat.subtype_card (Finset.univ.filter fun x => f (x, false) ≠ f (x, true)) (by simp)]
    refine Finset.card_lt_card (Finset.ssubset_iff_of_subset ?_ |>.2 ⟨a, ?_⟩)
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      intro e
      by_cases hxa : x = a
      · subst hxa
        rw [(hts x).2 e, ha] at ha₁
        exact Bool.false_ne_true ha₁.symm
      by_cases hxa' : x = a'
      · subst hxa'
        rw [(hts x).2 e, ha'] at ha₁'
        exact Bool.false_ne_true ha₁'
      exact hx (by rw [e, h.apply_flip hxa hxa' false true])
    · have hga := (h.ne_iff a).2 (.inl rfl)
      have hfa : f (a, false) ≠ f (a, true) := fun e => by
        rw [(hts a).2 e, ha] at ha₁
        exact Bool.false_ne_true ha₁.symm
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, not_not]
      refine ⟨hfa, ?_⟩
      revert hga hfa
      cases f (a, false) <;> cases f (a, true) <;> cases g (a, false) <;> cases g (a, true) <;> simp
  · intro b b' hb
    obtain ⟨g', hg', hne'⟩ := hcls b b' hb
    exact ⟨g', (R.isSide_switch_iff hg).2 hg', hne'⟩
  · intro k
    rw [hswitch, ← hcount]
    let E : {x // (R.switch g hg).twist x = true ∧ cls x = k} ≃
        {x // R.twist x = true ∧ cls x = k} :=
      (Equiv.swap a a').subtypeEquiv fun x => by
        have : cls (Equiv.swap a a' x) = cls x := by
          rcases eq_or_ne x a with rfl | hxa
          · rw [Equiv.swap_apply_left, hK]
          rcases eq_or_ne x a' with rfl | hxa'
          · rw [Equiv.swap_apply_right, hK]
          · rw [Equiv.swap_apply_of_ne_of_ne hxa hxa']
        rw [this, htw]
        rcases eq_or_ne x a with rfl | hxa
        · simp [ha']
        rcases eq_or_ne x a' with rfl | hxa'
        · simp [ha, hxa]
        · simp [hxa, hxa', Equiv.swap_apply_of_ne_of_ne hxa hxa']
    exact Nat.card_congr E

end Ribbon

end Canon.Flyping
