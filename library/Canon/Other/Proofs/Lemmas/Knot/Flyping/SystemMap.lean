import Canon.Other.Proofs.Lemmas.Knot.Flyping.SystemOrientation
import Mathlib.Data.Fintype.Sigma

/-!
# Arcs with the same order along the link

Along an edge the link passes the endpoints in their order. So when the marked endpoints of two
systems correspond, edge by edge and in order, and so do the sides of their arcs and the marked
bands, the marked parts of the two chains are one.

## Main results

* `Canon.Flyping.ArcSystem.exists_marksEquiv`: from a map of the marked items that keeps the
  chords, the events and the order along the edges.
-/

open Function

namespace Canon.Flyping

variable {C : Type} {F : Frame C}

namespace ArcSystem

variable (S : ArcSystem F) (u : S.FaceItem → Bool)

/-- The marked endpoints. -/
abbrev MarkedEnd : Type := {p : S.Endpoint // u (.inl p) = true}

/-- The halves at marked endpoints and at all crossings. -/
abbrev MarkHalf : Type := (S.MarkedEnd u × Bool) ⊕ ((C × Bool) × Bool)

/-- A half at a marked endpoint or at a crossing as a half. -/
def markVal : S.MarkHalf u → S.Half := Sum.map (fun x => (x.1.1, x.2)) id

theorem markVal_injective : Injective (S.markVal u) :=
  Injective.sumMap (Subtype.val_injective.prodMap injective_id) injective_id

/-- Going along the link to the far half at the next point. -/
def halfStep : Equiv.Perm S.Half := S.halfLink.trans S.halfTurn

variable {S u}

theorem halfStep_up {x : S.Half} {e : C × Bool} {i : Fin (S.numEnds e + 1)}
    (hx : S.dartEquiv x = (⟨e, i⟩, false)) :
    (∀ h : (i : ℕ) < S.numEnds e, S.halfStep x = .inl (⟨e, ⟨i, h⟩⟩, false)) ∧
      ((i : ℕ) = S.numEnds e → S.halfStep x = .inr (Frame.flip (F.under e), true)) := by
  have hl : S.halfLink x = S.dartEquiv.symm (⟨e, i⟩, true) :=
    congrArg (fun d : S.Dart => S.dartEquiv.symm (d.1, !d.2)) hx
  refine ⟨fun h => ?_, fun h => ?_⟩ <;> rw [halfStep, Equiv.trans_apply, hl]
  · obtain ⟨j, rfl⟩ : ∃ j : Fin (S.numEnds e), i = j.castSucc := ⟨⟨i, h⟩, rfl⟩
    simp [dartEquiv, halfTurn]
  · rw [show i = Fin.last _ from Fin.ext h]
    simp [dartEquiv, halfTurn]

theorem halfStep_down {x : S.Half} {e : C × Bool} {i : Fin (S.numEnds e + 1)}
    (hx : S.dartEquiv x = (⟨e, i⟩, true)) :
    (∀ h : 0 < (i : ℕ),
      S.halfStep x = .inl (⟨e, ⟨i - 1, by have := i.isLt; omega⟩⟩, true)) ∧
      ((i : ℕ) = 0 → S.halfStep x = .inr (Frame.flip e, false)) := by
  have hl : S.halfLink x = S.dartEquiv.symm (⟨e, i⟩, false) :=
    congrArg (fun d : S.Dart => S.dartEquiv.symm (d.1, !d.2)) hx
  refine ⟨fun h => ?_, fun h => ?_⟩ <;> rw [halfStep, Equiv.trans_apply, hl]
  · obtain ⟨j, rfl⟩ : ∃ j : Fin (S.numEnds e), i = j.succ :=
      ⟨⟨i - 1, by have := i.isLt; omega⟩, Fin.ext (by simp; omega)⟩
    simp [dartEquiv, halfTurn]
  · rw [show i = 0 from Fin.ext h]
    simp [dartEquiv, halfTurn]

theorem iterate_up {x : S.Half} {e : C × Bool} {i : Fin (S.numEnds e + 1)}
    (hx : S.dartEquiv x = (⟨e, i⟩, false)) (d : ℕ) :
    (∀ h : (i : ℕ) + d < S.numEnds e,
      S.halfStep^[d + 1] x = .inl (⟨e, ⟨i + d, h⟩⟩, false)) ∧
      ((i : ℕ) + d = S.numEnds e →
        S.halfStep^[d + 1] x = .inr (Frame.flip (F.under e), true)) := by
  induction d with
  | zero => exact ⟨fun h => (halfStep_up hx).1 h, fun h => (halfStep_up hx).2 h⟩
  | succ d ih =>
    have key : ∀ h : (i : ℕ) + d < S.numEnds e, S.dartEquiv (S.halfStep^[d + 1] x) =
        (⟨e, (⟨i + d, h⟩ : Fin (S.numEnds e)).succ⟩, false) := fun h => by rw [ih.1 h]; rfl
    refine ⟨fun h => ?_, fun h => ?_⟩ <;> rw [iterate_succ_apply']
    · exact (halfStep_up (key (by omega))).1 h
    · exact (halfStep_up (key (by omega))).2 h

theorem iterate_down {x : S.Half} {e : C × Bool} {i : Fin (S.numEnds e + 1)}
    (hx : S.dartEquiv x = (⟨e, i⟩, true)) (d : ℕ) :
    (∀ h : d < (i : ℕ),
      S.halfStep^[d + 1] x = .inl (⟨e, ⟨i - 1 - d, by have := i.isLt; omega⟩⟩, true)) ∧
      ((i : ℕ) = d → S.halfStep^[d + 1] x = .inr (Frame.flip e, false)) := by
  induction d with
  | zero => exact ⟨fun h => (halfStep_down hx).1 h, fun h => (halfStep_down hx).2 h⟩
  | succ d ih =>
    have key : ∀ h : d < (i : ℕ), S.dartEquiv (S.halfStep^[d + 1] x) =
        (⟨e, (⟨i - 1 - d, by have := i.isLt; omega⟩ : Fin (S.numEnds e)).castSucc⟩, true) :=
      fun h => by rw [ih.1 h]; rfl
    refine ⟨fun h => ?_, fun h => ?_⟩ <;> rw [iterate_succ_apply']
    · have h' := (halfStep_down (key (by omega))).1 (by simp; omega)
      refine h'.trans (congrArg (fun j : Fin (S.numEnds e) => (Sum.inl (⟨e, j⟩, true) : S.Half))
          (Fin.ext ?_))
      simp
      omega
    · exact (halfStep_down (key (by omega))).2 (by simp; omega)

theorem markVal_mem_iff {p : S.Endpoint} {b : Bool} :
    (.inl (p, b) : S.Half) ∈ Set.range (S.markVal u) ↔ u (.inl p) = true := by
  refine ⟨?_, fun h => ⟨.inl (⟨p, h⟩, b), rfl⟩⟩
  rintro ⟨⟨q, b'⟩ | k, hq⟩
  · cases hq
    exact q.2
  · cases hq

/-- Going up an edge the link meets the first marked endpoint, or the crossing at the end. -/
theorem next_up (y : S.MarkHalf u) {x : S.Half} {e : C × Bool} {i : Fin (S.numEnds e + 1)}
    (hx : S.dartEquiv x = (⟨e, i⟩, false))
    (hy : (∃ (j : Fin (S.numEnds e)) (h : u (.inl ⟨e, j⟩) = true), y = .inl (⟨⟨e, j⟩, h⟩, false) ∧
        (i : ℕ) ≤ j ∧ ∀ l : Fin (S.numEnds e), (i : ℕ) ≤ l → l < j → u (.inl ⟨e, l⟩) = false) ∨
      (y = .inr (Frame.flip (F.under e), true) ∧
        ∀ l : Fin (S.numEnds e), (i : ℕ) ≤ l → u (.inl ⟨e, l⟩) = false)) :
    ∃ k, 0 < k ∧ S.halfStep^[k] x = S.markVal u y ∧
      ∀ j, 0 < j → j < k → S.halfStep^[j] x ∉ Set.range (S.markVal u) := by
  have hi := i.isLt
  rcases hy with ⟨j, h, rfl, hij, hmin⟩ | ⟨rfl, hmin⟩
  · refine ⟨j - i + 1, by omega, ?_, fun d hd hdk => ?_⟩
    · rw [(iterate_up hx _).1 (by omega)]
      exact congrArg (fun l : Fin (S.numEnds e) => (Sum.inl (⟨e, l⟩, false) : S.Half))
          (Fin.ext (by simp; omega))
    · obtain ⟨d, rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
      rw [(iterate_up hx _).1 (by omega), markVal_mem_iff,
        hmin _ (by simp) (by simp [Fin.lt_def]; omega)]
      simp
  · refine ⟨S.numEnds e - i + 1, by omega, (iterate_up hx _).2 (by omega), fun d hd hdk => ?_⟩
    obtain ⟨d, rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
    rw [(iterate_up hx _).1 (by omega), markVal_mem_iff, hmin _ (by simp)]
    simp

/-- Going down an edge the link meets the last marked endpoint, or the crossing at the start. -/
theorem next_down (y : S.MarkHalf u) {x : S.Half} {e : C × Bool} {i : Fin (S.numEnds e + 1)}
    (hx : S.dartEquiv x = (⟨e, i⟩, true))
    (hy : (∃ (j : Fin (S.numEnds e)) (h : u (.inl ⟨e, j⟩) = true), y = .inl (⟨⟨e, j⟩, h⟩, true) ∧
        (j : ℕ) < i ∧ ∀ l : Fin (S.numEnds e), (l : ℕ) < i → j < l → u (.inl ⟨e, l⟩) = false) ∨
      (y = .inr (Frame.flip e, false) ∧
        ∀ l : Fin (S.numEnds e), (l : ℕ) < i → u (.inl ⟨e, l⟩) = false)) :
    ∃ k, 0 < k ∧ S.halfStep^[k] x = S.markVal u y ∧
      ∀ j, 0 < j → j < k → S.halfStep^[j] x ∉ Set.range (S.markVal u) := by
  have hi := i.isLt
  rcases hy with ⟨j, h, rfl, hij, hmin⟩ | ⟨rfl, hmin⟩
  · refine ⟨i - 1 - j + 1, by omega, ?_, fun d hd hdk => ?_⟩
    · rw [(iterate_down hx _).1 (by omega)]
      exact congrArg (fun l : Fin (S.numEnds e) => (Sum.inl (⟨e, l⟩, true) : S.Half))
          (Fin.ext (by simp; omega))
    · obtain ⟨d, rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
      rw [(iterate_down hx _).1 (by omega), markVal_mem_iff,
        hmin _ (by simp; omega) (by simp [Fin.lt_def]; omega)]
      simp
  · refine ⟨i + 1, by omega, (iterate_down hx _).2 rfl, fun d hd hdk => ?_⟩
    obtain ⟨d, rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
    rw [(iterate_down hx _).1 (by omega), markVal_mem_iff, hmin _ (by simp; omega)]
    simp

variable (S u)

/-- The marked halves of a chain. -/
abbrev Marked (ub : C → Bool) : Type :=
  {x : {h // S.IsSystemHalf h = true} // halfLabel u ub x.1 = true}

variable [Fintype C] {W : ArcSystem F} (w : W.FaceItem → Bool)

variable {S u w} in
omit [Fintype C] in
/-- A bijection of the marked endpoints in order gives one of the halves, along which the next
halves on the link correspond. -/
theorem isFirstReturn_markHalf (φ : S.MarkedEnd u ≃ W.MarkedEnd w)
    (hedge : ∀ p, (φ p).1.1 = p.1.1)
    (hmono : ∀ p q : S.MarkedEnd u, p.1.1 = q.1.1 →
      ((p.1.2 : ℕ) < q.1.2 ↔ ((φ p).1.2 : ℕ) < (φ q).1.2))
    {g : Equiv.Perm (S.MarkHalf u)} (hg : IsFirstReturn S.halfStep (S.markVal u) g) :
    IsFirstReturn W.halfStep (W.markVal w)
      ((Equiv.sumCongr (φ.prodCongr (Equiv.refl Bool)) (Equiv.refl _)).permCongr g) := by
  let ψ : S.MarkHalf u ≃ W.MarkHalf w :=
    Equiv.sumCongr (φ.prodCongr (Equiv.refl Bool)) (Equiv.refl _)
  refine ⟨W.markVal_injective w, fun x' => ?_⟩
  obtain ⟨x, rfl⟩ := ψ.surjective x'
  rw [show (ψ.permCongr g) (ψ x) = ψ (g x) by simp [Equiv.permCongr_apply]]
  have fwd : ∀ (e : C × Bool) (j : Fin (S.numEnds e)) (h : u (.inl ⟨e, j⟩) = true),
      ∃ (j' : Fin (W.numEnds e)) (h' : w (.inl ⟨e, j'⟩) = true),
        φ ⟨⟨e, j⟩, h⟩ = ⟨⟨e, j'⟩, h'⟩ := fun e j h => by
    obtain ⟨⟨⟨e', j'⟩, h'⟩, hp⟩ : ∃ p, φ ⟨⟨e, j⟩, h⟩ = p := ⟨_, rfl⟩
    obtain rfl : e' = e := (congrArg (fun p : W.MarkedEnd w => p.1.1) hp).symm.trans (hedge _)
    exact ⟨j', h', hp⟩
  have back : ∀ (e : C × Bool) (j' : Fin (W.numEnds e)) (h' : w (.inl ⟨e, j'⟩) = true),
      ∃ (j : Fin (S.numEnds e)) (h : u (.inl ⟨e, j⟩) = true),
        φ ⟨⟨e, j⟩, h⟩ = ⟨⟨e, j'⟩, h'⟩ := fun e j' h' => by
    obtain ⟨⟨⟨e', j⟩, h⟩, hp⟩ := φ.surjective ⟨⟨e, j'⟩, h'⟩
    obtain rfl : e' = e :=
      (hedge ⟨⟨e', j⟩, h⟩).symm.trans (congrArg (fun p : W.MarkedEnd w => p.1.1) hp)
    exact ⟨j, h, hp⟩
  have lt : ∀ {e : C × Bool} {j l : Fin (S.numEnds e)} {j' l' : Fin (W.numEnds e)} {h₁ h₂ h₁' h₂'},
      φ ⟨⟨e, j⟩, h₁⟩ = ⟨⟨e, j'⟩, h₁'⟩ → φ ⟨⟨e, l⟩, h₂⟩ = ⟨⟨e, l'⟩, h₂'⟩ →
        ((j : ℕ) < l ↔ (j' : ℕ) < l') := fun {e j l j' l' h₁ h₂ h₁' h₂'} ha hb =>
    (hmono ⟨⟨e, j⟩, h₁⟩ ⟨⟨e, l⟩, h₂⟩ rfl).trans (by rw [ha, hb])
  -- Going up from a place whose marked points above correspond.
  have up : ∀ (e : C × Bool) (i : Fin (S.numEnds e + 1)) (i' : Fin (W.numEnds e + 1)),
      (∀ j h j' h', φ ⟨⟨e, j⟩, h⟩ = ⟨⟨e, j'⟩, h'⟩ → ((i : ℕ) ≤ j ↔ (i' : ℕ) ≤ j')) →
      S.dartEquiv (S.markVal u x) = (⟨e, i⟩, false) →
      W.dartEquiv (W.markVal w (ψ x)) = (⟨e, i'⟩, false) →
      ∃ k, 0 < k ∧ W.halfStep^[k] (W.markVal w (ψ x)) = W.markVal w (ψ (g x)) ∧
        ∀ d, 0 < d → d < k → W.halfStep^[d] (W.markVal w (ψ x)) ∉ Set.range (W.markVal w) := by
    intro e i i' hii hx hx'
    by_cases hex : ∃ j : Fin (S.numEnds e), (i : ℕ) ≤ j ∧ u (.inl ⟨e, j⟩) = true
    · obtain ⟨j, ⟨hij, hj⟩, hmin⟩ := WellFounded.has_min wellFounded_lt {j | _ ∧ _} hex
      obtain ⟨k, hk, hk', hkj⟩ := next_up (.inl (⟨⟨e, j⟩, hj⟩, false)) hx
        (.inl ⟨j, hj, rfl, hij, fun l hl hlj =>
          Bool.eq_false_of_not_eq_true fun h => hmin l ⟨hl, h⟩ hlj⟩)
      rw [hg.eq_of_iterate hk hk' hkj]
      obtain ⟨j', hj', hjj⟩ := fwd e j hj
      refine next_up _ hx' (.inl ⟨j', hj', by simp [ψ, hjj], (hii _ _ _ _ hjj).1 hij,
        fun l' hl' hlj' => Bool.eq_false_of_not_eq_true fun h' => ?_⟩)
      obtain ⟨l, h, hll⟩ := back e l' h'
      exact hmin l ⟨(hii _ _ _ _ hll).2 hl', h⟩ ((lt hll hjj).2 hlj')
    · obtain ⟨k, hk, hk', hkj⟩ := next_up (.inr (Frame.flip (F.under e), true)) hx
        (.inr ⟨rfl, fun l hl => Bool.eq_false_of_not_eq_true fun h => hex ⟨l, hl, h⟩⟩)
      rw [hg.eq_of_iterate hk hk' hkj]
      refine next_up _ hx' (.inr ⟨rfl, fun l' hl' => Bool.eq_false_of_not_eq_true fun h' => ?_⟩)
      obtain ⟨l, h, hll⟩ := back e l' h'
      exact hex ⟨l, (hii _ _ _ _ hll).2 hl', h⟩
  have down : ∀ (e : C × Bool) (i : Fin (S.numEnds e + 1)) (i' : Fin (W.numEnds e + 1)),
      (∀ j h j' h', φ ⟨⟨e, j⟩, h⟩ = ⟨⟨e, j'⟩, h'⟩ → ((j : ℕ) < i ↔ (j' : ℕ) < i')) →
      S.dartEquiv (S.markVal u x) = (⟨e, i⟩, true) →
      W.dartEquiv (W.markVal w (ψ x)) = (⟨e, i'⟩, true) →
      ∃ k, 0 < k ∧ W.halfStep^[k] (W.markVal w (ψ x)) = W.markVal w (ψ (g x)) ∧
        ∀ d, 0 < d → d < k → W.halfStep^[d] (W.markVal w (ψ x)) ∉ Set.range (W.markVal w) := by
    intro e i i' hii hx hx'
    by_cases hex : ∃ j : Fin (S.numEnds e), (j : ℕ) < i ∧ u (.inl ⟨e, j⟩) = true
    · obtain ⟨j, ⟨hij, hj⟩, hmax⟩ := WellFounded.has_min (wellFounded_gt (α := Fin _))
        {j | _ ∧ _} hex
      obtain ⟨k, hk, hk', hkj⟩ := next_down (.inl (⟨⟨e, j⟩, hj⟩, true)) hx
        (.inl ⟨j, hj, rfl, hij, fun l hl hlj =>
          Bool.eq_false_of_not_eq_true fun h => hmax l ⟨hl, h⟩ hlj⟩)
      rw [hg.eq_of_iterate hk hk' hkj]
      obtain ⟨j', hj', hjj⟩ := fwd e j hj
      refine next_down _ hx' (.inl ⟨j', hj', by simp [ψ, hjj], (hii _ _ _ _ hjj).1 hij,
        fun l' hl' hlj' => Bool.eq_false_of_not_eq_true fun h' => ?_⟩)
      obtain ⟨l, h, hll⟩ := back e l' h'
      exact hmax l ⟨(hii _ _ _ _ hll).2 hl', h⟩ ((lt hjj hll).2 hlj')
    · obtain ⟨k, hk, hk', hkj⟩ := next_down (.inr (Frame.flip e, false)) hx
        (.inr ⟨rfl, fun l hl => Bool.eq_false_of_not_eq_true fun h => hex ⟨l, hl, h⟩⟩)
      rw [hg.eq_of_iterate hk hk' hkj]
      refine next_down _ hx' (.inr ⟨rfl, fun l' hl' => Bool.eq_false_of_not_eq_true fun h' => ?_⟩)
      obtain ⟨l, h, hll⟩ := back e l' h'
      exact hex ⟨l, (hii _ _ _ _ hll).2 hl', h⟩
  rcases x with ⟨⟨⟨e, p⟩, hp⟩, _ | _⟩ | ⟨k, _ | _⟩
  · obtain ⟨p', hp', hpp⟩ := fwd e p hp
    refine up e p.succ p'.succ (fun j h j' h' hjj => ?_) rfl (by simp [ψ, hpp, markVal]; rfl)
    simp only [Fin.val_succ]
    exact lt hpp hjj
  · obtain ⟨p', hp', hpp⟩ := fwd e p hp
    refine down e p.castSucc p'.castSucc (fun j h j' h' hjj => ?_) rfl
      (by simp [ψ, hpp, markVal]; rfl)
    simp only [Fin.val_castSucc]
    exact lt hjj hpp
  · exact up k 0 0 (fun j h j' h' _ => iff_of_true (Nat.zero_le _) (Nat.zero_le _)) rfl rfl
  · exact down (F.under.symm k) (Fin.last _) (Fin.last _)
      (fun j h j' h' _ => iff_of_true j.isLt j'.isLt) rfl rfl

variable {S u w}

/-- The marked halves among those at marked endpoints and at crossings. -/
def markedEmb (ub : C → Bool) (x : S.Marked u ub) : S.MarkHalf u :=
  match x with
  | ⟨⟨.inl (p, b), _⟩, h⟩ => .inl (⟨p, h⟩, b)
  | ⟨⟨.inr z, _⟩, _⟩ => .inr z

omit [Fintype C] in
theorem markVal_markedEmb (ub : C → Bool) (x : S.Marked u ub) :
    S.markVal u (markedEmb ub x) = x.1.1 := by
  obtain ⟨⟨⟨p, b⟩ | z, hx⟩, h⟩ := x <;> rfl

/-- The link between marked halves is found on all halves. -/
theorem restrict_chain_link_eq (hu : S.IsArcLabel u) (ub : C → Bool)
    {P : Equiv.Perm (S.Marked u ub)}
    (hP : IsFirstReturn S.halfStep (fun x : S.Marked u ub => x.1.1) P) (x : S.Marked u ub) :
    (((S.chain.restrict _ (isLabel_halfLabel hu ub)).link x).1.1 : S.Half) =
      S.halfTurn (P x).1.1 := by
  have h₁ : S.chain.link.trans S.chain.turn =
      returnPerm S.halfLink S.halfTurn S.IsSystemHalf :=
    Equiv.ext fun y => Subtype.ext (by
      rw [Equiv.trans_apply, chain_turn_val, chain_link, passLink_val, halfTurn_halfTurn])
  have h₂ := isFirstReturn_returnPerm S.halfLink S.halfTurn S.IsSystemHalf
  rw [← h₁] at h₂
  have h₃ := h₂.comp (isFirstReturn_returnPerm S.chain.link S.chain.turn
    fun y => halfLabel u ub y.1)
  rw [ArcChain.restrict_link, passLink_val, chain_turn_val]
  exact congrArg (fun Q : Equiv.Perm (S.Marked u ub) => S.halfTurn (Q x).1.1) (h₃.unique hP)

/-- **Systems in one order along the link have one chain.** -/
theorem exists_marksEquiv (hu : S.IsArcLabel u) (hw : W.IsArcLabel w) {ub wb : C → Bool}
    (hb : ∀ c, (S.band c && ub c) = (W.band c && wb c))
    (ι : {p // u p = true} → W.FaceItem)
    (hmate : ∀ (p : {p // u p = true}) (h : u (S.faceMate p) = true),
      ι ⟨S.faceMate p, h⟩ = W.faceMate (ι p))
    (hflip : ∀ (v : S.Event) (h : u (.inr v) = true) (h' : u (.inr (S.eventFlip v)) = true),
      ∃ v', ι ⟨.inr v, h⟩ = .inr v' ∧ ι ⟨.inr (S.eventFlip v), h'⟩ = .inr (W.eventFlip v'))
    (φ : S.MarkedEnd u ≃ W.MarkedEnd w) (hφ : ∀ p, ι ⟨.inl p.1, p.2⟩ = .inl (φ p).1)
    (hedge : ∀ p, (φ p).1.1 = p.1.1)
    (hmono : ∀ p q : S.MarkedEnd u, p.1.1 = q.1.1 →
      ((p.1.2 : ℕ) < q.1.2 ↔ ((φ p).1.2 : ℕ) < (φ q).1.2)) :
    ∃ Ψ : S.Marked u ub ≃ W.Marked w wb,
      (∀ x, Ψ ((S.chain.restrict _ (isLabel_halfLabel hu ub)).turn x) =
        (W.chain.restrict _ (isLabel_halfLabel hw wb)).turn (Ψ x)) ∧
      (∀ x, Ψ ((S.chain.restrict _ (isLabel_halfLabel hu ub)).link x) =
        (W.chain.restrict _ (isLabel_halfLabel hw wb)).link (Ψ x)) ∧
      (∀ x, Ψ ((S.chain.restrict _ (isLabel_halfLabel hu ub)).across x) =
        (W.chain.restrict _ (isLabel_halfLabel hw wb)).across (Ψ x)) ∧
      ∀ {K : Type} (g : S.FaceItem → K) (g' : W.FaceItem → K) (gb : C → K),
        (∀ p : S.MarkedEnd u, g' (.inl (φ p).1) = g (.inl p.1)) →
          ∀ x, halfLabel g' gb (Ψ x).1.1 = halfLabel g gb x.1.1 := by
  have hbS : ∀ (z : (C × Bool) × Bool), S.IsSystemHalf (.inr z) = true →
      halfLabel u ub (.inr z : S.Half) = true →
      W.IsSystemHalf (.inr z) = true ∧ halfLabel w wb (.inr z : W.Half) = true := fun z h₁ h₂ => by
    have := hb z.1.1
    simp only [IsSystemHalf, halfLabel, Sum.elim_inr] at h₁ h₂ ⊢
    rwa [h₁, h₂, Bool.and_self, eq_comm, Bool.and_eq_true] at this
  have hbW : ∀ (z : (C × Bool) × Bool), W.IsSystemHalf (.inr z) = true →
      halfLabel w wb (.inr z : W.Half) = true →
      S.IsSystemHalf (.inr z) = true ∧ halfLabel u ub (.inr z : S.Half) = true := fun z h₁ h₂ => by
    have := hb z.1.1
    simp only [IsSystemHalf, halfLabel, Sum.elim_inr] at h₁ h₂ ⊢
    rwa [h₁, h₂, Bool.and_self, Bool.and_eq_true] at this
  let Ψ : S.Marked u ub ≃ W.Marked w wb :=
    { toFun := fun x => match x with
        | ⟨⟨.inl (p, b), _⟩, h⟩ => ⟨⟨.inl ((φ ⟨p, h⟩).1, b), rfl⟩, (φ ⟨p, h⟩).2⟩
        | ⟨⟨.inr z, h₁⟩, h₂⟩ => ⟨⟨.inr z, (hbS z h₁ h₂).1⟩, (hbS z h₁ h₂).2⟩
      invFun := fun x => match x with
        | ⟨⟨.inl (p, b), _⟩, h⟩ => ⟨⟨.inl ((φ.symm ⟨p, h⟩).1, b), rfl⟩, (φ.symm ⟨p, h⟩).2⟩
        | ⟨⟨.inr z, h₁⟩, h₂⟩ => ⟨⟨.inr z, (hbW z h₁ h₂).1⟩, (hbW z h₁ h₂).2⟩
      left_inv := by rintro ⟨⟨⟨p, b⟩ | z, h₁⟩, h₂⟩ <;> simp
      right_inv := by rintro ⟨⟨⟨p, b⟩ | z, h₁⟩, h₂⟩ <;> simp }
  let ψ : S.MarkHalf u ≃ W.MarkHalf w :=
    Equiv.sumCongr (φ.prodCongr (Equiv.refl Bool)) (Equiv.refl _)
  have hΨemb : ∀ x, markedEmb wb (Ψ x) = ψ (markedEmb ub x) := by
    rintro ⟨⟨⟨p, b⟩ | z, h₁⟩, h₂⟩ <;> rfl
  have hturn : ∀ x, Ψ ((S.chain.restrict _ (isLabel_halfLabel hu ub)).turn x) =
      (W.chain.restrict _ (isLabel_halfLabel hw wb)).turn (Ψ x) := by
    rintro ⟨⟨⟨p, b⟩ | z, h₁⟩, h₂⟩ <;> rfl
  refine ⟨Ψ, hturn, fun x => ?_, fun x => ?_, fun g g' gb hg x => ?_⟩
  · obtain ⟨gS, hgS⟩ := exists_isFirstReturn S.halfStep (S.markVal_injective u)
    have hgW := isFirstReturn_markHalf φ hedge hmono hgS
    have hinjS : Injective (markedEmb (S := S) (u := u) ub) := fun a b h =>
      Subtype.ext (Subtype.ext (by rw [← markVal_markedEmb, ← markVal_markedEmb, h]))
    obtain ⟨Q, hQ⟩ := exists_isFirstReturn gS hinjS
    have hS : IsFirstReturn S.halfStep (fun x : S.Marked u ub => x.1.1) Q :=
      (funext fun y => markVal_markedEmb ub y) ▸ hgS.comp hQ
    have hQ' : IsFirstReturn ((ψ).permCongr gS) (markedEmb wb) (Ψ.permCongr Q) := by
      refine ⟨fun a b h => Ψ.symm.injective (hinjS (ψ.injective (by
        rw [← hΨemb, ← hΨemb, Equiv.apply_symm_apply, Equiv.apply_symm_apply, h]))), fun y => ?_⟩
      obtain ⟨y, rfl⟩ := Ψ.surjective y
      have it : ∀ k, (ψ.permCongr gS)^[k] (markedEmb wb (Ψ y)) = ψ (gS^[k] (markedEmb ub y)) :=
        fun k => by
          induction k with
          | zero => exact hΨemb y
          | succ k ih =>
            rw [iterate_succ_apply', ih, iterate_succ_apply']
            simp [Equiv.permCongr_apply]
      obtain ⟨k, hk, hk', hj⟩ := hQ.exists_iterate y
      refine ⟨k, hk, ?_, fun j hj0 hjk => ?_⟩
      · rw [it, hk', Equiv.permCongr_apply, Equiv.symm_apply_apply, hΨemb]
      · rintro ⟨z, hz⟩
        obtain ⟨z, rfl⟩ := Ψ.surjective z
        rw [hΨemb, it] at hz
        exact hj j hj0 hjk ⟨z, ψ.injective hz⟩
    have hW : IsFirstReturn W.halfStep (fun x : W.Marked w wb => x.1.1) (Ψ.permCongr Q) :=
      (funext fun y => markVal_markedEmb wb y) ▸ hgW.comp hQ'
    have hnext : (S.chain.restrict _ (isLabel_halfLabel hu ub)).link x =
        (S.chain.restrict _ (isLabel_halfLabel hu ub)).turn (Q x) :=
      Subtype.ext (Subtype.ext (restrict_chain_link_eq hu ub hS x))
    rw [hnext, hturn]
    refine Subtype.ext (Subtype.ext ?_)
    rw [restrict_chain_link_eq hw wb hW, ArcChain.restrict_turn_val, chain_turn_val,
      Equiv.permCongr_apply, Equiv.symm_apply_apply]
  · obtain ⟨⟨⟨p, b⟩ | z, h₁⟩, h₂⟩ := x
    · have hmark : ∀ {a c : S.FaceItem × Bool}, S.SameSide a c → u a.1 = u c.1 := fun h =>
        hu.eq S h.arcOf_eq
      have key : ∀ a c, S.SameSide a c → ∀ (ha : u a.1 = true) (hc : u c.1 = true),
          W.SameSide (ι ⟨a.1, ha⟩, a.2) (ι ⟨c.1, hc⟩, c.2) := by
        intro a c hac
        induction hac with
        | rel a c hac =>
          intro ha hc
          rcases hac with rfl | rfl
          · refine Relation.EqvGen.rel _ _ (Or.inl ?_)
            exact Prod.ext (hmate ⟨a.1, ha⟩ hc).symm rfl
          · obtain ⟨q | v, i⟩ := a
            · exact Relation.EqvGen.refl _
            · obtain ⟨v', hv, hv'⟩ := hflip v ha hc
              refine Relation.EqvGen.rel _ _ (Or.inr ?_)
              show (W.flipItem (ι ⟨.inr v, ha⟩), i) = (ι ⟨.inr (S.eventFlip v), hc⟩, i)
              rw [hv, hv']
              rfl
        | refl a => exact fun _ _ => Relation.EqvGen.refl _
        | symm a c _ ih => exact fun ha hc => (ih hc ha).symm
        | trans a c d h h' ih ih' =>
          exact fun ha hd => (ih ha (hmark h ▸ ha)).trans _ _ _ (ih' (hmark h ▸ ha) hd)
      let q := S.otherSide (p, b)
      have hq := (S.otherSide_spec (p, b)).2.1
      have hq2 : u (.inl q.1) = true := (hmark hq).symm.trans h₂
      have hside := key _ _ hq h₂ hq2
      rw [hφ ⟨p, h₂⟩, hφ ⟨q.1, hq2⟩] at hside
      have hne : ((φ ⟨q.1, hq2⟩).1, q.2) ≠ ((φ ⟨p, h₂⟩).1, b) := fun h =>
        (S.otherSide_spec (p, b)).1
          (congrArg Subtype.val (φ.injective (Subtype.ext (congrArg Prod.fst h))))
      refine Subtype.ext (Subtype.ext ?_)
      exact congrArg Sum.inl (W.otherSide_eq hne hside).symm
    · rfl
  · obtain ⟨⟨⟨p, b⟩ | z, h₁⟩, h₂⟩ := x
    · exact hg ⟨p, h₂⟩
    · rfl

end ArcSystem

end Canon.Flyping
