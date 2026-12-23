import Canon.Other.Proofs.Braid.Closure
import Canon.Other.Proofs.Lemmas.Knot.ProjectionComponents
import Mathlib.GroupTheory.Perm.Cycle.Basic

/-!
# Components of a closed braid

The components of the diagram of a closed braid correspond to the cycles of the permutation of
the braid: we label each slot by the position at the top of the braid from which its strand comes.
-/

noncomputable section

namespace Canon.BraidWord

open Equiv BraidGroup

variable {n : ℕ} {w : BraidWord n}

/-- The top end of the strand that lies in position `p` just above the crossing number `k`. -/
def topOf (w : BraidWord n) (k : ℕ) (p : Fin n) : Fin n := toPerm (ofWord (w.take k)) p

/-- A letter touches its own position and the next one. -/
theorem touches_iff {c : Fin w.length} {p : Fin n} :
    w.Touches c p ↔ (p : ℕ) = (w.get c).1 ∨ (p : ℕ) = (w.get c).1 + 1 := by
  simp [Touches, BraidGroup.left, BraidGroup.right, Fin.ext_iff]

theorem topOf_succ (c : Fin w.length) (p : Fin n) :
    topOf w (c + 1) p =
      topOf w c (Equiv.swap (left (w.get c).1) (right (w.get c).1) p) := by
  unfold topOf
  rw [List.take_succ_eq_append_getElem c.isLt, ofWord_append]
  simp only [List.get_eq_getElem, ofWord_cons, ofWord_nil, mul_one, map_mul, Equiv.Perm.mul_apply]
  cases (w[(c : ℕ)]).2 <;> simp

theorem topOf_zero (p : Fin n) : topOf w 0 p = p := by simp [topOf]

theorem topOf_length (p : Fin n) : topOf w w.length p = toPerm (ofWord w) p := by simp [topOf]

/-- A position that no crossing touches on the way keeps its strand. -/
theorem topOf_eq_of_untouched {k m : ℕ} (hkm : k ≤ m) (hm : m ≤ w.length) (p : Fin n)
    (h : ∀ c : Fin w.length, k ≤ c → (c : ℕ) < m → ¬ w.Touches c p) :
    topOf w m p = topOf w k p := by
  induction m, hkm using Nat.le_induction with
  | base => rfl
  | succ m hkm ih =>
    have hc := h ⟨m, hm⟩ hkm (Nat.lt_succ_self m)
    rw [show m + 1 = ((⟨m, hm⟩ : Fin w.length) : ℕ) + 1 from rfl, topOf_succ,
      Equiv.swap_apply_of_ne_of_ne (fun e => hc (.inl e)) (fun e => hc (.inr e))]
    exact ih (by omega) fun c h₁ h₂ => h c h₁ (by omega)

/-- The next crossing in a position is the nearest one below, or, below the last one, the
first. -/
theorem nextCrossing_spec {c : Fin w.length} {p : Fin n} (h : w.Touches c p) :
    (c < w.nextCrossing p c ∧
      ∀ j, c < j → j < w.nextCrossing p c → ¬ w.Touches j p) ∨
    ((∀ j, c < j → ¬ w.Touches j p) ∧ ∀ j, j < w.nextCrossing p c → ¬ w.Touches j p) := by
  unfold nextCrossing
  set l := (List.finRange w.length).filter fun c => w.Touches c p
  have hmem : ∀ j, w.Touches j p ↔ j ∈ l := fun j => by simp [l]
  have hl : l.Pairwise (· < ·) := (List.pairwise_lt_finRange _).filter _
  have hmono : StrictMono l.get := List.sortedLT_iff_strictMono_get.1 hl.sortedLT
  obtain ⟨⟨i, hi⟩, rfl⟩ := List.mem_iff_get.1 ((hmem c).1 h)
  rw [List.get_eq_getElem, List.formPerm_apply_getElem l (hl.imp ne_of_lt) i hi]
  rcases lt_or_ge (i + 1) l.length with h' | h'
  · left
    simp only [Nat.mod_eq_of_lt h']
    refine ⟨hmono (show (⟨i, hi⟩ : Fin l.length) < ⟨i + 1, h'⟩ from Nat.lt_succ_self i),
      fun j h₁ h₂ hj => ?_⟩
    obtain ⟨⟨k, hk⟩, rfl⟩ := List.mem_iff_get.1 ((hmem j).1 hj)
    have e₁ : i < k := hmono.lt_iff_lt.1 (show l.get ⟨i, hi⟩ < l.get ⟨k, hk⟩ from h₁)
    have e₂ : k < i + 1 := hmono.lt_iff_lt.1 (show l.get ⟨k, hk⟩ < l.get ⟨i + 1, h'⟩ from h₂)
    omega
  · right
    have e : (i + 1) % l.length = 0 := by
      rw [show i + 1 = l.length by omega, Nat.mod_self]
    simp only [e]
    refine ⟨fun j h₁ hj => ?_, fun j h₁ hj => ?_⟩
    all_goals obtain ⟨⟨k, hk⟩, rfl⟩ := List.mem_iff_get.1 ((hmem j).1 hj)
    · have : i < k := hmono.lt_iff_lt.1 (show l.get ⟨i, hi⟩ < l.get ⟨k, hk⟩ from h₁)
      omega
    · exact Nat.not_lt_zero k
        (hmono.lt_iff_lt.1 (show l.get ⟨k, hk⟩ < l.get ⟨0, by omega⟩ from h₁))

/-- The slot at a crossing, in a given position, at the bottom (`out`) or at the top. -/
def slotOf (w : BraidWord n) (c : Fin w.length) (out : Bool) (p : Fin n) :
    Fin w.length × Fin 4 :=
  (c, slotAt (w.get c).2 out (decide (p = right (w.get c).1)))

theorem slotPos_slotOf {c : Fin w.length} {p : Fin n} (h : w.Touches c p) (out : Bool) :
    w.slotPos (slotOf w c out p) = p :=
  w.slotPos_mk h out

theorem slotIsOut_slotOf (c : Fin w.length) (out : Bool) (p : Fin n) :
    w.slotIsOut (slotOf w c out p) = out :=
  w.slotIsOut_mk c out _

theorem slotOf_slotPos (x : Fin w.length × Fin 4) :
    slotOf w x.1 (w.slotIsOut x) (w.slotPos x) = x := by
  obtain ⟨c, s⟩ := x
  have hr : decide (w.slotPos (c, s) = right (w.get c).1) = slotIsRight (w.get c).2 s := by
    unfold slotPos
    cases slotIsRight (w.get c).2 s <;> simp [left_ne_right]
  simp only [slotOf, hr]
  exact Prod.ext rfl (slotAt_slotIsRight _ _)

theorem opposite_slotOf {c : Fin w.length} {p : Fin n} (h : w.Touches c p) (out : Bool) :
    w.closureDiagram.opposite (slotOf w c out p) =
      slotOf w c (!out) (Equiv.swap (left (w.get c).1) (right (w.get c).1) p) := by
  unfold UnorientedDiagram.opposite slotOf
  refine Prod.ext rfl ?_
  rcases h with h | h <;> subst h <;>
    simp only [Equiv.swap_apply_left, Equiv.swap_apply_right, decide_true, left_ne_right,
      decide_false] <;>
    cases (w.get c).2 <;> cases out <;> rfl

theorem edge_slotOf_out {c : Fin w.length} {p : Fin n} (h : w.Touches c p) :
    w.closureDiagram.edge (slotOf w c true p) = slotOf w (w.nextCrossing p c) false p := by
  show w.closureEdge (slotOf w c true p) = _
  simp only [closureEdge, slotIsOut_slotOf, slotPos_slotOf h]
  rfl

/-- The top end of the strand through a slot. -/
def slotTop (w : BraidWord n) (x : Fin w.length × Fin 4) : Fin n :=
  topOf w (x.1 + if w.slotIsOut x then 1 else 0) (w.slotPos x)

theorem slotTop_slotOf {c : Fin w.length} {p : Fin n} (h : w.Touches c p) (out : Bool) :
    slotTop w (slotOf w c out p) = topOf w (c + if out then 1 else 0) p := by
  simp only [slotTop, slotIsOut_slotOf, slotPos_slotOf h]
  rfl

theorem touches_swap {c : Fin w.length} {p : Fin n} (h : w.Touches c p) :
    w.Touches c (Equiv.swap (left (w.get c).1) (right (w.get c).1) p) := by
  rcases h with h | h <;> subst h <;> simp [Touches]

theorem slotTop_opposite (x : Fin w.length × Fin 4) :
    slotTop w (w.closureDiagram.opposite x) = slotTop w x := by
  have h := w.touches_slotPos x
  rw [← slotOf_slotPos x, opposite_slotOf h, slotTop_slotOf (touches_swap h), slotTop_slotOf h]
  cases w.slotIsOut x
  · simp [topOf_succ]
  · simp [topOf_succ]

theorem sameCycle_slotTop_edge_out {c : Fin w.length} {p : Fin n} (h : w.Touches c p) :
    (toPerm (ofWord w)).SameCycle (slotTop w (slotOf w (w.nextCrossing p c) false p))
      (slotTop w (slotOf w c true p)) := by
  rw [slotTop_slotOf (w.touches_nextCrossing h), slotTop_slotOf h]
  simp only [Bool.false_eq_true, if_false, if_true, add_zero]
  rcases nextCrossing_spec h with ⟨hlt, hb⟩ | ⟨ha, hb⟩
  · rw [topOf_eq_of_untouched (m := (w.nextCrossing p c : ℕ))
      (Nat.succ_le_of_lt (Fin.lt_def.1 hlt)) (Fin.isLt _).le p fun j h₁ h₂ => hb j h₁ h₂]
  · rw [← topOf_eq_of_untouched (Nat.succ_le_of_lt c.isLt) le_rfl p fun j h₁ _ => ha j h₁,
      topOf_length, topOf_eq_of_untouched (Nat.zero_le _) (Fin.isLt _).le p fun j _ h₂ => hb j h₂,
      topOf_zero]
    exact Equiv.Perm.sameCycle_apply_right.2 (.refl _ _)

theorem sameCycle_slotTop_of_rel {x y : Fin w.length × Fin 4}
    (h : generatedSetoid w.closureDiagram.edge w.closureDiagram.opposite x y) :
    (toPerm (ofWord w)).SameCycle (slotTop w x) (slotTop w y) := by
  induction h with
  | rel x y r =>
    rcases r with rfl | rfl
    · cases ho : w.slotIsOut x
      · have e : w.slotIsOut (w.closureEdge x) = true := by rw [slotIsOut_closureEdge, ho]; rfl
        have ht := w.touches_slotPos (w.closureEdge x)
        have hx : w.closureEdge x = slotOf w (w.closureEdge x).1 true
            (w.slotPos (w.closureEdge x)) := by
          conv_lhs => rw [← slotOf_slotPos (w.closureEdge x), e]
        have hxe : x = slotOf w (w.nextCrossing (w.slotPos (w.closureEdge x)) (w.closureEdge x).1)
            false (w.slotPos (w.closureEdge x)) := by
          rw [← edge_slotOf_out ht, ← hx]
          exact (w.closureEdge_closureEdge x).symm
        show Equiv.Perm.SameCycle _ _ (slotTop w (w.closureEdge x))
        conv_lhs => rw [hxe]
        conv_rhs => rw [hx]
        exact sameCycle_slotTop_edge_out ht
      · have hx : x = slotOf w x.1 true (w.slotPos x) := by
          conv_lhs => rw [← slotOf_slotPos x, ho]
        have ht := w.touches_slotPos x
        rw [hx, edge_slotOf_out ht]
        exact (sameCycle_slotTop_edge_out ht).symm
    · exact slotTop_opposite x ▸ .refl _ _
  | refl x => exact .refl _ _
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih ih' => exact ih.trans ih'

/-- The crossing `c` is the highest one in position `p`. -/
def IsFirst (w : BraidWord n) (c : Fin w.length) (p : Fin n) : Prop :=
  w.Touches c p ∧ ∀ j, j < c → ¬ w.Touches j p

theorem IsFirst.topOf_eq {c : Fin w.length} {p : Fin n} (h : IsFirst w c p) :
    topOf w c p = p := by
  rw [topOf_eq_of_untouched (Nat.zero_le _) c.isLt.le p fun j _ h₂ => h.2 j h₂, topOf_zero]

theorem IsFirst.unique {c c' : Fin w.length} {p : Fin n} (h : IsFirst w c p)
    (h' : IsFirst w c' p) : c = c' :=
  le_antisymm (not_lt.1 fun e => h.2 c' e h'.1) (not_lt.1 fun e => h'.2 c e h.1)

/-- Each top slot is joined to the highest slot of its strand. -/
theorem exists_isFirst_rel (c : Fin w.length) (p : Fin n) (h : w.Touches c p) :
    ∃ d, IsFirst w d (topOf w c p) ∧
      generatedSetoid w.closureDiagram.edge w.closureDiagram.opposite
        (slotOf w c false p) (slotOf w d false (topOf w c p)) := by
  classical
  induction hk : (c : ℕ) using Nat.strongRecOn generalizing c p with
  | _ k ih =>
    subst hk
    by_cases hf : IsFirst w c p
    · exact hf.topOf_eq.symm ▸ ⟨c, hf, .refl _⟩
    · obtain ⟨d, hd, hmax⟩ := Finset.exists_max_image
        (Finset.univ.filter fun j => j < c ∧ w.Touches j p) id <| by
          simp only [IsFirst, h, true_and, not_forall, not_not] at hf
          obtain ⟨j, hj, hj'⟩ := hf
          exact ⟨j, by simp [hj, hj']⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd hmax
      have hb : ∀ j, d < j → j < c → ¬ w.Touches j p := fun j h₁ h₂ h₃ =>
        absurd (hmax j ⟨h₂, h₃⟩) (not_le.2 h₁)
      have hnext : w.nextCrossing p d = c := by
        rcases nextCrossing_spec hd.2 with ⟨h₁, h₂⟩ | ⟨h₁, -⟩
        · rcases lt_trichotomy (w.nextCrossing p d) c with e | e | e
          · exact absurd (w.touches_nextCrossing hd.2) (hb _ h₁ e)
          · exact e
          · exact absurd h (h₂ c hd.1 e)
        · exact absurd h (h₁ c hd.1)
      set q := Equiv.swap (left (w.get d).1) (right (w.get d).1) p with hq
      have htop : topOf w c p = topOf w d q := by
        rw [topOf_eq_of_untouched (Nat.succ_le_of_lt hd.1) c.isLt.le p
          fun j h₁ h₂ => hb j h₁ h₂, topOf_succ]
      obtain ⟨e, he, hr⟩ := ih d hd.1 d q (touches_swap hd.2) rfl
      refine ⟨e, htop ▸ he, htop ▸ .trans _ _ _ ?_ hr⟩
      refine .trans _ (slotOf w d true p) _ (.symm _ _ (.rel _ _ (.inl ?_))) (.rel _ _ (.inr ?_))
      · rw [edge_slotOf_out hd.2, hnext]
      · exact opposite_slotOf hd.2 true

/-- The position `p` is moved by some letter. -/
def IsTouched (w : BraidWord n) (p : Fin n) : Prop := ∃ c, w.Touches c p

/-- In a touched position there is a highest crossing. -/
theorem exists_isFirst {p : Fin n} (h : ∃ c, w.Touches c p) : ∃ c, IsFirst w c p := by
  classical
  obtain ⟨c, hc⟩ := h
  obtain ⟨d, hd, hmin⟩ := Finset.exists_min_image
    (Finset.univ.filter fun j => w.Touches j p) id ⟨c, by simp [hc]⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd hmin
  exact ⟨d, hd, fun j h₁ h₂ => absurd (hmin j h₂) (not_le.2 h₁)⟩

theorem toPerm_eq_self_of_untouched {p : Fin n} (h : ¬ IsTouched w p) :
    toPerm (ofWord w) p = p := by
  rw [← topOf_length, topOf_eq_of_untouched (Nat.zero_le _) le_rfl p
    fun j _ _ hj => h ⟨j, hj⟩, topOf_zero]

/-- The highest slot of a strand is joined to the highest slot of the strand that continues it. -/
theorem exists_isFirst_rel_toPerm {c : Fin w.length} {p : Fin n} (h : IsFirst w c p) :
    ∃ d, IsFirst w d (toPerm (ofWord w) p) ∧
      generatedSetoid w.closureDiagram.edge w.closureDiagram.opposite
        (slotOf w c false p) (slotOf w d false (toPerm (ofWord w) p)) := by
  classical
  obtain ⟨e, he, hmax⟩ := Finset.exists_max_image
    (Finset.univ.filter fun j => w.Touches j p) id ⟨c, by simp [h.1]⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he hmax
  have ha : ∀ j, e < j → ¬ w.Touches j p := fun j h₁ h₂ => absurd (hmax j h₂) (not_le.2 h₁)
  have hnext : w.nextCrossing p e = c := by
    rcases nextCrossing_spec he with ⟨h₁, -⟩ | ⟨-, h₂⟩
    · exact absurd (w.touches_nextCrossing he) (ha _ h₁)
    · exact (IsFirst.unique h ⟨w.touches_nextCrossing he, h₂⟩).symm
  have htop : topOf w e (Equiv.swap (left (w.get e).1) (right (w.get e).1) p) =
      toPerm (ofWord w) p := by
    rw [← topOf_succ, ← topOf_eq_of_untouched (Nat.succ_le_of_lt e.isLt) le_rfl p
      fun j h₁ _ => ha j h₁, topOf_length]
  obtain ⟨d, hd, hr⟩ := exists_isFirst_rel e _ (touches_swap he)
  rw [htop] at hd hr
  refine ⟨d, hd, .trans _ _ _ ?_ hr⟩
  refine .trans _ (slotOf w e true p) _ (.symm _ _ (.rel _ _ (.inl ?_))) (.rel _ _ (.inr ?_))
  · rw [edge_slotOf_out he, hnext]
  · exact opposite_slotOf he true

theorem rel_of_sameCycle {c d : Fin w.length} {p q : Fin n} (hc : IsFirst w c p)
    (hd : IsFirst w d q) (h : (toPerm (ofWord w)).SameCycle p q) :
    generatedSetoid w.closureDiagram.edge w.closureDiagram.opposite
      (slotOf w c false p) (slotOf w d false q) := by
  obtain ⟨i, rfl⟩ := h.exists_nat_pow_eq
  suffices ∀ i : ℕ, ∃ d, IsFirst w d ((toPerm (ofWord w) ^ i) p) ∧
      generatedSetoid w.closureDiagram.edge w.closureDiagram.opposite
        (slotOf w c false p) (slotOf w d false ((toPerm (ofWord w) ^ i) p)) by
    obtain ⟨d', hd', hr⟩ := this i
    exact hd.unique hd' ▸ hr
  intro i
  induction i with
  | zero => exact ⟨c, by simpa using hc, by simpa using .refl _⟩
  | succ i ih =>
    obtain ⟨e, he, hr⟩ := ih
    obtain ⟨d, hd, hr'⟩ := exists_isFirst_rel_toPerm he
    rw [pow_succ', Equiv.Perm.mul_apply]
    exact ⟨d, hd, .trans _ _ _ hr hr'⟩

/-- Each slot is joined to a highest slot whose position lies in the cycle of its label. -/
theorem exists_rel_first (x : Fin w.length × Fin 4) :
    ∃ (d : Fin w.length) (q : Fin n), IsFirst w d q ∧
      generatedSetoid w.closureDiagram.edge w.closureDiagram.opposite x (slotOf w d false q) := by
  have h := w.touches_slotPos x
  cases ho : w.slotIsOut x
  · obtain ⟨d, hd, hr⟩ := exists_isFirst_rel x.1 _ h
    exact ⟨d, _, hd, by simpa only [← ho, slotOf_slotPos] using hr⟩
  · obtain ⟨d, hd, hr⟩ := exists_isFirst_rel _ _ (w.touches_nextCrossing h)
    refine ⟨d, _, hd, .trans _ _ _ (.rel _ _ (.inl ?_)) hr⟩
    rw [← edge_slotOf_out h, ← ho, slotOf_slotPos]

/-- A closed braid has one component for each cycle of the permutation of the braid, fixed
positions included. -/
theorem numComponents_closureDiagram (w : BraidWord n) :
    w.closureDiagram.numComponents =
      Nat.card (Quotient (Equiv.Perm.SameCycle.setoid (toPerm (ofWord w)))) := by
  classical
  set π := toPerm (ofWord w)
  let G := generatedSetoid w.closureDiagram.edge w.closureDiagram.opposite
  let f : Quotient G ⊕ {p : Fin n // ¬ IsTouched w p} →
      Quotient (Equiv.Perm.SameCycle.setoid π) :=
    Sum.elim (Quotient.lift (fun x => Quotient.mk _ (slotTop w x))
      fun x y h => Quotient.sound (sameCycle_slotTop_of_rel h)) fun p => Quotient.mk _ p.1
  have hlabel : ∀ x, ∃ d q, IsFirst w d q ∧ G x (slotOf w d false q) ∧
      π.SameCycle (slotTop w x) q := by
    intro x
    obtain ⟨d, q, hd, hr⟩ := exists_rel_first x
    have h := sameCycle_slotTop_of_rel hr
    rw [slotTop_slotOf hd.1] at h
    exact ⟨d, q, hd, hr, by simpa [hd.topOf_eq] using h⟩
  have hfix : ∀ {p q : Fin n}, ¬ IsTouched w p → π.SameCycle p q → q = p := fun hp h =>
    (Equiv.Perm.SameCycle.eq_of_left h (toPerm_eq_self_of_untouched hp)).symm
  have hf : Function.Bijective f := by
    refine ⟨?_, fun z => ?_⟩
    · rintro (a | ⟨p, hp⟩) (b | ⟨q, hq⟩) h
      · induction a using Quotient.inductionOn with | _ x => ?_
        induction b using Quotient.inductionOn with | _ y => ?_
        obtain ⟨d, q, hd, hr, hq⟩ := hlabel x
        obtain ⟨d', q', hd', hr', hq'⟩ := hlabel y
        have e : π.SameCycle (slotTop w x) (slotTop w y) := Quotient.exact h
        exact congrArg Sum.inl (Quotient.sound (.trans _ _ _ hr (.trans _ _ _
          (rel_of_sameCycle hd hd' (hq.symm.trans (e.trans hq'))) (.symm _ _ hr'))))
      · induction a using Quotient.inductionOn with | _ x => ?_
        obtain ⟨d, r, hd, -, hr⟩ := hlabel x
        have e : π.SameCycle q (slotTop w x) := (Quotient.exact h).symm
        exact absurd (hfix hq (e.trans hr) ▸ ⟨d, hd.1⟩) hq
      · induction b using Quotient.inductionOn with | _ x => ?_
        obtain ⟨d, r, hd, -, hr⟩ := hlabel x
        have e : π.SameCycle p (slotTop w x) := Quotient.exact h
        exact absurd (hfix hp (e.trans hr) ▸ ⟨d, hd.1⟩) hp
      · exact congrArg Sum.inr (Subtype.ext (hfix hp (Quotient.exact h)).symm)
    · induction z using Quotient.inductionOn with | _ p => ?_
      by_cases hp : IsTouched w p
      · obtain ⟨c, hc⟩ := hp
        obtain ⟨d, hd, hmin⟩ := Finset.exists_min_image
          (Finset.univ.filter fun j => w.Touches j p) id ⟨c, by simp [hc]⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd hmin
        have hF : IsFirst w d p := ⟨hd, fun j h₁ h₂ => absurd (hmin j h₂) (not_le.2 h₁)⟩
        refine ⟨.inl (Quotient.mk G (slotOf w d false p)), congrArg (Quotient.mk _) ?_⟩
        rw [slotTop_slotOf hd]
        simpa using hF.topOf_eq
      · exact ⟨.inr ⟨p, hp⟩, rfl⟩
  have hfree : w.closureDiagram.numFreeCircles = Nat.card {p : Fin n // ¬ IsTouched w p} := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    simp only [closureDiagram]
    exact congrArg Finset.card (Finset.filter_congr fun p _ => not_exists.symm)
  rw [UnorientedDiagram.numComponents,
    numClassesUnder_eq_card_quotient w.closureDiagram.edge_injective
      w.closureDiagram.opposite_involutive.injective, hfree,
    ← Nat.card_sum]
  exact Nat.card_eq_of_bijective f hf

end Canon.BraidWord
