import Canon.Other.Proofs.KnotPolynomial.Kauffman
import Canon.Other.Proofs.Lemmas.KnotPolynomial.KauffmanBraid.Edges
import Canon.Other.Proofs.Lemmas.KnotPolynomial.KauffmanInvariance
import Canon.Other.Proofs.Lemmas.KnotPolynomial.Skein.ClosedBraid.Rotation

/-!
# Regular isotopy of closed braid diagrams

Cancelling a letter against its inverse is a second move on the closed-up diagram, the braid
relation between positive letters is a third move, and exchanging distant letters or rotating
the word renumbers the crossings. So a regular invariant is unchanged by all of these.
-/

namespace Canon

namespace BraidWord

open BraidGroup UnorientedDiagram

variable {n : ℕ} {R : Type*} [CommRing R] {κ : Rˣ} {Φ : UnorientedDiagram → R}

theorem regularEquiv_of_isReidemeisterTwo {n' : ℕ} {w : BraidWord n} {w' : BraidWord n'}
    (h : w.closureDiagram.toUnorientedDiagram.IsReidemeisterTwo
      w'.closureDiagram.toUnorientedDiagram) :
    w.closureDiagram.toUnorientedDiagram.RegularEquiv w'.closureDiagram.toUnorientedDiagram :=
  .rel _ _ (.inr ⟨_, _, isIso_refl _, isIso_refl _, w.isPlanar_closureDiagram,
    w'.isPlanar_closureDiagram, .inl (.inl h)⟩)

theorem regularEquiv_of_isReidemeisterThree {w w' : BraidWord n}
    (h : w.closureDiagram.toUnorientedDiagram.IsReidemeisterThree
      w'.closureDiagram.toUnorientedDiagram) :
    w.closureDiagram.toUnorientedDiagram.RegularEquiv w'.closureDiagram.toUnorientedDiagram :=
  .rel _ _ (.inr ⟨_, _, isIso_refl _, isIso_refl _, w.isPlanar_closureDiagram,
    w'.isPlanar_closureDiagram, .inl (.inr h)⟩)

/-- A renumbering that keeps the order along every position keeps which letter follows which. -/
theorem nextCrossing_map_of_lt {w w' : BraidWord n} (e : Fin w.length ≃ Fin w'.length)
    (hget : ∀ c, w'.get (e c) = w.get c)
    (hmono : ∀ p c d, w.Touches c p → w.Touches d p → c < d → e c < e d) (c : Fin w.length)
    (p : Fin n) (hc : w.Touches c p) :
    w'.nextCrossing p (e c) = e (w.nextCrossing p c) := by
  have hT : ∀ d, w'.Touches (e d) p ↔ w.Touches d p := fun d => by
    unfold Touches
    rw [hget]
  have hd := w.touches_nextCrossing hc
  have anti : ∀ {j k}, w.Touches j p → w.Touches k p → e j < e k → j < k := fun hj hk h =>
    not_le.1 fun e' => (eq_or_lt_of_le e').elim (fun h' => by subst h'; exact lt_irrefl _ h)
      fun h' => lt_asymm h (hmono p _ _ hk hj h')
  refine nextCrossing_eq ((hT c).2 hc) ((hT _).2 hd) ?_
  rcases nextCrossing_spec hc with ⟨h, hb⟩ | ⟨ha, hb⟩
  · refine .inl ⟨hmono p _ _ hc hd h, fun j h₁ h₂ hj => ?_⟩
    obtain ⟨j, rfl⟩ := e.surjective j
    rw [hT] at hj
    exact hb j (anti hc hj h₁) (anti hj hd h₂) hj
  · refine .inr ⟨fun j h₁ hj => ?_, fun j h₂ hj => ?_⟩ <;> obtain ⟨j, rfl⟩ := e.surjective j <;>
      rw [hT] at hj
    exacts [ha j (anti hc hj h₁) hj, hb j (anti hj hd h₂) hj]

/-- A letter in a position above the highest crossing of the rest is followed by that crossing. -/
theorem nextCrossing_cons_zero {a : Fin (n - 1) × Bool} {w : BraidWord n} {d : Fin w.length}
    {p : Fin n} (h : p = left a.1 ∨ p = right a.1) (hd : IsFirst w d p) :
    nextCrossing (a :: w) p (0 : Fin (w.length + 1)) = d.succ := by
  refine nextCrossing_eq (w := a :: w) h hd.1 (.inl ⟨Fin.succ_pos d, fun j h₁ h₂ => ?_⟩)
  obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 (fun e : j = 0 => Fin.not_lt_zero _ (e ▸ h₁))
  exact hd.2 j (Fin.succ_lt_succ_iff.1 h₂)

/-- A crossing is joined through itself to the other position at its other face. -/
theorem throughSetoid_opposite {w : BraidWord n} {S : Finset (Fin w.length)} {c : Fin w.length}
    (hc : c ∈ S) {p : Fin n} (h : w.Touches c p) (out : Bool) :
    w.closureDiagram.throughSetoid S (slotOf w c out p)
      (slotOf w c (!out) (Equiv.swap (left (w.get c).1) (right (w.get c).1) p)) :=
  .rel _ _ (.inr (by
    rw [← opposite_slotOf h out]
    exact if_pos hc))

/-- A crossing is joined to the next one in each position. -/
theorem throughSetoid_next {w : BraidWord n} {S : Finset (Fin w.length)} {c d : Fin w.length}
    {p : Fin n} (h : w.Touches c p) (hd : w.nextCrossing p c = d) :
    w.closureDiagram.throughSetoid S (slotOf w c true p) (slotOf w d false p) :=
  .rel _ _ (.inl (hd ▸ edge_slotOf_out h))

/-- Cancelling two letters at the top is a second move. -/
theorem isReidemeisterTwo_cancel (i : Fin (n - 1)) (b : Bool) (w : BraidWord n) :
    (closureDiagram ((i, !b) :: (i, b) :: w)).toUnorientedDiagram.IsReidemeisterTwo
      w.closureDiagram.toUnorientedDiagram := by
  classical
  set W : BraidWord n := (i, !b) :: (i, b) :: w
  let z0 : Fin W.length := (0 : Fin (w.length + 2))
  let z1 : Fin W.length := (1 : Fin (w.length + 2))
  have hnext : ∀ q, q = left i ∨ q = right i → W.nextCrossing q z0 = z1 := fun q hq =>
    nextCrossing_cons_zero (a := (i, !b)) hq (isFirst_cons_zero hq)
  have hedge : ∀ q, q = left i ∨ q = right i →
      W.closureDiagram.edge (slotOf W z0 true q) = slotOf W z1 false q := fun q hq => by
    rw [edge_slotOf_out (w := W) (c := z0) hq, hnext q hq]
  have hl := hedge _ (.inl rfl)
  have hr := hedge _ (.inr rfl)
  simp only [slotOf, W, z0, z1, List.get_eq_getElem, Fin.val_zero, Fin.val_one,
    List.getElem_cons_zero, List.getElem_cons_succ, left_ne_right, decide_false, decide_true]
    at hl hr
  refine ⟨z0, z1, if b then 3 else 2, if b then 3 else 0, fun c => c.succ.succ,
    ⟨?_, ?_, ?_, by cases b <;> rfl⟩, ?_⟩
  · exact fun h => Nat.zero_ne_one (congrArg Fin.val h)
  · cases b <;> simp [slotAt] at hl hr ⊢ <;> assumption
  · cases b <;> simp [slotAt] at hl hr ⊢ <;> assumption
  have hrange : ∀ c : Fin (w.length + 2), (∃ d : Fin w.length, d.succ.succ = c) ↔
      ¬(c = 0 ∨ c = 1) := fun c => by
    refine Fin.cases ?_ (fun c => ?_) c
    · simp
    · refine Fin.cases ?_ (fun c => ?_) c <;> simp [Fin.ext_iff]
  refine isErasure_of_out (fun x y h => Fin.succ_injective _ (Fin.succ_injective _ h))
    (fun c => (hrange c).trans
      (not_congr (Finset.mem_insert.trans (or_congr Iff.rfl Finset.mem_singleton)).symm))
    (fun c p hc => ?_) ?_
  · show W.closureDiagram.throughSetoid _ (slotOf W c.succ.succ true p)
      (slotOf W (w.nextCrossing p c).succ.succ false p)
    rcases nextCrossing_spec hc with ⟨hlt, -⟩ | ⟨ha, hb⟩
    · refine throughSetoid_next (w := W) hc ?_
      have h₁ := nextCrossing_cons_of_lt (i, b) hc hlt
      exact (nextCrossing_cons_of_lt (w := (i, b) :: w) (i, !b) (c := c.succ) hc
        (by rw [h₁]; exact Fin.succ_lt_succ_iff.2 hlt)).trans (congrArg Fin.succ h₁)
    have hfirst : IsFirst w (w.nextCrossing p c) p := ⟨w.touches_nextCrossing hc, hb⟩
    have hlast := forall_lt_cons (w := (i, b) :: w) (a := (i, !b))
      (forall_lt_cons (a := (i, b)) ha)
    by_cases hp : p = left i ∨ p = right i
    · set q := Equiv.swap (left i) (right i) p
      have hq : q = left i ∨ q = right i := by
        rcases hp with h | h <;> simp [q, h]
      refine .trans _ _ _ (throughSetoid_next (w := W) (d := z0) hc
        (nextCrossing_of_isFirst (w := W) (c := c.succ.succ) hc hlast (isFirst_cons_zero hp))) ?_
      refine .trans _ _ _
        (throughSetoid_opposite (w := W) (c := z0) (Finset.mem_insert_self _ _) hp false) ?_
      refine .trans _ _ _ (throughSetoid_next (w := W) (c := z0) hq (hnext q hq)) ?_
      refine .trans _ _ _ (throughSetoid_opposite (w := W) (c := z1)
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) hq false) ?_
      rw [show Equiv.swap (left (W.get z1).1) (right (W.get z1).1) q = p from
        Equiv.swap_apply_self _ _ p]
      refine throughSetoid_next (w := W) (c := z1) hp ?_
      refine nextCrossing_eq (w := W) hp hfirst.1 (.inl ⟨?_, fun j h₁ h₂ => ?_⟩)
      · simp [z1, Fin.lt_def]
      · obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2
          (fun e : (show Fin (w.length + 2) from j) = 0 => Fin.not_lt_zero _ (e ▸ h₁))
        obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 (fun e : j = 0 => lt_irrefl _ (e ▸ h₁))
        exact hfirst.2 j (Fin.succ_lt_succ_iff.1 (Fin.succ_lt_succ_iff.1 h₂))
    · obtain ⟨hl', hr'⟩ := not_or.1 hp
      exact throughSetoid_next (w := W) hc (nextCrossing_of_isFirst (w := W) hc hlast
        (isFirst_cons_succ (w := (i, b) :: w) hl' hr' (isFirst_cons_succ hl' hr' hfirst)))
  · rw [numComponents_closureDiagram, numComponents_closureDiagram]
    cases b <;> simp [W]

theorem isIso_closureDiagram_comm {i j : Fin (n - 1)} (hij : (i : ℕ) + 2 ≤ j) (b b' : Bool)
    (w : BraidWord n) :
    (closureDiagram ((i, b) :: (j, b') :: w)).toUnorientedDiagram.IsIso
      (closureDiagram ((j, b') :: (i, b) :: w)).toUnorientedDiagram := by
  let e : Fin ((i, b) :: (j, b') :: w).length ≃ Fin ((j, b') :: (i, b) :: w).length :=
    Equiv.swap (0 : Fin (w.length + 2)) 1
  have hget : ∀ c, List.get ((j, b') :: (i, b) :: w) (e c) =
      List.get ((i, b) :: (j, b') :: w) c := by
    intro c
    refine Fin.cases ?_ (fun c => ?_) (show Fin (w.length + 2) from c)
    · simp [e]
    · refine Fin.cases ?_ (fun c => ?_) c
      · simp [e]
      · simp [e, Equiv.swap_apply_def, Fin.ext_iff]
  refine isIso_of_next e hget (fun c p hc => nextCrossing_map_of_lt e hget ?_ c p hc)
  intro q c d h₁ h₂ hlt
  by_contra hn
  have : (c : ℕ) = 0 ∧ (d : ℕ) = 1 := by
    have hv : ∀ x, (e x : ℕ) = if (x : ℕ) = 0 then 1 else if (x : ℕ) = 1 then 0 else (x : ℕ) :=
      fun x => by
        simp only [e, Equiv.swap_apply_def, Fin.ext_iff, Fin.val_zero, Fin.val_one]
        split_ifs <;> rfl
    have hcd : (c : ℕ) < d := hlt
    have hle : (e d : ℕ) ≤ e c := not_lt.1 hn
    rw [hv, hv] at hle
    split_ifs at hle <;> omega
  obtain rfl : c = (0 : Fin (w.length + 2)) := Fin.ext this.1
  obtain rfl : d = (1 : Fin (w.length + 2)) := Fin.ext this.2
  simp [Touches, left, right, Fin.ext_iff] at h₁ h₂
  omega

theorem isIso_closureDiagram_rotate (x : Fin (n - 1) × Bool) (w : BraidWord n) :
    (closureDiagram (w ++ [x])).toUnorientedDiagram.IsIso
      (closureDiagram (x :: w)).toUnorientedDiagram :=
  have ⟨e, hget, hnext⟩ := exists_equiv_rotate x w
  isIso_of_next (w' := x :: w) e hget fun c p hc => hnext p c hc

end BraidWord

end Canon
