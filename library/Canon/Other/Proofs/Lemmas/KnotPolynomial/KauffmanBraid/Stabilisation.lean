import Canon.Other.Proofs.Braid.Markov
import Canon.Other.Proofs.Lemmas.Braid.Markov.Invariant
import Canon.Other.Proofs.Lemmas.Knot.DiagramCode.AddCircle
import Canon.Other.Proofs.Lemmas.KnotPolynomial.KauffmanBraid.Moves
import Canon.Other.Proofs.Lemmas.KnotPolynomial.Skein.ClosedBraid.Stabilisation

/-!
# Stabilisation of closed braid diagrams

A strand added on the right is a circle beside the closed-up diagram. A letter that joins it to
the others is a curl, of the sign of the letter, whose erasure leaves the diagram before.
-/

namespace Canon

namespace BraidWord

open BraidGroup UnorientedDiagram

variable {n : ℕ} (w : BraidWord (n + 1))

/-- The place of a letter in the word read on one more strand. -/
def addStrandEquiv : Fin w.length ≃ Fin (addStrand w).length :=
  finCongr (List.length_map ..).symm

theorem get_addStrandEquiv (c : Fin w.length) :
    (addStrand w).get (addStrandEquiv w c) = ((w.get c).1.castSucc, (w.get c).2) := by
  simp [addStrand, addStrandEquiv]
  rfl

theorem touches_addStrand (c : Fin w.length) (p : Fin (n + 1)) :
    (addStrand w).Touches (addStrandEquiv w c) p.castSucc ↔ w.Touches c p := by
  unfold Touches
  rw [get_addStrandEquiv]
  simp [left, right, Fin.ext_iff]

theorem not_touches_addStrand_last (c : Fin (addStrand w).length) :
    ¬ (addStrand w).Touches c (Fin.last (n + 1)) := by
  obtain ⟨c, rfl⟩ := (addStrandEquiv w).surjective c
  unfold Touches
  rw [get_addStrandEquiv]
  simp [left, right, Fin.ext_iff]
  omega

theorem nextCrossing_addStrand (c : Fin w.length) (p : Fin (n + 1)) (hc : w.Touches c p) :
    (addStrand w).nextCrossing p.castSucc (addStrandEquiv w c) =
      addStrandEquiv w (w.nextCrossing p c) := by
  refine nextCrossing_eq ((touches_addStrand w c p).2 hc)
    ((touches_addStrand w _ p).2 (w.touches_nextCrossing hc)) ?_
  rcases nextCrossing_spec hc with ⟨h, hb⟩ | ⟨ha, hb⟩
  · refine .inl ⟨h, fun j h₁ h₂ hj => ?_⟩
    obtain ⟨j, rfl⟩ := (addStrandEquiv w).surjective j
    exact hb j h₁ h₂ ((touches_addStrand w j p).1 hj)
  · refine .inr ⟨fun j h₁ hj => ?_, fun j h₂ hj => ?_⟩ <;>
      obtain ⟨j, rfl⟩ := (addStrandEquiv w).surjective j
    exacts [ha j h₁ ((touches_addStrand w j p).1 hj), hb j h₂ ((touches_addStrand w j p).1 hj)]

/-- A further strand is a circle beside the diagram. -/
theorem isIso_closureDiagram_addStrand :
    w.closureDiagram.toUnorientedDiagram.addCircle.IsIso
      (addStrand w).closureDiagram.toUnorientedDiagram := by
  refine ⟨?_, addStrandEquiv w, fun _ => false, fun x => ?_⟩
  · show (Finset.univ.filter fun p => ∀ c, ¬ w.Touches c p).card + 1 =
      (Finset.univ.filter fun p => ∀ c, ¬ (addStrand w).Touches c p).card
    have : (Finset.univ.filter fun p => ∀ c, ¬ (addStrand w).Touches c p) =
        insert (Fin.last (n + 1))
          ((Finset.univ.filter fun p => ∀ c, ¬ w.Touches c p).map Fin.castSuccEmb) := by
      ext p
      refine Fin.lastCases ?_ (fun p => ?_) p
      · simp [not_touches_addStrand_last]
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_map, Fin.coe_castSuccEmb, Fin.castSucc_inj, exists_eq_right,
          (Fin.castSucc_lt_last p).ne, false_or]
        exact ⟨fun h c hc => h _ ((touches_addStrand w c p).2 hc), fun h c hc => by
          obtain ⟨c, rfl⟩ := (addStrandEquiv w).surjective c
          exact h c ((touches_addStrand w c p).1 hc)⟩
    rw [this, Finset.card_insert_of_notMem (by simp [Fin.castSucc_ne_last]), Finset.card_map]
  · simp only [Bool.false_eq_true, if_false, add_zero]
    refine edge_map_of_next (P := Fin.castSucc) (Fin.castSucc_injective _) (fun c => ?_)
      (fun c => ?_) (fun c => ?_) (fun c p hc => nextCrossing_addStrand w c p hc) x <;>
      rw [get_addStrandEquiv] <;> rfl

theorem ofWord_addStrand :
    ofWord (addStrand w) = inclusion (n + 1).le_succ (ofWord w) := by
  induction w with
  | nil => exact (map_one _).symm
  | cons a w ih =>
    rw [show addStrand (a :: w) = (a.1.castSucc, a.2) :: addStrand w from rfl, ofWord_cons,
      ofWord_cons, ih]
    rcases a with ⟨i, b⟩
    cases b <;> simp [inclusion_σ] <;> rfl

variable (b : Bool)

theorem isKink_stabilisation :
    (closureDiagram ((Fin.last n, b) :: addStrand w)).toUnorientedDiagram.IsKink
      (0 : Fin ((addStrand w).length + 1)) (if b then 2 else 3) := by
  set W : BraidWord (n + 1 + 1) := (Fin.last n, b) :: addStrand w
  let z : Fin W.length := (0 : Fin ((addStrand w).length + 1))
  have hr : right (n := n + 1 + 1) (Fin.last n) = Fin.last (n + 1) := rfl
  have ht : W.Touches z (Fin.last (n + 1)) := .inr hr.symm
  have hn : W.nextCrossing (Fin.last (n + 1)) z = z := by
    refine nextCrossing_of_isFirst ht (fun j hj => ?_)
      (isFirst_cons_zero (a := (Fin.last n, b)) (w := addStrand w) (.inr hr.symm))
    obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2
      (show (show Fin ((addStrand w).length + 1) from j) ≠ 0 from
        fun e => Fin.not_lt_zero _ (e ▸ hj))
    exact not_touches_addStrand_last w j
  have h := edge_slotOf_out (w := W) ht
  rw [hn] at h
  unfold UnorientedDiagram.IsKink
  have h' := ((congrArg W.closureDiagram.edge (slotOf_right (w := W) z true)).symm.trans h).trans
    (slotOf_right (w := W) z false)
  cases b <;> exact h'

/-- The place of a letter below the new one. -/
def belowEquiv (c : Fin w.length) : Fin ((Fin.last n, b) :: addStrand w).length :=
  (addStrandEquiv w c).succ

theorem isErasure_stabilisation :
    (closureDiagram ((Fin.last n, b) :: addStrand w)).toUnorientedDiagram.IsErasure
      {(0 : Fin ((addStrand w).length + 1))} w.closureDiagram.toUnorientedDiagram
      (belowEquiv w b) := by
  classical
  set W : BraidWord (n + 1 + 1) := (Fin.last n, b) :: addStrand w
  let z : Fin W.length := (0 : Fin ((addStrand w).length + 1))
  have hl : left (n := n + 1 + 1) (Fin.last n) = (Fin.last n).castSucc := rfl
  have hr : right (n := n + 1 + 1) (Fin.last n) = Fin.last (n + 1) := rfl
  refine isErasure_of_out (fun x y h => (addStrandEquiv w).injective (Fin.succ_injective _ h))
    (fun c => ?_) (fun c p hc => ?_) ?_
  · have hrange : ∀ x : Fin ((addStrand w).length + 1),
        (∃ d, (addStrandEquiv w d).succ = x) ↔ ¬ x = 0 := fun x => by
      refine Fin.cases ?_ (fun x => ?_) x
      · simp
      · simp [(addStrandEquiv w).surjective x]
    exact (hrange c).trans (not_congr Finset.mem_singleton).symm
  · have key : ∀ d (out : Bool) q, Prod.map (belowEquiv w b) id (slotOf w d out q) =
        slotOf W (belowEquiv w b d) out q.castSucc := fun d out q => by
      refine (slotOf_map (w' := W) (e := belowEquiv w b) ?_ ?_).symm
      · show ((addStrand w).get (addStrandEquiv w d)).2 = _
        rw [get_addStrandEquiv]
      · show q.castSucc = right ((addStrand w).get (addStrandEquiv w d)).1 ↔ _
        rw [get_addStrandEquiv]
        exact Fin.castSucc_inj (b := right (w.get d).1)
    refine Eq.mpr (congrArg₂ (fun x y => W.closureDiagram.throughSetoid _ x y)
      (key c true p) (key (w.nextCrossing p c) false p)) ?_
    have hc' : W.Touches (belowEquiv w b c) p.castSucc := (touches_addStrand w c p).2 hc
    have hn := nextCrossing_addStrand w c p hc
    rcases nextCrossing_spec hc with ⟨hlt, -⟩ | ⟨ha, hb⟩
    · refine throughSetoid_next (w := W) hc' ?_
      exact (nextCrossing_cons_of_lt (w := addStrand w) (Fin.last n, b)
        (c := addStrandEquiv w c) ((touches_addStrand w c p).2 hc)
        (by rw [hn]; exact hlt)).trans (congrArg Fin.succ hn)
    have hfirst : IsFirst (addStrand w) (addStrandEquiv w (w.nextCrossing p c)) p.castSucc := by
      refine ⟨(touches_addStrand w _ p).2 (w.touches_nextCrossing hc), fun j hj ht => ?_⟩
      obtain ⟨j, rfl⟩ := (addStrandEquiv w).surjective j
      exact hb j hj ((touches_addStrand w j p).1 ht)
    have hlast : ∀ j, belowEquiv w b c < j → ¬ W.Touches j p.castSucc :=
      forall_lt_cons (w := addStrand w) (c := addStrandEquiv w c) fun j hj ht => by
        obtain ⟨j, rfl⟩ := (addStrandEquiv w).surjective j
        exact ha j hj ((touches_addStrand w j p).1 ht)
    rcases eq_or_ne p (Fin.last n) with rfl | hp
    · have hz : W.Touches z (Fin.last n).castSucc := .inl hl.symm
      have hz' : W.Touches z (Fin.last (n + 1)) := .inr hr.symm
      have hzS : z ∈ ({(0 : Fin ((addStrand w).length + 1))} : Finset _) :=
        Finset.mem_singleton_self _
      have sl : Equiv.swap (left (W.get z).1) (right (W.get z).1) (Fin.last n).castSucc =
          Fin.last (n + 1) := Equiv.swap_apply_left _ _
      have sr : Equiv.swap (left (W.get z).1) (right (W.get z).1) (Fin.last (n + 1)) =
          (Fin.last n).castSucc := Equiv.swap_apply_right _ _
      refine .trans _ _ _ (throughSetoid_next (w := W) (d := z) hc'
        (nextCrossing_of_isFirst hc' hlast
          (isFirst_cons_zero (a := (Fin.last n, b)) (w := addStrand w) (.inl hl.symm)))) ?_
      refine .trans _ _ _ (throughSetoid_opposite (w := W) hzS hz false) ?_
      rw [sl]
      refine .trans _ _ _ (throughSetoid_next (w := W) (d := z) hz'
        (nextCrossing_of_isFirst hz' (fun j hj => ?_)
          (isFirst_cons_zero (a := (Fin.last n, b)) (w := addStrand w) (.inr hr.symm)))) ?_
      · obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2
          (show (show Fin ((addStrand w).length + 1) from j) ≠ 0 from
            fun e => Fin.not_lt_zero _ (e ▸ hj))
        exact not_touches_addStrand_last w j
      refine .trans _ _ _ (throughSetoid_opposite (w := W) hzS hz' false) ?_
      rw [sr]
      exact throughSetoid_next (w := W) hz
        (nextCrossing_cons_zero (a := (Fin.last n, b)) (.inl hl.symm) hfirst)
    · exact throughSetoid_next (w := W) hc' (nextCrossing_of_isFirst hc' hlast
        (isFirst_cons_succ (a := (Fin.last n, b))
          (by rw [hl]; simpa using hp) (by rw [hr]; exact Fin.castSucc_ne_last p) hfirst))
  · rw [numComponents_closureDiagram, numComponents_closureDiagram]
    set β := ofWord w
    set s : BraidGroup (n + 1 + 1) := cond b (σ (Fin.last n)) (σ (Fin.last n))⁻¹
    have hW : ofWord W = s * inclusion (n + 1).le_succ β :=
      (ofWord_cons _ _).trans (congrArg (s * ·) (ofWord_addStrand w))
    have hstab : BraidGroup.stabilization n.succ_pos β b = inclusion (n + 1).le_succ β * s := rfl
    refine MarkovEquivalent.card_cycles_eq ?_
    rw [hW]
    refine .trans _ ⟨_, inclusion (n + 1).le_succ β * s⟩ _
      (hstab ▸ .rel _ _ (MarkovMove.stabilization n.succ_pos β b)) ?_
    have := MarkovMove.conjugation s⁻¹ (inclusion (n + 1).le_succ β * s)
    rw [inv_inv, mul_assoc, mul_assoc, mul_inv_cancel, mul_one] at this
    exact .rel _ _ this

end BraidWord

end Canon
