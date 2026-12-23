import Canon.Other.Proofs.Lemmas.KnotPolynomial.Skein.ClosedBraid.Diagram
import Canon.Other.Proofs.Lemmas.KnotPolynomial.Skein.FlatPlanar
import Canon.Other.Proofs.Lemmas.Knot.Erasure

/-!
# Edges of closed braid diagrams

The diagram of a closed-up word is planar. Its edges are fixed by saying which crossing follows
which in every position, and this gives criteria for two closed-up words to have the same
diagram, or for one diagram to be the erasure of some crossings of the other.
-/

namespace Canon

namespace BraidWord

open BraidGroup

variable {n : ℕ} {w : BraidWord n}

/-- The diagram of a closed-up word is planar. -/
theorem isPlanar_closureDiagram (w : BraidWord n) : w.closureDiagram.IsPlanar :=
  LinkDiagram.isPlanar_of_isFlat w.isFlat_visitPerm_closureDiagram

/-- The crossing that follows `c` in the position `p` is the one with nothing in between. -/
theorem nextCrossing_eq {c d : Fin w.length} {p : Fin n} (hc : w.Touches c p)
    (hd : w.Touches d p)
    (h : (c < d ∧ ∀ j, c < j → j < d → ¬ w.Touches j p) ∨
      ((∀ j, c < j → ¬ w.Touches j p) ∧ ∀ j, j < d → ¬ w.Touches j p)) :
    w.nextCrossing p c = d := by
  have ht := w.touches_nextCrossing hc
  rcases nextCrossing_spec hc, h with
    ⟨⟨h₁, h₂⟩ | ⟨h₁, h₂⟩, ⟨g₁, g₂⟩ | ⟨g₁, g₂⟩⟩
  · exact le_antisymm (not_lt.1 fun e => h₂ d g₁ e hd) (not_lt.1 fun e => g₂ _ h₁ e ht)
  · exact absurd ht (g₁ _ h₁)
  · exact absurd hd (h₁ _ g₁)
  · exact le_antisymm (not_lt.1 fun e => h₂ d e hd) (not_lt.1 fun e => g₂ _ e ht)

/-- The highest crossing in a position follows the lowest one. -/
theorem nextCrossing_of_isFirst {c d : Fin w.length} {p : Fin n} (hc : w.Touches c p)
    (hlast : ∀ j, c < j → ¬ w.Touches j p) (hd : IsFirst w d p) : w.nextCrossing p c = d :=
  nextCrossing_eq hc hd.1 (.inr ⟨hlast, hd.2⟩)

/-- A letter on top does not change which crossing follows one that is not the lowest. -/
theorem nextCrossing_cons_of_lt (a : Fin (n - 1) × Bool) {c : Fin w.length} {p : Fin n}
    (hc : w.Touches c p) (h : c < w.nextCrossing p c) :
    nextCrossing (a :: w) p c.succ = (w.nextCrossing p c).succ := by
  rcases nextCrossing_spec hc with ⟨-, hb⟩ | ⟨ha, -⟩
  · refine nextCrossing_eq (w := a :: w) hc (w.touches_nextCrossing hc)
      (.inl ⟨Fin.succ_lt_succ_iff.2 h, fun j h₁ h₂ => ?_⟩)
    obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2
      (show j ≠ (0 : Fin (w.length + 1)) from fun e => Fin.not_lt_zero _ (e ▸ h₁))
    exact hb j (Fin.succ_lt_succ_iff.1 h₁) (Fin.succ_lt_succ_iff.1 h₂)
  · exact absurd (w.touches_nextCrossing hc) (ha _ h)

theorem isFirst_cons_zero {a : Fin (n - 1) × Bool} {p : Fin n}
    (h : p = left a.1 ∨ p = right a.1) : IsFirst (a :: w) (0 : Fin (w.length + 1)) p :=
  ⟨h, fun j hj => absurd hj (Fin.not_lt_zero j)⟩

theorem isFirst_cons_succ {a : Fin (n - 1) × Bool} {d : Fin w.length} {p : Fin n}
    (hl : p ≠ left a.1) (hr : p ≠ right a.1) (hd : IsFirst w d p) :
    IsFirst (a :: w) d.succ p := by
  refine ⟨hd.1, fun j hj ht => ?_⟩
  rcases Fin.eq_zero_or_eq_succ (show Fin (w.length + 1) from j) with e | ⟨j, e⟩ <;> subst e
  · rcases ht with h | h
    exacts [hl h, hr h]
  · exact hd.2 j (Fin.succ_lt_succ_iff.1 hj) ht

theorem forall_lt_cons {a : Fin (n - 1) × Bool} {c : Fin w.length} {p : Fin n}
    (h : ∀ j, c < j → ¬ w.Touches j p) (j : Fin (w.length + 1)) (hj : c.succ < j) :
    ¬ Touches (a :: w) j p := by
  obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 (fun e : j = 0 => Fin.not_lt_zero _ (e ▸ hj))
  exact h j (Fin.succ_lt_succ_iff.1 hj)

/-- The edge at a slot at the bottom of a crossing, in both directions. -/
theorem edge_slotOf_next {c : Fin w.length} {p : Fin n} (h : w.Touches c p) :
    w.closureDiagram.edge (slotOf w (w.nextCrossing p c) false p) = slotOf w c true p := by
  rw [← edge_slotOf_out h]
  exact w.closureEdge_closureEdge _

/-- What holds of the slots at the bottom, and passes across edges, holds of all slots. -/
theorem forall_of_out {P : Fin w.length × Fin 4 → Prop}
    (h : ∀ c p, w.Touches c p → P (slotOf w c true p))
    (hedge : ∀ x, P x → P (w.closureDiagram.edge x)) (x : Fin w.length × Fin 4) : P x := by
  have key : ∀ y, w.slotIsOut y = true → P y := fun y hy => by
    have := h y.1 _ (w.touches_slotPos y)
    rwa [← hy, slotOf_slotPos] at this
  cases hx : w.slotIsOut x
  · have := hedge _ (key (w.closureDiagram.edge x)
      (show w.slotIsOut (w.closureEdge x) = true by rw [slotIsOut_closureEdge, hx]; rfl))
    exact (w.closureEdge_closureEdge x) ▸ this
  · exact key x hx

theorem slotOf_left (c : Fin w.length) (out : Bool) :
    slotOf w c out (left (w.get c).1) = (c, slotAt (w.get c).2 out false) := by
  simp [slotOf, left_ne_right]

theorem slotOf_right (c : Fin w.length) (out : Bool) :
    slotOf w c out (right (w.get c).1) = (c, slotAt (w.get c).2 out true) := by
  simp [slotOf]

theorem slotOf_map {n' : ℕ} {w' : BraidWord n'} {e : Fin w.length → Fin w'.length}
    {c : Fin w.length} {p : Fin n} {p' : Fin n'} {out : Bool}
    (hb : (w'.get (e c)).2 = (w.get c).2)
    (hr : p' = right (w'.get (e c)).1 ↔ p = right (w.get c).1) :
    slotOf w' (e c) out p' = Prod.map e id (slotOf w c out p) := by
  refine Prod.ext rfl ?_
  show slotAt _ _ _ = slotAt _ _ _
  rw [hb, decide_eq_decide.2 hr]

/-- A renumbering of the letters that keeps, in renamed positions, which crossing follows which,
gives the same diagram, up to free circles. -/
theorem edge_map_of_next {n' : ℕ} {w' : BraidWord n'} {e : Fin w.length → Fin w'.length}
    {P : Fin n → Fin n'} (hP : Function.Injective P)
    (hright : ∀ c, right (w'.get (e c)).1 = P (right (w.get c).1))
    (hleft : ∀ c, left (w'.get (e c)).1 = P (left (w.get c).1))
    (hsign : ∀ c, (w'.get (e c)).2 = (w.get c).2)
    (hnext : ∀ c p, w.Touches c p → w'.nextCrossing (P p) (e c) = e (w.nextCrossing p c))
    (x : Fin w.length × Fin 4) :
    Prod.map e id (w.closureDiagram.edge x) = w'.closureDiagram.edge (Prod.map e id x) := by
  refine forall_of_out (P := fun x => Prod.map e id (w.closureDiagram.edge x) =
    w'.closureDiagram.edge (Prod.map e id x)) (fun c p h => ?_) (fun x hx => ?_) x
  · have hr : ∀ d, P p = right (w'.get (e d)).1 ↔ p = right (w.get d).1 := fun d => by
      rw [hright]; exact hP.eq_iff
    have ht : w'.Touches (e c) (P p) := h.imp (fun e' => by rw [hleft, e']) fun e' => by
      rw [hright, e']
    erw [edge_slotOf_out h, ← slotOf_map (hsign c) (hr c), edge_slotOf_out ht, hnext c p h]
    exact (slotOf_map (hsign _) (hr _)).symm
  · refine (congrArg (Prod.map e id) (w.closureEdge_closureEdge x)).trans ?_
    exact ((congrArg w'.closureDiagram.edge hx).trans (w'.closureDiagram.edge_edge _)).symm

/-- A renumbering of the letters that keeps which crossing follows which gives an isomorphic
diagram. -/
theorem isIso_of_next {w' : BraidWord n} (e : Fin w.length ≃ Fin w'.length)
    (hget : ∀ c, w'.get (e c) = w.get c)
    (hnext : ∀ c p, w.Touches c p → w'.nextCrossing p (e c) = e (w.nextCrossing p c)) :
    w.closureDiagram.toUnorientedDiagram.IsIso w'.closureDiagram.toUnorientedDiagram := by
  refine ⟨?_, e, fun _ => false, fun x => ?_⟩
  · show (Finset.univ.filter fun p => ∀ c, ¬ w.Touches c p).card =
      (Finset.univ.filter fun p => ∀ c, ¬ w'.Touches c p).card
    congr 1
    refine Finset.filter_congr fun p _ => ?_
    have hT : ∀ c, w'.Touches (e c) p ↔ w.Touches c p := fun c => by
      unfold Touches
      rw [hget]
    exact ⟨fun h c => e.apply_symm_apply c ▸ (hT _).not.2 (h _),
      fun h c => (hT c).not.1 (h _)⟩
  · simp only [Bool.false_eq_true, if_false, add_zero]
    exact edge_map_of_next (P := id) Function.injective_id (fun c => by rw [hget]; rfl)
      (fun c => by rw [hget]; rfl) (fun c => by rw [hget]) hnext x

/-- The erasure of crossings of a closed-up word: it is enough to follow the edges that leave
crossings at the bottom, and to count the components. -/
theorem isErasure_of_out {D : UnorientedDiagram} {S : Finset (Fin D.numCrossings)}
    {e : Fin w.length → Fin D.numCrossings} (he : Function.Injective e)
    (hrange : ∀ c, c ∈ Set.range e ↔ c ∉ S)
    (hout : ∀ c p, w.Touches c p → D.throughSetoid S (Prod.map e id (slotOf w c true p))
      (Prod.map e id (slotOf w (w.nextCrossing p c) false p)))
    (hcomp : w.closureDiagram.numComponents = D.numComponents) :
    D.IsErasure S w.closureDiagram.toUnorientedDiagram e := by
  refine ⟨he, hrange, fun x => ?_, hcomp⟩
  rw [D.mem_closureUnder_passThrough_iff]
  exact forall_of_out (P := fun x => D.throughSetoid S (Prod.map e id x)
    (Prod.map e id (w.closureDiagram.edge x)))
    (fun c p h => by rw [edge_slotOf_out h]; exact hout c p h)
    (fun x hx => by
      show D.throughSetoid S _ (Prod.map e id (w.closureEdge (w.closureEdge x)))
      rw [w.closureEdge_closureEdge x]
      exact .symm _ _ hx) x

end BraidWord

end Canon
