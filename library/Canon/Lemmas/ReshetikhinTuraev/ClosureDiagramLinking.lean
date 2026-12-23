import Canon.Diagram.Linking
import Canon.Lemmas.Braid.ClosureDiagram.Components
import Canon.Lemmas.Diagram.Component
import Canon.Lemmas.Diagram.PlanarCrossings
import Canon.Lemmas.ReshetikhinTuraev.LinkingMatrix

/-!
# The linking matrix of a braid word and the linking matrix of its closure diagram

The linking matrix `ReshetikhinTuraev.linkingMatrix w` is read off a braid word by following
its strands.  The closure of the word also has a diagram, `Braid.closureDiagram w`, directed
down the braid by `Braid.closureOrientation w`, and a diagram has a linking matrix of its own,
`Diagram.PD.linkingMatrix`, read off its crossings.  This file shows that the two agree.

## Main results

* `ReshetikhinTuraev.componentOf_closureDiagram_eq_iff`: two darts of the closure diagram lie
  on one component of the diagram exactly when the strands through them start in positions on
  one component of the closure.
* `ReshetikhinTuraev.linkingMatrix_closureDiagram`: the entry of the linking matrix of the
  diagram at the components through two darts is the entry of the linking matrix of the word at
  the components of the strands through them.
* `ReshetikhinTuraev.linkingMatrix_closureDiagram_above`: the same for the darts above the
  crossings of two letters, with the strands named through the permutations of the initial
  segments of the word.
* `ReshetikhinTuraev.exists_componentOf_eq_above`: every dart lies on the component of a dart
  above a crossing.
-/

namespace ReshetikhinTuraev

open Equiv Braid

variable {n : ℕ}

/-- The position to the left of the crossing of the `j`-th letter of a braid word. -/
def leftPos (w : List (Fin (n - 1) × Bool)) (j : Fin w.length) : Fin n :=
  ⟨(w.get j).1.val, by have := (w.get j).1.isLt; omega⟩

/-- The position to the right of the crossing of the `j`-th letter of a braid word. -/
def rightPos (w : List (Fin (n - 1) × Bool)) (j : Fin w.length) : Fin n :=
  ⟨(w.get j).1.val + 1, by have := (w.get j).1.isLt; omega⟩

/-- The position in which the strand starts that is in the position `q` after the first `j`
letters of a braid word. -/
def startOf (w : List (Fin (n - 1) × Bool)) (j : ℕ) (q : Fin n) : Fin n :=
  (strandPerm (w.take j)).symm q

/-- The signed number of crossings of two strands as a sum over the letters of the word: a
letter counts when the two strands are those at its two positions. -/
theorem crossingAux_eq_sum (w : List (Fin (n - 1) × Bool)) (p : Perm (Fin n)) (a b : Fin n) :
    crossingAux w p a b = ∑ j : Fin w.length,
      if (a = p (startOf w j.val (leftPos w j)) ∧ b = p (startOf w j.val (rightPos w j))) ∨
          (a = p (startOf w j.val (rightPos w j)) ∧ b = p (startOf w j.val (leftPos w j))) then
        (if (w.get j).2 then (1 : ℤ) else -1) else 0 := by
  induction w generalizing p with
  | nil => rfl
  | cons l w ih =>
    rw [crossingAux, ih]
    refine Eq.trans ?_ (Fin.sum_univ_succ (n := w.length) _).symm
    rfl

/-- The two strands at the crossing of a letter start in different positions. -/
theorem startOf_leftPos_ne_rightPos (w : List (Fin (n - 1) × Bool)) (j : Fin w.length) :
    startOf w j.val (leftPos w j) ≠ startOf w j.val (rightPos w j) := by
  intro h
  have h' := congrArg Fin.val ((strandPerm (w.take j.val)).symm.injective h)
  simp [leftPos, rightPos] at h'

/-- A sum over the ordered pairs that are one of two different pairs, one the other in the
reverse order. -/
theorem sum_sum_ite_eq_add {α : Type*} [Fintype α] [DecidableEq α] {x y : α} (h : x ≠ y)
    (f : α → α → ℤ) :
    ∑ a, ∑ b, (if (a = x ∧ b = y) ∨ (a = y ∧ b = x) then f a b else 0) = f x y + f y x := by
  have key : ∀ a b, (if (a = x ∧ b = y) ∨ (a = y ∧ b = x) then f a b else 0) =
      (if a = x then (if b = y then f a b else 0) else 0) +
        (if a = y then (if b = x then f a b else 0) else 0) := by
    intro a b
    by_cases hax : a = x
    · subst hax
      by_cases hby : b = y
      · subst hby
        simp [h]
      · simp [hby, h]
    · by_cases hay : a = y
      · subst hay
        by_cases hbx : b = x <;> simp [hbx, hax]
      · simp [hax, hay]
  simp only [key, Finset.sum_add_distrib]
  simp

/-- The signed numbers of crossings of the ordered pairs of strands that satisfy a condition
add up to a sum over the letters of the word: a letter counts once for each order in which the
two strands at its crossing satisfy the condition. -/
theorem sum_sum_ite_crossing (w : List (Fin (n - 1) × Bool)) (P : Fin n → Fin n → Prop)
    [∀ a b, Decidable (P a b)] :
    ∑ a, ∑ b, (if P a b then crossing w a b else 0) =
      ∑ j : Fin w.length,
        ((if P (startOf w j.val (leftPos w j)) (startOf w j.val (rightPos w j)) then
            (if (w.get j).2 then (1 : ℤ) else -1) else 0) +
          (if P (startOf w j.val (rightPos w j)) (startOf w j.val (leftPos w j)) then
            (if (w.get j).2 then (1 : ℤ) else -1) else 0)) := by
  have h1 : ∀ a b, (if P a b then crossing w a b else 0) =
      ∑ j : Fin w.length,
        if (a = startOf w j.val (leftPos w j) ∧ b = startOf w j.val (rightPos w j)) ∨
            (a = startOf w j.val (rightPos w j) ∧ b = startOf w j.val (leftPos w j)) then
          (if P a b then (if (w.get j).2 then (1 : ℤ) else -1) else 0) else 0 := by
    intro a b
    rw [crossing, crossingAux_eq_sum]
    by_cases hP : P a b
    · simp only [if_pos hP, Perm.one_apply]
      rfl
    · simp only [if_neg hP, ite_self, Finset.sum_const_zero]
  simp only [h1]
  rw [Finset.sum_congr rfl fun a _ => Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact sum_sum_ite_eq_add (startOf_leftPos_ne_rightPos w j)
    (fun a b => if P a b then (if (w.get j).2 then (1 : ℤ) else -1) else 0)

/-- The position in which a strand starts, through the permutation of the braid of the first
letters of the word. -/
theorem startOf_eq_toPerm (w : List (Fin (n - 1) × Bool)) (j : ℕ) (q : Fin n) :
    startOf w j q = BraidGroup.toPerm n (BraidGroup.mk n (FreeGroup.mk (w.take j))) q := by
  rw [startOf, strandPerm_eq_toPerm_inv]
  rfl

/-- Two points of the flow through the closed braid of a word lie on one orbit exactly when
the strands through them start in positions on one cycle of the permutation of the word. -/
theorem sameCycle_closureFlow_iff (w : List (Fin (n - 1) × Bool)) (x x' : Fin w.length × Fin n) :
    (closureFlow w).SameCycle x x' ↔
      (strandPerm w).SameCycle (startOf w x.1.val x.2) (startOf w x'.1.val x'.2) := by
  have hw : 0 < w.length := x.1.pos
  rw [startOf_eq_toPerm, startOf_eq_toPerm, strandPerm_eq_toPerm_inv, Perm.sameCycle_inv]
  refine Perm.sameCycle_iff_of_semiconj (closureFlow w)
    (BraidGroup.toPerm n (BraidGroup.mk n (FreeGroup.mk w)))
    (fun x => BraidGroup.toPerm n (BraidGroup.mk n (FreeGroup.mk (w.take x.1.val))) x.2)
    (fun p => (⟨0, hw⟩, p)) ?_ ?_ ?_ x x'
  · rintro ⟨t, p⟩
    have ht := t.isLt
    by_cases hlast : t.val + 1 < w.length
    · have hrot : finRotate w.length t = ⟨t.val + 1, hlast⟩ := by
        apply Fin.ext
        rw [val_finRotate, Nat.mod_eq_of_lt hlast]
      have : BraidGroup.toPerm n (BraidGroup.mk n (FreeGroup.mk (w.take (t.val + 1))))
          (BraidGroup.adjSwap n (w.get t).1 p) =
          BraidGroup.toPerm n (BraidGroup.mk n (FreeGroup.mk (w.take t.val))) p := by
        rw [toPerm_mk_take_succ w t.val ht, Perm.mul_apply]
        exact congrArg _ (Equiv.swap_apply_self _ _ p)
      rw [closureFlow_apply, hrot]
      change Perm.SameCycle _ _ (BraidGroup.toPerm n (BraidGroup.mk n
        (FreeGroup.mk (w.take (t.val + 1)))) (BraidGroup.adjSwap n (w.get t).1 p))
      rw [this]
    · have hrot : finRotate w.length t = ⟨0, hw⟩ := by
        apply Fin.ext
        have : t.val + 1 = w.length := by omega
        rw [val_finRotate, this, Nat.mod_self]
      have hfull : BraidGroup.toPerm n (BraidGroup.mk n (FreeGroup.mk w))
          (BraidGroup.adjSwap n (w.get t).1 p) =
          BraidGroup.toPerm n (BraidGroup.mk n (FreeGroup.mk (w.take t.val))) p := by
        have h1 : w.take (t.val + 1) = w := List.take_of_length_le (by omega)
        have h2 := toPerm_mk_take_succ w t.val ht
        rw [h1] at h2
        rw [h2, Perm.mul_apply]
        exact congrArg _ (Equiv.swap_apply_self _ _ p)
      rw [closureFlow_apply, hrot]
      change Perm.SameCycle _ _ (BraidGroup.toPerm n (BraidGroup.mk n
        (FreeGroup.mk (w.take 0))) (BraidGroup.adjSwap n (w.get t).1 p))
      have h0 : (FreeGroup.mk (w.take 0) : FreeGroup (Fin (n - 1))) = 1 := rfl
      rw [h0, map_one, map_one, Perm.one_apply]
      change Perm.SameCycle _ (BraidGroup.toPerm n (BraidGroup.mk n
        (FreeGroup.mk (w.take t.val))) p) _
      rw [← hfull]
      exact (sameCycle_of_pow_eq (i := 1) (by rw [pow_one])).symm
  · intro p
    have h := closureFlow_pow_take w hw w.length le_rfl p
    rw [List.take_length, finRotate_pow_self] at h
    exact (sameCycle_of_pow_eq h).symm
  · rintro ⟨t, p⟩
    have h := closureFlow_pow_take w hw t.val t.isLt.le p
    rw [finRotate_pow_zero t.val t.isLt] at h
    exact (sameCycle_of_pow_eq h).symm

/-- Two darts of the closure diagram of a braid word lie on one component of the diagram
exactly when the strands through them start in positions on one component of the closure. -/
theorem componentOf_closureDiagram_eq_iff (w : List (Fin (n - 1) × Bool))
    (d d' : Fin w.length × ZMod 4) :
    (closureDiagram w).componentOf d = (closureDiagram w).componentOf d' ↔
      Component.mk w (startOf w (dartPoint w d).1.val (dartPoint w d).2) =
        Component.mk w (startOf w (dartPoint w d').1.val (dartPoint w d').2) := by
  rw [Component.mk_eq_mk_iff, ← sameCycle_closureFlow_iff]
  exact (Diagram.PD.componentOf_eq_iff_rel (closureDiagram w) d d').trans
    (strandSetoid_iff_sameCycle w d d')

/-- The part of the crossing of a letter in the two linking numbers of two components of the
closure diagram, in the two orders: the crossing counts when its two strands are on the two
components. -/
theorem linking_term_closureDiagram (w : List (Fin (n - 1) × Bool))
    (d d' : (closureDiagram w).Dart) (j : Fin w.length) :
    ((if (closureDiagram w).overComponent j = (closureDiagram w).componentOf d ∧
          (closureDiagram w).underComponent j = (closureDiagram w).componentOf d' then
        (closureDiagram w).sign (closureOrientation w) j else 0) +
      (if (closureDiagram w).overComponent j = (closureDiagram w).componentOf d' ∧
          (closureDiagram w).underComponent j = (closureDiagram w).componentOf d then
        (closureDiagram w).sign (closureOrientation w) j else 0)) =
      ((if Component.mk w (startOf w j.val (leftPos w j)) =
            Component.mk w (startOf w (dartPoint w d).1.val (dartPoint w d).2) ∧
          Component.mk w (startOf w j.val (rightPos w j)) =
            Component.mk w (startOf w (dartPoint w d').1.val (dartPoint w d').2) then
          (if (w.get j).2 then (1 : ℤ) else -1) else 0) +
        (if Component.mk w (startOf w j.val (rightPos w j)) =
            Component.mk w (startOf w (dartPoint w d).1.val (dartPoint w d).2) ∧
          Component.mk w (startOf w j.val (leftPos w j)) =
            Component.mk w (startOf w (dartPoint w d').1.val (dartPoint w d').2) then
          (if (w.get j).2 then (1 : ℤ) else -1) else 0)) := by
  have hR : ∀ x : (closureDiagram w).Dart,
      (closureDiagram w).componentOf (j, 1) = (closureDiagram w).componentOf x ↔
        Component.mk w (startOf w j.val (rightPos w j)) =
          Component.mk w (startOf w (dartPoint w x).1.val (dartPoint w x).2) :=
    fun x => componentOf_closureDiagram_eq_iff w (j, 1) x
  have hL : ∀ x : (closureDiagram w).Dart,
      (closureDiagram w).componentOf (j, 0) = (closureDiagram w).componentOf x ↔
        Component.mk w (startOf w j.val (leftPos w j)) =
          Component.mk w (startOf w (dartPoint w x).1.val (dartPoint w x).2) := fun x => by
    have h0 : (closureDiagram w).componentOf (j, 2) = (closureDiagram w).componentOf (j, 0) :=
      (closureDiagram w).componentOf_opp (j, 0)
    have h1 : (closureDiagram w).componentOf (j, 2) = (closureDiagram w).componentOf x ↔
        Component.mk w (startOf w j.val (leftPos w j)) =
          Component.mk w (startOf w (dartPoint w x).1.val (dartPoint w x).2) :=
      componentOf_closureDiagram_eq_iff w (j, 2) x
    exact ⟨fun h => h1.1 (h0.trans h), fun h => h0.symm.trans (h1.2 h)⟩
  have hs : (closureDiagram w).sign (closureOrientation w) j =
      if (w.get j).2 then (1 : ℤ) else -1 := sign_closureOrientation w j
  rw [hs]
  unfold Diagram.PD.overComponent Diagram.PD.underComponent
  cases hodd : (closureDiagram w).oddOver j
  · simp only [Bool.false_eq_true, if_false, hR, hL]
    congr 1
    exact if_congr and_comm rfl rfl
  · simp only [if_true, hR, hL]
    rw [add_comm]
    congr 1
    exact if_congr and_comm rfl rfl

/-- **The linking matrix of the closure diagram of a braid word is the linking matrix of the
word.**  The component of the diagram through a dart corresponds to the component of the
closure through the position in which the strand through the dart starts. -/
theorem linkingMatrix_closureDiagram (w : List (Fin (n - 1) × Bool))
    (d d' : (closureDiagram w).Dart) :
    (closureDiagram w).linkingMatrix (closureOrientation w)
        ((closureDiagram w).componentOf d) ((closureDiagram w).componentOf d') =
      linkingMatrix w (Component.mk w (startOf w (dartPoint w d).1.val (dartPoint w d).2))
        (Component.mk w (startOf w (dartPoint w d').1.val (dartPoint w d').2)) := by
  have hsymm : (closureDiagram w).linking (closureOrientation w)
      ((closureDiagram w).componentOf d) ((closureDiagram w).componentOf d') =
      (closureDiagram w).linking (closureOrientation w)
        ((closureDiagram w).componentOf d') ((closureDiagram w).componentOf d) := by
    unfold Diagram.PD.linking Diagram.PD.overComponent Diagram.PD.underComponent
    exact (isPlanar_closureDiagram w).sum_sign_comm (closureOrientation w)
      (fun x => (closureDiagram w).componentOf x = (closureDiagram w).componentOf d)
      (fun x => (closureDiagram w).componentOf x = (closureDiagram w).componentOf d')
      (fun x => by rw [Diagram.PD.componentOf_edge])
      (fun x => by rw [Diagram.PD.componentOf_opp])
      (fun x => by rw [Diagram.PD.componentOf_edge])
      (fun x => by rw [Diagram.PD.componentOf_opp])
  have hsum : (closureDiagram w).linking (closureOrientation w)
      ((closureDiagram w).componentOf d) ((closureDiagram w).componentOf d') +
      (closureDiagram w).linking (closureOrientation w)
        ((closureDiagram w).componentOf d') ((closureDiagram w).componentOf d) =
      ∑ j : Fin w.length,
        ((if Component.mk w (startOf w j.val (leftPos w j)) =
              Component.mk w (startOf w (dartPoint w d).1.val (dartPoint w d).2) ∧
            Component.mk w (startOf w j.val (rightPos w j)) =
              Component.mk w (startOf w (dartPoint w d').1.val (dartPoint w d').2) then
            (if (w.get j).2 then (1 : ℤ) else -1) else 0) +
          (if Component.mk w (startOf w j.val (rightPos w j)) =
              Component.mk w (startOf w (dartPoint w d).1.val (dartPoint w d).2) ∧
            Component.mk w (startOf w j.val (leftPos w j)) =
              Component.mk w (startOf w (dartPoint w d').1.val (dartPoint w d').2) then
            (if (w.get j).2 then (1 : ℤ) else -1) else 0)) := by
    unfold Diagram.PD.linking
    rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => linking_term_closureDiagram w d d' j
  have h2 := two_mul_linkingMatrix w
    (Component.mk w (startOf w (dartPoint w d).1.val (dartPoint w d).2))
    (Component.mk w (startOf w (dartPoint w d').1.val (dartPoint w d').2))
  rw [sum_sum_ite_crossing w fun a b =>
    Component.mk w a = Component.mk w (startOf w (dartPoint w d).1.val (dartPoint w d).2) ∧
      Component.mk w b =
        Component.mk w (startOf w (dartPoint w d').1.val (dartPoint w d').2)] at h2
  change (closureDiagram w).linking (closureOrientation w) _ _ = _
  omega

/-- The same for the darts above the crossings of two letters: the dart above the crossing of the
`j`-th letter at the position `q` lies on the strand that is in the position `q` after the first
`j` letters, which starts in the position `(strandPerm (w.take j)).symm q`. -/
theorem linkingMatrix_closureDiagram_above (w : List (Fin (n - 1) × Bool)) {j j' : Fin w.length}
    {q q' : Fin n} (hq : q.val = (w.get j).1.val ∨ q.val = (w.get j).1.val + 1)
    (hq' : q'.val = (w.get j').1.val ∨ q'.val = (w.get j').1.val + 1) :
    (closureDiagram w).linkingMatrix (closureOrientation w)
        ((closureDiagram w).componentOf (j, dartAt w j q.val false))
        ((closureDiagram w).componentOf (j', dartAt w j' q'.val false)) =
      linkingMatrix w (Component.mk w ((strandPerm (w.take j.val)).symm q))
        (Component.mk w ((strandPerm (w.take j'.val)).symm q')) := by
  have key : ∀ x x' : Fin w.length × Fin n, dartPoint w (j, dartAt w j q.val false) = x →
      dartPoint w (j', dartAt w j' q'.val false) = x' →
      (closureDiagram w).linkingMatrix (closureOrientation w)
          ((closureDiagram w).componentOf (j, dartAt w j q.val false))
          ((closureDiagram w).componentOf (j', dartAt w j' q'.val false)) =
        linkingMatrix w (Component.mk w (startOf w x.1.val x.2))
          (Component.mk w (startOf w x'.1.val x'.2)) := by
    rintro _ _ rfl rfl
    exact linkingMatrix_closureDiagram w (j, dartAt w j q.val false)
      (j', dartAt w j' q'.val false)
  exact key (j, q) (j', q') (dartPoint_above hq) (dartPoint_above hq')

/-- The same correspondence of components for the darts above the crossings of two letters. -/
theorem componentOf_closureDiagram_above_eq_iff (w : List (Fin (n - 1) × Bool))
    {j j' : Fin w.length} {q q' : Fin n}
    (hq : q.val = (w.get j).1.val ∨ q.val = (w.get j).1.val + 1)
    (hq' : q'.val = (w.get j').1.val ∨ q'.val = (w.get j').1.val + 1) :
    (closureDiagram w).componentOf (j, dartAt w j q.val false) =
        (closureDiagram w).componentOf (j', dartAt w j' q'.val false) ↔
      Component.mk w ((strandPerm (w.take j.val)).symm q) =
        Component.mk w ((strandPerm (w.take j'.val)).symm q') := by
  have key : ∀ x x' : Fin w.length × Fin n, dartPoint w (j, dartAt w j q.val false) = x →
      dartPoint w (j', dartAt w j' q'.val false) = x' →
      ((closureDiagram w).componentOf (j, dartAt w j q.val false) =
          (closureDiagram w).componentOf (j', dartAt w j' q'.val false) ↔
        Component.mk w (startOf w x.1.val x.2) = Component.mk w (startOf w x'.1.val x'.2)) := by
    rintro _ _ rfl rfl
    exact componentOf_closureDiagram_eq_iff w (j, dartAt w j q.val false)
      (j', dartAt w j' q'.val false)
  exact key (j, q) (j', q') (dartPoint_above hq) (dartPoint_above hq')

/-- Every dart of the closure diagram lies on the component of a dart above the crossing of a
letter: a dart below a crossing is opposite to a dart above it. -/
theorem exists_componentOf_eq_above (w : List (Fin (n - 1) × Bool))
    (d : (closureDiagram w).Dart) :
    ∃ (j : Fin w.length) (q : Fin n),
      (q.val = (w.get j).1.val ∨ q.val = (w.get j).1.val + 1) ∧
        (closureDiagram w).componentOf d =
          (closureDiagram w).componentOf (j, dartAt w j q.val false) := by
  obtain ⟨(j : Fin w.length), i⟩ := d
  have hL : dartAt w j (leftPos w j).val false = 2 := if_pos rfl
  have hR : dartAt w j (rightPos w j).val false = 1 :=
    if_neg (by change (w.get j).1.val + 1 ≠ (w.get j).1.val; omega)
  have h0 : (closureDiagram w).componentOf (j, 2) = (closureDiagram w).componentOf (j, 0) :=
    (closureDiagram w).componentOf_opp (j, 0)
  have h3 : (closureDiagram w).componentOf (j, 1) = (closureDiagram w).componentOf (j, 3) :=
    (closureDiagram w).componentOf_opp (j, 3)
  have key : ∀ i : ZMod 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
  rcases key i with rfl | rfl | rfl | rfl
  · exact ⟨j, leftPos w j, Or.inl rfl, by rw [hL]; exact h0.symm⟩
  · exact ⟨j, rightPos w j, Or.inr rfl, by rw [hR]⟩
  · exact ⟨j, leftPos w j, Or.inl rfl, by rw [hL]⟩
  · exact ⟨j, rightPos w j, Or.inr rfl, by rw [hR]; exact h3.symm⟩

end ReshetikhinTuraev
