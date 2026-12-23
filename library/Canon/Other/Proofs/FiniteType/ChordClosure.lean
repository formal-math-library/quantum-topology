import Canon.Other.Proofs.FiniteType.ChordProduct
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Closing the line into the circle

Closing up an interval into a circle is an isomorphism of the spaces of chord diagrams modulo the
four-term relations, framed or unframed: where a circle is cut does not matter. This turns
stacking into the connected sum of diagrams on the circle.
-/

noncomputable section

namespace Canon.FiniteType

variable {α : Type*} [DecidableEq α] [Fintype α] {R : Type*} [CommRing R] {n i j : ℕ}

namespace ChordWord

/-- The word on the circle got by joining the two ends of the interval. -/
def closeUp (w : ChordWord Skeleton.interval α) : ChordWord Skeleton.circle α where
  word _ := w.word (.inr 0)
  count_eq_two a := by simpa using w.count_eq_two a

/-- The word on the interval got by cutting the circle at the start of the word. -/
def cutOpen (w : ChordWord Skeleton.circle α) : ChordWord Skeleton.interval α where
  word _ := w.word (.inl 0)
  count_eq_two a := by simpa using w.count_eq_two a

theorem classOf_cons_eq_concat (m : α) (l : List α) (hcard : Fintype.card α = n)
    (hl : ∀ b, (m :: l).count b = 2) :
    classOf R n (fun _ : Skeleton.interval.Component => m :: l) =
      classOf R n fun _ : Skeleton.interval.Component => l ++ [m] := by
  have hm : ∀ b, l.count b = if b = m then 1 else 2 := fun b => by
    have := hl b
    rw [List.count_cons] at this
    by_cases hb : b = m
    · subst hb
      simp only [beq_self_eq_true, if_true] at this ⊢
      omega
    · simp only [beq_iff_eq, Ne.symm hb, hb, if_false, add_zero] at this ⊢
      exact this
  let g : List α → FramedChordSpace R Skeleton.interval n := fun r =>
    classOf R n fun _ : Skeleton.interval.Component => r
  have hsum : ∑ a, travel a m l g = 0 := by
    refine Finset.sum_eq_zero fun a _ => ?_
    by_cases ha : a = m
    · subst ha
      exact travel_self _ _ _
    · have h := sum_travel_classOf_eq_zero (R := R) (fun _ : Skeleton.interval.Component => l) a m
        ha hcard fun b => by simpa using hm b
      rw [Fintype.sum_sum_type] at h
      simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add, Fin.sum_univ_one] at h
      refine Eq.trans (congrArg _ (funext fun r => congrArg (classOf R n) (funext fun c => ?_))) h
      rcases c with c | c
      · exact c.elim0
      · rw [Subsingleton.elim c 0, Function.update_self]
  rw [sum_travel, sub_eq_zero] at hsum
  exact hsum.symm

theorem classOf_rotate (l : List α) (hcard : Fintype.card α = n) (hl : ∀ b, l.count b = 2)
    (k : ℕ) : classOf R n (fun _ : Skeleton.interval.Component => l.rotate k) =
      classOf R n fun _ : Skeleton.interval.Component => l := by
  induction k generalizing l with
  | zero => simp
  | succ k ih =>
    cases l with
    | nil => simp
    | cons m l =>
      have hl' : ∀ b, (l ++ [m]).count b = 2 := fun b => by
        rw [(List.perm_append_singleton m l).count_eq]
        exact hl b
      rw [List.rotate_cons_succ, ih _ hl', classOf_cons_eq_concat m l hcard hl]

theorem classOf_cutOpen_congr {w w' : ChordWord Skeleton.circle (Fin n)} (h : w.Equivalent w') :
    classOf R n w.cutOpen.word = classOf R n w'.cutOpen.word := by
  obtain ⟨e, h⟩ := h
  obtain ⟨k, hk⟩ : (w.word (.inl 0)).map e ~r w'.word (.inl 0) := h (.inl 0)
  rw [show w'.cutOpen.word = fun _ => ((w.word (.inl 0)).map e).rotate k from funext fun _ =>
    hk.symm, classOf_rotate _ (Fintype.card_fin n) fun b => by
      simpa using (w.relabel e).count_eq_two b]
  exact classOf_congr e fun c => .of_eq rfl

end ChordWord

namespace ChordDiagram

/-- The diagram on the circle got by closing up the interval.


-/
def closeUp (D : ChordDiagram Skeleton.interval n) : ChordDiagram Skeleton.circle n :=
  Quotient.liftOn D (fun w => .mk w.closeUp) fun w w' ⟨e, h⟩ => mk_eq_mk.2 ⟨e, fun c => by
    rcases c with c | c
    · refine .of_eq ?_
      simpa [ChordWord.closeUp, Skeleton.SameOrder] using h (.inr 0)
    · exact c.elim0⟩

theorem closeUp_mk (w : ChordWord Skeleton.interval (Fin n)) : (mk w).closeUp = mk w.closeUp := rfl

theorem hasIsolatedChord_closeUp {D : ChordDiagram Skeleton.interval n}
    (hD : D.HasIsolatedChord) : D.closeUp.HasIsolatedChord := by
  obtain ⟨w, rfl⟩ := mk_surjective D
  obtain ⟨a, c, u, v, s, hc, hv⟩ := hD
  rcases c with c | c
  · exact c.elim0
  · refine ⟨a, .inl 0, u, v, s, .of_eq ?_, hv⟩
    simpa [ChordWord.closeUp, Subsingleton.elim c 0, Skeleton.SameOrder] using hc

/-- The class on the interval of a diagram on the circle cut at some point. -/
def cutClass (R : Type*) [CommRing R] (D : ChordDiagram Skeleton.circle n) :
    FramedChordSpace R Skeleton.interval n :=
  Quotient.liftOn D (fun w => FramedChordSpace.ofDiagram R (.mk w.cutOpen)) fun w w' h => by
    simpa only [ChordWord.classOf_word_fin] using ChordWord.classOf_cutOpen_congr (R := R) h

theorem cutClass_mk (w : ChordWord Skeleton.circle (Fin n)) :
    (mk w).cutClass R = FramedChordSpace.ofDiagram R (mk w.cutOpen) := rfl

theorem cutClass_eq_isolated {D : ChordDiagram Skeleton.circle n} (hD : D.HasIsolatedChord) :
    ∃ D' : ChordDiagram Skeleton.interval n, D'.HasIsolatedChord ∧
      D.cutClass R = FramedChordSpace.ofDiagram R D' := by
  obtain ⟨w, rfl⟩ := mk_surjective D
  obtain ⟨a, c, u, v, s, hc, hv⟩ := hD
  rcases c with c | c
  swap
  · exact c.elim0
  rw [Subsingleton.elim c 0] at hc
  have hlist : ∀ b, (u ++ [a] ++ v ++ [a] ++ s).count b = 2 := fun b => by
    rw [← hc.perm.count_eq]
    simpa using w.count_eq_two b
  refine ⟨mk ⟨fun _ => u ++ [a] ++ v ++ [a] ++ s, fun b => by simpa using hlist b⟩,
    ⟨a, .inr 0, u, v, s, rfl, hv⟩, ?_⟩
  obtain ⟨k, hk⟩ := hc
  rw [cutClass_mk, ← ChordWord.classOf_word_fin, ← ChordWord.classOf_word_fin]
  show _ = ChordWord.classOf R n fun _ => u ++ [a] ++ v ++ [a] ++ s
  rw [← hk, ChordWord.classOf_rotate _ (Fintype.card_fin n) fun b => by
    simpa using w.count_eq_two b]
  rfl

end ChordDiagram

namespace FramedChordSpace

theorem satisfiesFourTerm_closeUp :
    SatisfiesFourTerm fun D : ChordDiagram Skeleton.interval n => ofDiagram R D.closeUp :=
  fun T => by
    refine (T.sum_fixedEnds (fun D => ofDiagram R D.closeUp)
      (fun v => ChordWord.classOf R n fun _ : Skeleton.circle.Component => v (.inr 0))
      fun w => ChordWord.classOf_word_fin w.closeUp).trans ?_
    refine Eq.trans ?_ (sum_travel_classOf_eq_zero (R := R)
      (fun _ : Skeleton.circle.Component => T.word (.inr 0)) T.fixedChord T.movingChord
      T.fixedChord_ne_movingChord (Fintype.card_fin n) fun b => by simpa using T.count_eq b)
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add, add_zero, Fin.sum_univ_one]
    refine congrArg _ (funext fun r => congrArg _ (funext fun c => ?_))
    rcases c with c | c
    · simp [Subsingleton.elim c 0]
    · exact c.elim0

theorem satisfiesFourTerm_cutClass :
    SatisfiesFourTerm fun D : ChordDiagram Skeleton.circle n => D.cutClass R := fun T => by
  refine (T.sum_fixedEnds (fun D => D.cutClass R)
    (fun v => ChordWord.classOf R n fun _ : Skeleton.interval.Component => v (.inl 0))
    fun w => ChordWord.classOf_word_fin w.cutOpen).trans ?_
  refine Eq.trans ?_ (sum_travel_classOf_eq_zero (R := R)
    (fun _ : Skeleton.interval.Component => T.word (.inl 0)) T.fixedChord T.movingChord
    T.fixedChord_ne_movingChord (Fintype.card_fin n) fun b => by simpa using T.count_eq b)
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add, add_zero, Fin.sum_univ_one]
  refine congrArg _ (funext fun r => congrArg _ (funext fun c => ?_))
  rcases c with c | c
  · exact c.elim0
  · simp [Subsingleton.elim c 0]

/-- Closing the line into the circle, as an isomorphism of the spaces of framed chord diagrams;
its inverse cuts the circle at any point. -/
def closeUpEquiv :
    FramedChordSpace R Skeleton.interval n ≃ₗ[R] FramedChordSpace R Skeleton.circle n :=
  LinearEquiv.ofLinearMap (lift _ satisfiesFourTerm_closeUp) (lift _ satisfiesFourTerm_cutClass)
    (linearMap_ext fun D => by
      obtain ⟨w, rfl⟩ := ChordDiagram.mk_surjective D
      simp only [LinearMap.coe_comp, Function.comp_apply, lift_ofDiagram, LinearMap.id_coe, id_eq]
      rw [ChordDiagram.cutClass_mk, lift_ofDiagram, ChordDiagram.closeUp_mk]
      refine congrArg _ (congrArg _ (ChordWord.ext (funext fun c => ?_)))
      rcases c with c | c
      · simp [ChordWord.closeUp, ChordWord.cutOpen, Subsingleton.elim c 0]
      · exact c.elim0)
    (linearMap_ext fun D => by
      obtain ⟨w, rfl⟩ := ChordDiagram.mk_surjective D
      simp only [LinearMap.coe_comp, Function.comp_apply, lift_ofDiagram, LinearMap.id_coe, id_eq]
      rw [ChordDiagram.closeUp_mk, ChordDiagram.cutClass_mk]
      refine congrArg _ (congrArg _ (ChordWord.ext (funext fun c => ?_)))
      rcases c with c | c
      · exact c.elim0
      · simp [ChordWord.closeUp, ChordWord.cutOpen, Subsingleton.elim c 0])

@[simp] theorem closeUpEquiv_ofDiagram (D : ChordDiagram Skeleton.interval n) :
    closeUpEquiv (ofDiagram R D) = ofDiagram R D.closeUp :=
  lift_ofDiagram _ satisfiesFourTerm_closeUp D

@[simp] theorem closeUpEquiv_symm_ofDiagram (D : ChordDiagram Skeleton.circle n) :
    closeUpEquiv.symm (ofDiagram R D) = D.cutClass R :=
  lift_ofDiagram _ satisfiesFourTerm_cutClass D

/-- The product of chord diagrams on the circle, their connected sum: both circles are cut
anywhere and glued into one.

-/
def connectSum : FramedChordSpace R Skeleton.circle i →ₗ[R]
    FramedChordSpace R Skeleton.circle j →ₗ[R] FramedChordSpace R Skeleton.circle (i + j) :=
  (stack.compl₁₂ closeUpEquiv.symm.toLinearMap closeUpEquiv.symm.toLinearMap).compr₂
    closeUpEquiv.toLinearMap

theorem connectSum_apply (a : FramedChordSpace R Skeleton.circle i)
    (b : FramedChordSpace R Skeleton.circle j) :
    connectSum a b = closeUpEquiv (stack (closeUpEquiv.symm a) (closeUpEquiv.symm b)) := rfl

/-- The connected sum of two diagrams is drawn by the two words, one after the other. -/
theorem connectSum_mk (w : ChordWord Skeleton.circle (Fin i))
    (w' : ChordWord Skeleton.circle (Fin j)) :
    connectSum (ofDiagram R (.mk w)) (ofDiagram R (.mk w')) =
      ofDiagram R (.mk ((w.cutOpen.stack w'.cutOpen).relabel finSumFinEquiv).closeUp) := by
  rw [connectSum_apply, closeUpEquiv_symm_ofDiagram, closeUpEquiv_symm_ofDiagram,
    ChordDiagram.cutClass_mk, ChordDiagram.cutClass_mk, stack_ofDiagram, ChordDiagram.stack_mk,
    ChordWord.diagram_eq_mk _ _ finSumFinEquiv, closeUpEquiv_ofDiagram, ChordDiagram.closeUp_mk]

end FramedChordSpace

end Canon.FiniteType
