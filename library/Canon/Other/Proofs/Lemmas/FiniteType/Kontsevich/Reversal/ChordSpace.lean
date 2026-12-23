import Canon.Other.Proofs.FiniteType.ChordSpace
import Canon.Other.Proofs.Lemmas.FiniteType.Gluing.Basic
import Canon.Other.Proofs.Lemmas.FiniteType.Chord.KinkBlocks

/-!
# Reversing components of the skeleton of chord diagrams

A chord diagram with some components run backwards is read with the words on them reversed and
with a factor `-1` for each end on them. The signs make this respect the four-term relations also
between different components, so it acts on both spaces of chord diagrams.

## Main definitions

* `Canon.FiniteType.ChordDiagram.reversedClass`: the signed class of the reversed diagram.
* `Canon.FiniteType.FramedChordSpace.reverse`, `Canon.FiniteType.ChordSpace.reverse`.
-/

noncomputable section

namespace Canon.FiniteType

variable {X : Skeleton} {R : Type*} [CommRing R] {n : ℕ} {α : Type*}

/-- Reversed, two sequences in the same order are in the same order. -/
theorem Skeleton.SameOrder.reverse {c : X.Component} {u v : List α}
    (h : X.SameOrder c u v) : X.SameOrder c u.reverse v.reverse := by
  cases c
  · exact List.IsRotated.reverse h
  · exact congrArg _ h

namespace ChordWord

/-- The words with those on the marked components read backwards. -/
def reverseWords (r : X.Component → Bool) (v : X.Component → List α) (c : X.Component) : List α :=
  if r c then (v c).reverse else v c

variable (R) in
/-- The factor `-1` for every end on a marked component. -/
def endsSign (r : X.Component → Bool) (v : X.Component → List α) : R :=
  ∏ c, if r c then (-1) ^ (v c).length else 1

/-- The sign squares to one. -/
theorem endsSign_mul_self (r : X.Component → Bool) (v : X.Component → List α) :
    endsSign R r v * endsSign R r v = 1 := by
  rw [endsSign, ← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun c _ => ?_
  split_ifs <;> simp [← mul_pow]

/-- The sign only depends on the lengths of the words. -/
theorem endsSign_congr {β : Type*} (r : X.Component → Bool) {v : X.Component → List α}
    {v' : X.Component → List β} (h : ∀ c, (v c).length = (v' c).length) :
    endsSign R r v = endsSign R r v' :=
  Finset.prod_congr rfl fun c _ => by rw [h c]

/-- One more end on a component changes the sign iff it is marked. -/
theorem endsSign_update (r : X.Component → Bool) (v : X.Component → List α) (c : X.Component)
    {l : List α} (hl : l.length = (v c).length + 1) :
    endsSign R r (Function.update v c l) = (if r c then -1 else 1) * endsSign R r v := by
  classical
  rw [endsSign, endsSign, Fintype.prod_eq_mul_prod_compl c,
    Fintype.prod_eq_mul_prod_compl c (fun d => if r d then (-1 : R) ^ (v d).length else 1),
    Function.update_self, ← mul_assoc]
  congr 1
  · split_ifs <;> simp [hl, pow_succ]
  · refine Finset.prod_congr rfl fun d hd => ?_
    rw [Function.update_of_ne (by simpa using hd)]

/-- Reversed, the words carry every name as often as before. -/
theorem count_reverseWords [DecidableEq α] (r : X.Component → Bool) (v : X.Component → List α)
    (c : X.Component)
    (a : α) : (reverseWords r v c).count a = (v c).count a := by
  unfold reverseWords
  split_ifs <;> simp

/-- The chord word with the marked components read backwards. -/
def reverseAt [DecidableEq α] (r : X.Component → Bool) (w : ChordWord X α) : ChordWord X α where
  word := reverseWords r w.word
  count_eq_two a := by simp_rw [count_reverseWords]; exact w.count_eq_two a

/-- Reading backwards respects renaming and rotation. -/
theorem sameOrder_reverseWords (r : X.Component → Bool) {β : Type*} (f : α → β)
    {v : X.Component → List α} {v' : X.Component → List β}
    (h : ∀ c, X.SameOrder c ((v c).map f) (v' c)) (c : X.Component) :
    X.SameOrder c ((reverseWords r v c).map f) (reverseWords r v' c) := by
  unfold reverseWords
  split_ifs
  · rw [List.map_reverse]; exact (h c).reverse
  · exact h c

end ChordWord

namespace ChordDiagram

open ChordWord

variable (R) in
/-- The signed class of the diagram with the marked components run backwards. -/
def reversedClass (r : X.Component → Bool) (D : ChordDiagram X n) : FramedChordSpace R X n :=
  Quotient.liftOn D (fun w => endsSign R r w.word • classOf R n (reverseWords r w.word))
    fun w w' ⟨e, h⟩ => by
      rw [endsSign_congr r (v' := w'.word) fun c => by simpa using (h c).perm.length_eq,
        classOf_congr e (sameOrder_reverseWords r e h)]

/-- The signed class read off a word. -/
theorem reversedClass_mk (r : X.Component → Bool) (w : ChordWord X (Fin n)) :
    (mk w).reversedClass R r =
      endsSign R r w.word • FramedChordSpace.ofDiagram R (mk (w.reverseAt r)) := by
  rw [← classOf_word_fin]
  rfl

/-- Reversing keeps the isolated chords. -/
theorem hasIsolatedChord_reverse (r : X.Component → Bool) {w : ChordWord X (Fin n)}
    (h : (mk w).HasIsolatedChord) : (mk (w.reverseAt r)).HasIsolatedChord := by
  obtain ⟨a, c, u, v, s, hc, hv⟩ := hasIsolatedChord_mk.1 h
  refine hasIsolatedChord_mk.2 ?_
  by_cases hr : r c
  · refine ⟨a, c, s.reverse, v.reverse, u.reverse, ?_, fun b hb => ?_⟩
    · simpa [ChordWord.reverseAt, reverseWords, hr, List.append_assoc] using hc.reverse
    · simpa using hv b (List.mem_reverse.1 hb)
  · exact ⟨a, c, u, v, s, by simpa [ChordWord.reverseAt, reverseWords, hr] using hc, hv⟩

end ChordDiagram

namespace FramedChordSpace

open ChordWord

/-- The signed reversed classes satisfy the four-term relations. -/
theorem satisfiesFourTerm_reversedClass (r : X.Component → Bool) :
    SatisfiesFourTerm fun D : ChordDiagram X n => D.reversedClass R r := fun T => by
  refine (T.sum_fixedEnds (fun D => D.reversedClass R r)
    (fun v => endsSign R r v • classOf R n (reverseWords r v)) fun w => rfl).trans ?_
  have hterm : ∀ c, travel T.fixedChord T.movingChord (T.word c)
      (fun l => endsSign R r (Function.update T.word c l) •
        classOf R n (reverseWords r (Function.update T.word c l))) =
      endsSign R r T.word • travel T.fixedChord T.movingChord (reverseWords r T.word c)
        (fun l => classOf R n (Function.update (reverseWords r T.word) c l)) := fun c => by
    have hupd : ∀ l, reverseWords r (Function.update T.word c l) =
        Function.update (reverseWords r T.word) c (if r c then l.reverse else l) := fun l => by
      funext d
      by_cases hd : d = c
      · subst hd; simp [reverseWords]
      · simp [reverseWords, Function.update_of_ne hd]
    rw [travel_congr (g' := fun l => ((if r c then (-1 : R) else 1) * endsSign R r T.word) •
      classOf R n (Function.update (reverseWords r T.word) c (if r c then l.reverse else l)))
      fun i hi => by
      rw [endsSign_update r T.word c (List.length_insertIdx_of_le_length hi _), hupd]]
    clear hupd
    set g : List (Fin n) → FramedChordSpace R X n := fun l =>
      classOf R n (Function.update (reverseWords r T.word) c l)
    set s := endsSign R r T.word
    by_cases hr : r c
    · rw [if_pos hr]
      simp only [neg_one_mul, neg_smul, hr, if_true]
      rw [← neg_neg (travel _ _ (T.word c) _), ← travel_reversed _ _ _ (fun l => -(s • g l))]
      simp only [reverseWords, hr, if_true]
      rw [show (fun l => -(s • g l)) = fun l => (-(DistribSMul.toAddMonoidHom _ s)) (g l)
        from rfl, travel_map_addHom]
      simp
    · simp only [Bool.not_eq_true] at hr
      simp only [hr, Bool.false_eq_true, if_false, one_mul, reverseWords]
      exact travel_map_addHom (DistribSMul.toAddMonoidHom _ s) _ _ _ g
  rw [Finset.sum_congr rfl fun c _ => hterm c, ← Finset.smul_sum,
    sum_travel_classOf_eq_zero _ _ _ T.fixedChord_ne_movingChord (Fintype.card_fin n) fun b => by
      simp_rw [count_reverseWords]; exact T.count_eq b,
    smul_zero]

/-- Running the marked components backwards, with a sign for each end on them. -/
def reverse (r : X.Component → Bool) : FramedChordSpace R X n →ₗ[R] FramedChordSpace R X n :=
  lift (fun D => D.reversedClass R r) (satisfiesFourTerm_reversedClass r)

/-- The reversed class of a word. -/
theorem reverse_ofDiagram (r : X.Component → Bool) (w : ChordWord X (Fin n)) :
    reverse r (ofDiagram R (.mk w)) =
      endsSign R r w.word • ofDiagram R (.mk (w.reverseAt r)) := by
  rw [reverse, lift_ofDiagram, ChordDiagram.reversedClass_mk]

end FramedChordSpace

namespace ChordSpace

open ChordWord

/-- Running the marked components backwards, with a sign for each end on them, modulo the
one-term relation. -/
def reverse (r : X.Component → Bool) : ChordSpace R X n →ₗ[R] ChordSpace R X n :=
  lift (fun D => ofFramed R (D.reversedClass R r))
    (fun T => by
      have := congrArg (ofFramed R) (FramedChordSpace.satisfiesFourTerm_reversedClass (R := R) r T)
      simpa [map_sum, map_sub] using this)
    fun D hD => by
      obtain ⟨w, rfl⟩ := ChordDiagram.mk_surjective D
      show ofFramed R ((ChordDiagram.mk w).reversedClass R r) = 0
      rw [ChordDiagram.reversedClass_mk, map_smul, ofFramed_ofDiagram,
        satisfiesOneTerm_ofDiagram R _ (ChordDiagram.hasIsolatedChord_reverse r hD), smul_zero]

/-- The reversed class of a word modulo the one-term relation. -/
theorem reverse_ofDiagram (r : X.Component → Bool) (w : ChordWord X (Fin n)) :
    reverse r (ofDiagram R (.mk w)) =
      endsSign R r w.word • ofDiagram R (.mk (w.reverseAt r)) := by
  refine (lift_ofDiagram (R := R) (fun D => ofFramed R (D.reversedClass R r)) ?_ ?_
      (.mk w)).trans ?_
  rw [ChordDiagram.reversedClass_mk, map_smul, ofFramed_ofDiagram]

end ChordSpace

end Canon.FiniteType
