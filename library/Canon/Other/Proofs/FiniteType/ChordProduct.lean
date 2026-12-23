import Canon.Other.Proofs.Lemmas.FiniteType.Chord.FourTermTravel

/-!
# The stacking product of chord diagrams on strands

Diagrams on the same number of upward strands are multiplied by putting the first factor on top
of the second.
-/

noncomputable section

namespace Canon.FiniteType

variable {α α' β β' γ : Type*} [DecidableEq α] [DecidableEq α'] [DecidableEq β] [DecidableEq β']
  [DecidableEq γ] [Fintype α] [Fintype β] [Fintype γ] {R : Type*} [CommRing R] {m i j k : ℕ}

namespace ChordWord

/-- The word of `w` on top of `w'`: along each strand first the ends of `w'`, then those of
`w`. -/
def stack (w : ChordWord (Skeleton.strands m) α) (w' : ChordWord (Skeleton.strands m) β) :
    ChordWord (Skeleton.strands m) (α ⊕ β) where
  word c := (w'.word c).map .inr ++ (w.word c).map .inl
  count_eq_two := by
    rintro (a | b)
    · refine (Finset.sum_congr rfl fun c _ => ?_).trans (w.count_eq_two a)
      exact (count_append_left Sum.inl_injective (fun _ _ => Sum.inr_ne_inl) _ _ _).2
    · refine (Finset.sum_congr rfl fun c _ => ?_).trans (w'.count_eq_two b)
      exact (count_append_left Sum.inr_injective (fun _ _ => Sum.inl_ne_inr) _ _ _).1

omit [Fintype α] [Fintype β] in
theorem Equivalent.stack {v : ChordWord (Skeleton.strands m) α}
    {v' : ChordWord (Skeleton.strands m) α'} {w : ChordWord (Skeleton.strands m) β}
    {w' : ChordWord (Skeleton.strands m) β'} (hv : v.Equivalent v') (hw : w.Equivalent w') :
    (v.stack w).Equivalent (v'.stack w') := by
  obtain ⟨e, he⟩ := hv
  obtain ⟨f, hf⟩ := hw
  refine ⟨e.sumCongr f, fun c => ?_⟩
  have h1 := he c
  have h2 := hf c
  rcases c with c | c
  · exact c.elim0
  · refine .of_eq ?_
    simp only [Skeleton.SameOrder] at h1 h2
    simp [ChordWord.stack, ← h1, ← h2, List.map_map, Function.comp_def]

/-- The empty word, without chords, on the skeleton `X`. -/
def empty (X : Skeleton) : ChordWord X (Fin 0) where
  word _ := []
  count_eq_two a := a.elim0

end ChordWord

namespace ChordDiagram

/-- The diagram without chords. -/
def empty (X : Skeleton) : ChordDiagram X 0 := .mk (ChordWord.empty X)

/-- The product of chord diagrams on strands puts the first one on top of the second, the
strands pointing upwards.



-/
def stack (D : ChordDiagram (Skeleton.strands m) i) (D' : ChordDiagram (Skeleton.strands m) j) :
    ChordDiagram (Skeleton.strands m) (i + j) :=
  Quotient.liftOn₂ D D' (fun w w' => (w.stack w').diagram (by simp)) fun _ _ _ _ h h' =>
    (ChordWord.diagram_eq_iff _ _).2 (ChordWord.Equivalent.stack h h')

theorem stack_mk (w : ChordWord (Skeleton.strands m) (Fin i))
    (w' : ChordWord (Skeleton.strands m) (Fin j)) :
    (mk w).stack (mk w') = (w.stack w').diagram (by simp) := rfl

end ChordDiagram

namespace FramedChordSpace

theorem satisfiesFourTerm_stack_right (D : ChordDiagram (Skeleton.strands m) i) :
    SatisfiesFourTerm fun D' : ChordDiagram (Skeleton.strands m) j =>
      ofDiagram R (D.stack D') := by
  obtain ⟨w, rfl⟩ := ChordDiagram.mk_surjective D
  intro T
  rw [T.sum_fixedEnds (fun D' => ofDiagram R ((ChordDiagram.mk w).stack D'))
    (fun v => ChordWord.classOf R (i + j)
      fun c => (v c).map .inr ++ (w.word c).map (.inl : Fin i → Fin i ⊕ Fin j))
    fun v => ChordWord.classOf_word (w.stack v) (by simp)]
  refine Eq.trans ?_ (sum_travel_classOf_eq_zero (R := R)
    (fun c => (T.word c).map .inr ++ (w.word c).map (.inl : Fin i → Fin i ⊕ Fin j))
    (.inr T.fixedChord) (.inr T.movingChord) (by simpa using T.fixedChord_ne_movingChord)
    (n := i + j) (by simp) ?_)
  · refine Finset.sum_congr rfl fun c _ => ?_
    rw [travel_append, travel_eq_zero (l := (w.word c).map _) (by simp), add_zero,
      travel_map Sum.inr_injective]
    refine congrArg _ (funext fun r => congrArg _ (funext fun d => ?_))
    by_cases hd : d = c <;> simp [hd]
  · rintro (a | b)
    · refine (Finset.sum_congr rfl fun c _ => ?_).trans ((w.count_eq_two a).trans (by simp))
      exact (count_append_left Sum.inl_injective (fun _ _ => Sum.inr_ne_inl) _ _ _).2
    · refine (Finset.sum_congr rfl fun c _ => ?_).trans ((T.count_eq b).trans (by simp))
      exact (count_append_left Sum.inr_injective (fun _ _ => Sum.inl_ne_inr) _ _ _).1

theorem satisfiesFourTerm_stack_left (D' : ChordDiagram (Skeleton.strands m) j) :
    SatisfiesFourTerm fun D : ChordDiagram (Skeleton.strands m) i =>
      ofDiagram R (D.stack D') := by
  obtain ⟨w', rfl⟩ := ChordDiagram.mk_surjective D'
  intro T
  rw [T.sum_fixedEnds (fun D => ofDiagram R (D.stack (ChordDiagram.mk w')))
    (fun v => ChordWord.classOf R (i + j)
      fun c => (w'.word c).map (.inr : Fin j → Fin i ⊕ Fin j) ++ (v c).map .inl)
    fun v => ChordWord.classOf_word (v.stack w') (by simp)]
  refine Eq.trans ?_ (sum_travel_classOf_eq_zero (R := R)
    (fun c => (w'.word c).map (.inr : Fin j → Fin i ⊕ Fin j) ++ (T.word c).map .inl)
    (.inl T.fixedChord) (.inl T.movingChord) (by simpa using T.fixedChord_ne_movingChord)
    (n := i + j) (by simp) ?_)
  · refine Finset.sum_congr rfl fun c _ => ?_
    rw [travel_append, travel_eq_zero (l := (w'.word c).map _) (by simp), zero_add,
      travel_map Sum.inl_injective]
    refine congrArg _ (funext fun r => congrArg _ (funext fun d => ?_))
    by_cases hd : d = c <;> simp [hd]
  · rintro (a | b)
    · refine (Finset.sum_congr rfl fun c _ => ?_).trans ((T.count_eq a).trans (by simp))
      exact (count_append_left Sum.inl_injective (fun _ _ => Sum.inr_ne_inl) _ _ _).2
    · refine (Finset.sum_congr rfl fun c _ => ?_).trans ((w'.count_eq_two b).trans (by simp))
      exact (count_append_left Sum.inr_injective (fun _ _ => Sum.inl_ne_inr) _ _ _).1

/-- The stacking product of framed chord diagrams on strands, as a bilinear map: the first
argument goes on top.



-/
def stack : FramedChordSpace R (Skeleton.strands m) i →ₗ[R]
    FramedChordSpace R (Skeleton.strands m) j →ₗ[R]
      FramedChordSpace R (Skeleton.strands m) (i + j) :=
  lift (fun D => lift (fun D' => ofDiagram R (D.stack D')) (satisfiesFourTerm_stack_right D))
    fun T => linearMap_ext fun D' => by
      simp only [LinearMap.sum_apply, LinearMap.sub_apply, lift_ofDiagram, LinearMap.zero_apply]
      exact satisfiesFourTerm_stack_left D' T

@[simp] theorem stack_ofDiagram (D : ChordDiagram (Skeleton.strands m) i)
    (D' : ChordDiagram (Skeleton.strands m) j) :
    stack (ofDiagram R D) (ofDiagram R D') = ofDiagram R (D.stack D') := by
  exact (LinearMap.congr_fun (lift_ofDiagram _ _ D) _).trans (lift_ofDiagram _ _ D')

end FramedChordSpace

end Canon.FiniteType
