import Canon.Lemmas.WFoam.ChordHomogeneous

/-!
# One chord on a strand with a closed component beside it

Among the chord diagrams with one chord on a graph without vertices the relations identify only
different writings of one diagram, so the number of chord ends on closed components is seen by the
classes (`WFoamB.ChordRel.respects_loopEnds`). On the strand with one closed component beside it
there are three chords up to this identification: with both ends on the strand, with one end on
each, and with both ends on the component (`WFoamB.ChordRel.exists_cls_linkedChord`). Their classes
are linearly independent (`WFoamB.ChordRel.linearIndependent_linkedChord`).
-/

namespace WFoamB.ChordRel

open Diagram SKTG

variable (K : Type*) [Field K]

/-- Two writings of one chord diagram have as many chord ends on closed components. -/
theorem Rewritten.length_loops_flatten {d d' : Diagram Unit} (h : Rewritten d d') :
    d'.loops.flatten.length = d.loops.flatten.length := by
  have e : ∀ x : Diagram Unit, x.loops.flatten.length =
      ((x.loops.map fun w : List Mark => (w : Cycle Mark)).map Cycle.length).sum := fun x => by
    rw [List.length_flatten, List.map_map]
    rfl
  rcases h with h | ⟨σ, rfl⟩ | ⟨c, rfl⟩
  · rw [e, e, ((relisted_iff d d').1 h).2.2.2.2.2]
  · simp [Diagram.mapMarks, List.length_flatten, Function.comp_def]
  · simp [Diagram.swapMarks, Diagram.mapMarks, List.length_flatten, Function.comp_def]

/-- The map that counts the chord diagrams without vertices that have one chord and `n` chord
ends on closed components respects the relations. -/
theorem respects_loopEnds (n : ℕ) :
    Respects K fun e : Diagram Unit =>
      if e.vertices = [] ∧ e.chords.length = 1 ∧ e.loops.flatten.length = n then (1 : K) else 0 :=
  ⟨fun e e' _ _ _ hr => by
      simp only [hr.length_chords, hr.sameShape.2.1, hr.length_loops_flatten],
    fun e a b _ _ ha hb hab => evalTerms_eq_zero_of_forall fun t ht => if_neg fun h' => by
      rw [chords_of_mem_fourTTerms ht] at h'
      omega,
    fun e v m _ _ hve _ => evalTerms_eq_zero_of_forall fun t ht => if_neg fun h' => by
      obtain ⟨l, -, rfl⟩ := List.mem_map.1 ht
      have e0 : e.vertices = [] := h'.1
      simp [e0] at hve⟩

/-- The strand with a closed component beside it and one chord: `w` are the chord ends on the strand
and `v` those on the component. -/
def linked (w v : List Mark) : Diagram Unit :=
  Diagram.mk 2 [] 0 [(End.tangle 0, w, End.tangle 1)] [v] [()]

/-- The chord on the strand with a closed component beside it that has `i` ends on the component. -/
def linkedChord (i : Fin 3) : Diagram Unit :=
  linked ([Mark.over 0, Mark.under 0].take (2 - i)) ([Mark.over 0, Mark.under 0].drop (2 - i))

/-- These are chord diagrams with one chord and `i` chord ends on the closed component. -/
theorem linkedChord_spec (i : Fin 3) : IsChordDiagram (linkedChord i) ∧
    (linkedChord i).vertices = [] ∧ (linkedChord i).chords.length = 1 ∧
      (linkedChord i).loops.flatten.length = i := by
  revert i
  decide

/-- Every chord diagram with one chord on the strand with a closed component beside it is one of the
three, up to the order of the ends of the chord. -/
theorem exists_cls_linkedChord {d : Diagram Unit} (hd : IsChordDiagram d) (hc : d.chords.length = 1)
    (he : d.ends = 2) (hv : d.vertices = []) (hl : d.loops.length = 1)
    (hs : d.strands.map (fun s => (s.1, s.2.2)) = [(End.tangle 0, End.tangle 1)]) :
    ∃ i, cls K (linkedChord i) = cls K d := by
  obtain ⟨v, hl'⟩ := List.length_eq_one_iff.1 hl
  obtain ⟨⟨x, w, y⟩, hs1, hxy⟩ := List.map_eq_singleton_iff.1 hs
  obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ hxy
  have hmarks : d.marks = w ++ v := by
    unfold Diagram.marks Diagram.words
    rw [hs1, hl']
    simp
  obtain rfl : d = linked w v := by
    have hcs : d.chords = [()] := eq_of_length_eq_unit (by rw [hc]; rfl)
    have hd' : d = Diagram.mk d.ends d.vertices d.caps d.strands d.loops d.chords := rfl
    rw [hd', he, hv, hd.2.1, hs1, hl', hcs]
    rfl
  have hp : (w ++ v).Perm [Mark.over 0, Mark.under 0] := by
    have h := hd.1.2
    have hnw : (w ++ v).filter (fun z => z ≠ Mark.wen) = w ++ v :=
      List.filter_eq_self.2 fun z hz => decide_eq_true fun h => hd.2.2.1 (hmarks ▸ (h ▸ hz))
    rw [hmarks, hnw, hc] at h
    exact h
  have hn : w.length < 3 := by
    have := hp.length_eq
    simp only [List.length_append, List.length_cons, List.length_nil] at this
    omega
  have hw := List.take_left (l₁ := w) (l₂ := v)
  have hv := List.drop_left (l₁ := w) (l₂ := v)
  rcases List.mem_cons.1 (List.mem_permutations'.2 hp) with h | h
  · have key : ∀ n : Fin 3, ∃ i, linkedChord i =
        linked ([Mark.over 0, Mark.under 0].take n) ([Mark.over 0, Mark.under 0].drop n) := by
      decide
    obtain ⟨i, hi⟩ := key ⟨w.length, hn⟩
    refine ⟨i, ?_⟩
    rw [hi, ← h, hw, hv]
  · have h : w ++ v = [Mark.under 0, Mark.over 0] := by simpa using h
    have key : ∀ n : Fin 3, ∃ i,
        linked ([Mark.under 0, Mark.over 0].take n) ([Mark.under 0, Mark.over 0].drop n) =
          (linkedChord i).swapMarks (Mark.over 0) (Mark.under 0) := by decide
    obtain ⟨i, hi⟩ := key ⟨w.length, hn⟩
    rw [← h, hw, hv] at hi
    exact ⟨i, (respects_cls K).rewrite _ _ trivial (linkedChord_spec i).1 hd
      (Or.inr (Or.inr ⟨0, hi⟩))⟩

/-- The three chords on the strand with a closed component beside it are independent. -/
theorem linearIndependent_linkedChord : LinearIndependent K fun i => cls K (linkedChord i) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg n
  let T : Diag → K := fun e => if e.1.vertices = [] ∧ e.1.chords.length = 1 ∧
    e.1.loops.flatten.length = n.val then 1 else 0
  let φ : Classes K →ₗ[K] K := (WFoamB.ChordRel K).liftQ (Finsupp.linearCombination K T)
    fun r hr => LinearMap.mem_ker.2 ((respects_loopEnds K n.val).map_eq_zero _ (fun _ => rfl) hr)
  have hφ : ∀ i, φ (cls K (linkedChord i)) = if i = n then 1 else 0 := fun i => by
    rw [show linkedChord i = (⟨_, (linkedChord_spec i).1⟩ : Diag).1 from rfl, cls_val]
    show Finsupp.linearCombination K T (Finsupp.single _ 1) = _
    rw [Finsupp.linearCombination_single, one_smul]
    obtain ⟨-, h1, h2, h3⟩ := linkedChord_spec i
    simp only [T, h1, h2, h3, true_and, Fin.ext_iff]
  have h := congrArg φ hg
  simpa [hφ] using h

end WFoamB.ChordRel
