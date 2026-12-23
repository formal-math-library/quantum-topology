import Canon.Lemmas.WFoam.ArrowOneChord
import Canon.Lemmas.WFoam.Eval.MoveR4Frames
import Canon.Lemmas.WFoam.ReverseAll
import Canon.Lemmas.WFoam.Symbol.WenPairs
import Canon.Lemmas.WFoam.UnwenMoves

/-!
# The relations of w-tangled foams and the reversal of all edges

Reversing every edge and every closed component of a foam diagram (`WFoamB.Diagram.reverseAll`)
commutes with the operations on marks and chords, and carries the relations of w-tangled foams to
relations (`WFoamB.WRel.reverseAll`).
-/

namespace WFoamB

open WFoamB.Diagram

namespace Diagram

/-- The words of the reversed diagram are the reversed words. -/
theorem words_reverseAll (d : Diagram Bool) : d.reverseAll.words = d.words.map List.reverse := by
  unfold words
  rw [strands_reverseAll, loops_reverseAll, List.map_append, List.map_map, List.map_map]
  rfl

/-- The reversed diagram has the same marks. -/
theorem mem_marks_reverseAll {d : Diagram Bool} {x : Mark} :
    x ∈ d.reverseAll.marks ↔ x ∈ d.marks :=
  (marks_reverseAll_perm d).mem_iff

/-- In the reversed diagram two marks are consecutive in the other order. -/
theorem before_reverseAll {d : Diagram Bool} {x y : Mark} :
    Before x y d.reverseAll ↔ Before y x d := by
  unfold Before
  rw [words_reverseAll]
  constructor
  · rintro ⟨w, hw, h⟩
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hw
    exact ⟨u, hu, by simpa using List.reverse_infix.2 h⟩
  · rintro ⟨u, hu, h⟩
    exact ⟨u.reverse, List.mem_map_of_mem hu, by simpa using List.reverse_infix.2 h⟩

/-- Reversing everything keeps consecutive marks consecutive. -/
theorem adjacent_reverseAll {d : Diagram Bool} {x y : Mark} :
    Adjacent x y d.reverseAll ↔ Adjacent x y d := by
  unfold Adjacent
  rw [before_reverseAll, before_reverseAll, or_comm]

/-- Reversing everything keeps the mark that is nearest to an end. -/
theorem nextTo_reverseAll {d : Diagram Bool} {x : Mark} {ε : End} :
    NextTo x ε d.reverseAll ↔ NextTo x ε d := by
  unfold NextTo
  rw [strands_reverseAll]
  constructor
  · rintro ⟨s, hs, h⟩
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hs
    refine ⟨t, ht, ?_⟩
    simpa [revStrand, or_comm] using h
  · rintro ⟨t, ht, h⟩
    refine ⟨revStrand t, List.mem_map_of_mem ht, ?_⟩
    simpa [revStrand, or_comm] using h

/-- Reversing everything commutes with a map of the marks. -/
theorem reverseAll_mapMarks (f : Mark → Mark) (d : Diagram Bool) :
    (d.mapMarks f).reverseAll = d.reverseAll.mapMarks f := by
  refine ext_of rfl rfl rfl ?_ ?_ rfl
  · change ((d.strands.map fun s => (s.1, s.2.1.map f, s.2.2)).map revStrand) =
      (d.strands.map revStrand).map fun s => (s.1, s.2.1.map f, s.2.2)
    rw [List.map_map, List.map_map]
    refine List.map_congr_left fun s _ => ?_
    simp [revStrand]
  · change (d.loops.map fun w => w.map f).map List.reverse =
      (d.loops.map List.reverse).map fun w => w.map f
    rw [List.map_map, List.map_map]
    exact List.map_congr_left fun w _ => by simp

/-- Reversing everything commutes with the exchange of two marks. -/
theorem reverseAll_swapMarks (x y : Mark) (d : Diagram Bool) :
    (d.swapMarks x y).reverseAll = d.reverseAll.swapMarks x y :=
  reverseAll_mapMarks _ d

/-- Replacing every mark by a word and reversing everything is reversing everything and
replacing every mark by the reversed word. -/
theorem reverseAll_bindMarks (f : Mark → List Mark) (d : Diagram Bool) :
    (d.bindMarks f).reverseAll = d.reverseAll.bindMarks fun x => (f x).reverse := by
  refine ext_of rfl rfl rfl ?_ ?_ rfl
  · change ((d.strands.map fun s => (s.1, s.2.1.flatMap f, s.2.2)).map revStrand) =
      (d.strands.map revStrand).map fun s => (s.1, s.2.1.flatMap fun x => (f x).reverse, s.2.2)
    rw [List.map_map, List.map_map]
    refine List.map_congr_left fun s _ => ?_
    simp [revStrand, List.reverse_flatMap, Function.comp_def]
  · change (d.loops.map fun w => w.flatMap f).map List.reverse =
      (d.loops.map List.reverse).map fun w => w.flatMap fun x => (f x).reverse
    rw [List.map_map, List.map_map]
    exact List.map_congr_left fun w _ => by simp [List.reverse_flatMap, Function.comp_def]

/-- Reversing everything commutes with the choice of the chords. -/
theorem reverseAll_setChords (cs : List Bool) (d : Diagram Bool) :
    (d.setChords cs).reverseAll = d.reverseAll.setChords cs :=
  rfl

/-- Reversing everything commutes with the choice of the vertices. -/
theorem reverseAll_setVertices (vs : List Bool) (d : Diagram Bool) :
    (d.setVertices vs).reverseAll = d.reverseAll.setVertices vs :=
  rfl

/-- Reversing everything commutes with the choice of the number of tangle ends. -/
theorem reverseAll_setEnds (n : ℕ) (d : Diagram Bool) :
    (d.setEnds n).reverseAll = d.reverseAll.setEnds n :=
  rfl

/-- Reversing everything commutes with a change of the ends. -/
theorem reverseAll_mapEnds (f : End → End) (d : Diagram Bool) :
    (d.mapEnds f).reverseAll = d.reverseAll.mapEnds f := by
  refine ext_of rfl rfl rfl ?_ rfl rfl
  change ((d.strands.map fun s => (f s.1, s.2.1, f s.2.2)).map revStrand) =
    (d.strands.map revStrand).map fun s => (f s.1, s.2.1, f s.2.2)
  rw [List.map_map, List.map_map]
  rfl

/-- Reversing everything commutes with the removal of the chords without marks. -/
theorem reverseAll_compact (d : Diagram Bool) : d.compact.reverseAll = d.reverseAll.compact := by
  have hu : ((List.range d.chords.length).filter fun c =>
      decide (Mark.over c ∉ d.reverseAll.marks ∧ Mark.under c ∉ d.reverseAll.marks)) =
      (List.range d.chords.length).filter fun c =>
        decide (Mark.over c ∉ d.marks ∧ Mark.under c ∉ d.marks) :=
    List.filter_congr fun c _ => decide_eq_decide.2 (by
      rw [mem_marks_reverseAll, mem_marks_reverseAll])
  have hc : d.reverseAll.chords = d.chords := rfl
  unfold compact
  simp only [hc, hu]
  rw [reverseAll_setChords, reverseAll_mapMarks]

/-- Changing the words and reversing everything is reversing everything and changing the
words by the map that reads them backwards. -/
theorem reverseAll_mapWords {f g : List Mark → List Mark} {d : Diagram Bool}
    (h : ∀ w ∈ d.words, (f w).reverse = g w.reverse) :
    (d.mapWords f).reverseAll = d.reverseAll.mapWords g := by
  refine ext_of rfl rfl rfl ?_ ?_ rfl
  · change (d.strands.map fun s => (s.1, f s.2.1, s.2.2)).map revStrand =
      (d.strands.map revStrand).map fun s => (s.1, g s.2.1, s.2.2)
    rw [List.map_map, List.map_map]
    refine List.map_congr_left fun s hs => ?_
    have := h s.2.1 (List.mem_append_left _ (List.mem_map.2 ⟨s, hs, rfl⟩))
    simp [revStrand, this]
  · change (d.loops.map f).map List.reverse = (d.loops.map List.reverse).map g
    rw [List.map_map, List.map_map]
    exact List.map_congr_left fun w hw => h w (List.mem_append_right _ hw)

/-- Reversing everything commutes with the removal of chords. -/
theorem reverseAll_removeChords (cs : List ℕ) (d : Diagram Bool) :
    (d.removeChords cs).reverseAll = d.reverseAll.removeChords cs := by
  unfold removeChords
  rw [reverseAll_compact]
  exact congrArg compact (reverseAll_mapWords fun w _ => by rw [List.filter_reverse])

/-- Reversing everything commutes with the exchange of the numbers of two chords. -/
theorem reverseAll_swapChords (a b : ℕ) (d : Diagram Bool) :
    (d.swapChords a b).reverseAll = d.reverseAll.swapChords a b := by
  unfold swapChords
  rw [reverseAll_setChords, reverseAll_mapMarks]
  rfl

/-- Reversing everything commutes with the change of the sign of a crossing. -/
theorem reverseAll_modifyChord (f : Bool → Bool) (c : ℕ) (d : Diagram Bool) :
    (d.modifyChord f c).reverseAll = d.reverseAll.modifyChord f c :=
  rfl

/-- Reversing everything commutes with putting a mark next to an end at which no edge both
starts and stops. -/
theorem reverseAll_insertAt {d : Diagram Bool} (hne : ∀ s ∈ d.strands, s.1 ≠ s.2.2) (ε : End)
    (x : Mark) : (insertAt ε x d).reverseAll = insertAt ε x d.reverseAll := by
  refine ext_of rfl rfl rfl ?_ rfl rfl
  change (d.strands.map fun s => if s.1 = ε then (s.1, x :: s.2.1, s.2.2)
      else if s.2.2 = ε then (s.1, s.2.1 ++ [x], s.2.2) else s).map revStrand =
    (d.strands.map revStrand).map fun s => if s.1 = ε then (s.1, x :: s.2.1, s.2.2)
      else if s.2.2 = ε then (s.1, s.2.1 ++ [x], s.2.2) else s
  rw [List.map_map, List.map_map]
  refine List.map_congr_left fun s hs => ?_
  have := hne s hs
  by_cases h1 : s.1 = ε
  · have h2 : s.2.2 ≠ ε := fun h2 => this (h1.trans h2.symm)
    simp [revStrand, h1, h2]
  · by_cases h2 : s.2.2 = ε
    · simp [revStrand, h1, h2]
    · simp [revStrand, h1, h2]

/-- Reversing everything commutes with the removal of the mark next to an end at which no edge
both starts and stops. -/
theorem reverseAll_dropAt {d : Diagram Bool} (hne : ∀ s ∈ d.strands, s.1 ≠ s.2.2) (ε : End) :
    (dropAt ε d).reverseAll = dropAt ε d.reverseAll := by
  refine ext_of rfl rfl rfl ?_ rfl rfl
  change (d.strands.map fun s => if s.1 = ε then (s.1, s.2.1.tail, s.2.2)
      else if s.2.2 = ε then (s.1, s.2.1.dropLast, s.2.2) else s).map revStrand =
    (d.strands.map revStrand).map fun s => if s.1 = ε then (s.1, s.2.1.tail, s.2.2)
      else if s.2.2 = ε then (s.1, s.2.1.dropLast, s.2.2) else s
  rw [List.map_map, List.map_map]
  refine List.map_congr_left fun s hs => ?_
  have := hne s hs
  by_cases h1 : s.1 = ε
  · have h2 : s.2.2 ≠ ε := fun h2 => this (h1.trans h2.symm)
    simp [revStrand, h1, h2]
  · by_cases h2 : s.2.2 = ε
    · simp [revStrand, h1, h2]
    · simp [revStrand, h1, h2]

end Diagram


/-- Diagrams that are equal as diagrams on a skeleton have equal reverses. -/
theorem Diagram.Same.reverseAll {d d' : Diagram Bool} (h : Same d d') :
    Same d.reverseAll d'.reverseAll := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨h1, h2, h3, h4, ?_, ?_⟩
  · rw [strands_reverseAll, strands_reverseAll]
    exact h5.map _
  · have := h6.map Cycle.reverse
    rw [loops_reverseAll, loops_reverseAll]
    simp only [List.map_map, List.bind_eq_flatMap, List.pure_def, Function.comp_def,
      ← List.map_eq_flatMap] at this ⊢
    exact this

variable {d d' : Diagram Bool}

/-- The edges of a valid diagram start and stop at different ends. -/
theorem Diagram.Valid.ends_ne {σ : Type} {d : Diagram σ} (hd : d.Valid) :
    ∀ s ∈ d.strands, s.1 ≠ s.2.2 :=
  fun _ hs => ends_ne_of_nodup (HasSkeleton.nodup_strandEnds hd.1) hs

/-- In the reversed diagram the legs of the vertices point the other way. -/
theorem isSome_strandFrom_reverseAll (hd : d.HasSkeleton) {v : ℕ} (hv : v < d.vertices.length)
    (l : Leg) : (d.reverseAll.strandFrom (End.leg v l)).isSome =
      !(d.strandFrom (End.leg v l)).isSome := by
  have h := mem_strandEnds_leg hd hv l
  have h1 : End.leg v l ∈ d.starts ∨ End.leg v l ∈ d.stops := by
    rw [← List.count_pos_iff, count_strandEnds] at h
    rw [← List.count_pos_iff, ← List.count_pos_iff]
    omega
  rw [Bool.eq_iff_iff, strandFrom_isSome_iff, starts_reverseAll, Bool.not_eq_true',
    ← Bool.not_eq_true, strandFrom_isSome_iff]
  exact ⟨fun h2 h3 => hd.not_mem_stops h3 h2, h1.resolve_left⟩

/-- The signs of the crossings next to the vertex after a move R4 of the reversed diagram. -/
theorem r4Sign_reverseAll (hd : d.HasSkeleton) {v : ℕ} (hv : v < d.vertices.length) (c : ℕ)
    (l : Leg) : r4Sign v c d.reverseAll l = r4Sign v c d l := by
  unfold r4Sign
  rw [isSome_strandFrom_reverseAll hd hv, isSome_strandFrom_reverseAll hd hv, Bool.not_bne_not]
  rfl

end WFoamB
