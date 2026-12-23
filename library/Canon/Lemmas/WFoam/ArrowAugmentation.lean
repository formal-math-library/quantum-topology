import Canon.WFoam.ArrowDiagram
import Canon.WFoam.ArrowAlgebra
import Canon.Lemmas.WFoam.Diagram
import Canon.Lemmas.WFoam.StrandDiagram

/-!
# The augmentation of arrow diagrams

The linear functional on formal combinations of arrow diagrams that sends a valid diagram
without arrow ends to `1` and every other diagram to `0`. It vanishes on the relations of
arrow diagrams, it is multiplicative for disjoint unions, and the action of wiring diagrams
and the auxiliary operations, taken on valid diagrams, preserve it. Hence the class of a
valid skeleton without arrows is not zero in the space of arrow diagrams. The augmentation
of arrow diagrams on strands, which vanishes on their relations, is compatible with it when
diagrams on strands are placed on a skeleton. Placing diagrams on strands on the edges of a
valid skeleton without arrows sends the relations TC, 4T and RI of diagrams on strands, in
any context, to relations of arrow diagrams on foam skeleta, so it descends to the algebra
of arrow diagrams on strands.
-/

namespace WFoamB

open Diagram

namespace Diagram

variable {σ : Type}

/-- A diagram is bare when it has no chord passages: all its marks are wens. -/
def Bare (d : Diagram σ) : Prop :=
  ∀ x ∈ d.marks, x = Mark.wen

instance (d : Diagram σ) : Decidable d.Bare := by
  unfold Bare
  infer_instance

/-- The marks of a diagram are those of its strands and of its closed components. -/
theorem mem_marks {d : Diagram σ} {x : Mark} :
    x ∈ d.marks ↔ (∃ s ∈ d.strands, x ∈ s.2.1) ∨ ∃ w ∈ d.loops, x ∈ w := by
  simp only [marks, words, List.mem_flatten, List.mem_append, List.mem_map]
  constructor
  · rintro ⟨w, ⟨s, hs, rfl⟩ | hw, hx⟩
    · exact Or.inl ⟨s, hs, hx⟩
    · exact Or.inr ⟨w, hw, hx⟩
  · rintro (⟨s, hs, hx⟩ | ⟨w, hw, hx⟩)
    · exact ⟨s.2.1, Or.inl ⟨s, hs, rfl⟩, hx⟩
    · exact ⟨w, Or.inr hw, hx⟩

/-- A diagram is bare when the words of its strands and closed components hold only wens. -/
theorem bare_iff {d : Diagram σ} :
    d.Bare ↔ (∀ s ∈ d.strands, ∀ x ∈ s.2.1, x = Mark.wen) ∧
      ∀ w ∈ d.loops, ∀ x ∈ w, x = Mark.wen := by
  unfold Bare
  constructor
  · intro h
    exact ⟨fun s hs x hx => h x (mem_marks.2 (Or.inl ⟨s, hs, hx⟩)),
      fun w hw x hx => h x (mem_marks.2 (Or.inr ⟨w, hw, hx⟩))⟩
  · rintro ⟨h1, h2⟩ x hx
    rcases mem_marks.1 hx with ⟨s, hs, hx⟩ | ⟨w, hw, hx⟩
    · exact h1 s hs x hx
    · exact h2 w hw x hx

/-- Two diagrams with the same marks are bare together. -/
theorem bare_congr {τ : Type} {d : Diagram σ} {d' : Diagram τ}
    (h : ∀ x, x ∈ d'.marks ↔ x ∈ d.marks) : d'.Bare ↔ d.Bare :=
  ⟨fun hd x hx => hd x ((h x).2 hx), fun hd x hx => hd x ((h x).1 hx)⟩

/-- Changing the number of tangle ends does not change the marks. -/
theorem marks_setEnds (d : Diagram σ) (n : ℕ) : (d.setEnds n).marks = d.marks :=
  rfl

/-- Changing the types of the vertices does not change the marks. -/
theorem marks_setVertices (d : Diagram σ) (vs : List Bool) :
    (d.setVertices vs).marks = d.marks :=
  rfl

/-- Changing the number of tangle ends keeps a diagram bare or not bare. -/
theorem bare_setEnds (d : Diagram σ) (n : ℕ) : (d.setEnds n).Bare ↔ d.Bare :=
  Iff.rfl

/-- Renaming the ends of the strands does not change the marks. -/
theorem marks_mapEnds (f : End → End) (d : Diagram σ) : (d.mapEnds f).marks = d.marks := by
  simp [marks, words, mapEnds, Function.comp_def]

/-- Renaming the ends of the strands keeps a diagram bare or not bare. -/
theorem bare_mapEnds (f : End → End) (d : Diagram σ) : (d.mapEnds f).Bare ↔ d.Bare := by
  unfold Bare
  rw [marks_mapEnds]

/-- Renumbering the chords keeps a diagram bare or not bare. -/
theorem bare_mapMarks_map (f : ℕ → ℕ) (d : Diagram σ) :
    (d.mapMarks (Mark.map f)).Bare ↔ d.Bare := by
  have hm : ∀ x : Mark, Mark.map f x = Mark.wen ↔ x = Mark.wen := by
    intro x
    rcases x with (c | c) | u
    · exact ⟨fun h => absurd h Sum.inl_ne_inr, fun h => absurd h Sum.inl_ne_inr⟩
    · exact ⟨fun h => absurd h Sum.inl_ne_inr, fun h => absurd h Sum.inl_ne_inr⟩
    · exact ⟨fun _ => rfl, fun _ => rfl⟩
  rw [bare_iff, bare_iff]
  simp only [setStrands, setLoops, ends_mk, vertices_mk, caps_mk, strands_mk, loops_mk, chords_mk,
    mapMarks, List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, hm]

/-- Reversing an edge does not change the set of marks. -/
theorem mem_marks_switch (flip : σ → σ) (ε : End) (d : Diagram σ) (x : Mark) :
    x ∈ (d.switch flip ε).marks ↔ x ∈ d.marks := by
  unfold switch
  cases h : d.strandAt ε with
  | none => exact Iff.rfl
  | some s =>
    have hs : s ∈ d.strands := List.mem_of_find?_eq_some h
    simp only [setStrands, setChords, ends_mk, vertices_mk, caps_mk, strands_mk, loops_mk,
      mem_marks, List.mem_map]
    constructor
    · rintro (⟨t, ⟨t', ht', rfl⟩, hx⟩ | hx)
      · by_cases hts : t' = s
        · rw [if_pos hts] at hx
          exact Or.inl ⟨s, hs, List.mem_reverse.1 hx⟩
        · rw [if_neg hts] at hx
          exact Or.inl ⟨t', ht', hx⟩
      · exact Or.inr hx
    · rintro (⟨t, ht, hx⟩ | hx)
      · refine Or.inl ⟨_, ⟨t, ht, rfl⟩, ?_⟩
        by_cases hts : t = s
        · rw [if_pos hts]
          subst hts
          exact List.mem_reverse.2 hx
        · rw [if_neg hts]
          exact hx
      · exact Or.inr hx

/-- Reversing an edge keeps a diagram bare or not bare. -/
theorem bare_switch (flip : σ → σ) (ε : End) (d : Diagram σ) :
    (d.switch flip ε).Bare ↔ d.Bare :=
  bare_congr (mem_marks_switch flip ε d)

/-- A disjoint union is bare exactly when both diagrams are. -/
theorem bare_juxt (a b : Diagram σ) : (juxt a b).Bare ↔ a.Bare ∧ b.Bare := by
  have hm : ∀ x : Mark, Mark.map (· + a.chords.length) x = Mark.wen ↔ x = Mark.wen := by
    intro x
    rcases x with (c | c) | u
    · exact ⟨fun h => absurd h Sum.inl_ne_inr, fun h => absurd h Sum.inl_ne_inr⟩
    · exact ⟨fun h => absurd h Sum.inl_ne_inr, fun h => absurd h Sum.inl_ne_inr⟩
    · exact ⟨fun _ => rfl, fun _ => rfl⟩
  rw [bare_iff, bare_iff, bare_iff]
  simp only [strands_mk, loops_mk, juxt, List.mem_append, List.mem_map]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨⟨fun s hs => h1 s (Or.inl hs), fun w hw => h2 w (Or.inl hw)⟩,
      fun s hs x hx => ?_, fun w hw x hx => ?_⟩
    · exact (hm x).1 (h1 _ (Or.inr ⟨s, hs, rfl⟩) _ (List.mem_map_of_mem hx))
    · exact (hm x).1 (h2 _ (Or.inr ⟨w, hw, rfl⟩) _ (List.mem_map_of_mem hx))
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    refine ⟨?_, ?_⟩
    · rintro s (hs | ⟨s', hs', rfl⟩) x hx
      · exact h1 s hs x hx
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
        exact (hm y).2 (h3 s' hs' y hy)
    · rintro w (hw | ⟨w', hw', rfl⟩) x hx
      · exact h2 w hw x hx
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
        exact (hm y).2 (h4 w' hw' y hy)

/-- Joining two strands at an end does not change the set of marks. -/
theorem mem_marks_fuse (ε : End) (d : Diagram σ) (z : Mark) :
    z ∈ (fuse ε d).marks ↔ z ∈ d.marks := by
  unfold fuse
  cases hx : d.strandInto ε with
  | none => exact Iff.rfl
  | some x =>
    cases hy : d.strandFrom ε with
    | none => exact Iff.rfl
    | some y =>
      have hxm : x ∈ d.strands := List.mem_of_find?_eq_some hx
      have hym : y ∈ d.strands := List.mem_of_find?_eq_some hy
      by_cases hxy : x = y
      · simp only [setStrands, setLoops, ends_mk, vertices_mk, caps_mk, strands_mk, loops_mk,
          chords_mk, hxy, if_true, mem_marks, List.mem_cons, exists_eq_or_imp]
        constructor
        · rintro (⟨s, hs, hz⟩ | hz | hz)
          · exact Or.inl ⟨s, List.mem_of_mem_erase hs, hz⟩
          · exact Or.inl ⟨y, hym, hz⟩
          · exact Or.inr hz
        · rintro (⟨s, hs, hz⟩ | hz)
          · by_cases hsy : s = y
            · subst hsy
              exact Or.inr (Or.inl hz)
            · exact Or.inl ⟨s, (List.mem_erase_of_ne hsy).2 hs, hz⟩
          · exact Or.inr (Or.inr hz)
      · simp only [setStrands, setLoops, ends_mk, vertices_mk, caps_mk, strands_mk, loops_mk,
          chords_mk, hxy, if_false, mem_marks, List.mem_cons, exists_eq_or_imp, List.mem_append]
        constructor
        · rintro (((hz | hz) | ⟨s, hs, hz⟩) | hz)
          · exact Or.inl ⟨x, hxm, hz⟩
          · exact Or.inl ⟨y, hym, hz⟩
          · exact Or.inl ⟨s, List.mem_of_mem_erase (List.mem_of_mem_erase hs), hz⟩
          · exact Or.inr hz
        · rintro (⟨s, hs, hz⟩ | hz)
          · by_cases hsx : s = x
            · subst hsx
              exact Or.inl (Or.inl (Or.inl hz))
            · by_cases hsy : s = y
              · subst hsy
                exact Or.inl (Or.inl (Or.inr hz))
              · exact Or.inl (Or.inr ⟨s, (List.mem_erase_of_ne hsy).2
                  ((List.mem_erase_of_ne hsx).2 hs), hz⟩)
          · exact Or.inr hz

/-- Gluing two tangle ends does not change the set of marks. -/
theorem mem_marks_contract (i j : ℕ) (d : Diagram σ) (z : Mark) :
    z ∈ (contract i j d).marks ↔ z ∈ d.marks := by
  unfold contract
  split_ifs with h
  · change z ∈ ((fuse (End.tangle i) (d.mapEnds _)).mapEnds _).marks ↔ _
    rw [marks_mapEnds, mem_marks_fuse, marks_mapEnds]
  · exact Iff.rfl

/-- Gluing several pairs of tangle ends does not change the set of marks. -/
theorem mem_marks_contractLast (n m : ℕ) (d : Diagram σ) (z : Mark) :
    z ∈ (contractLast n m d).marks ↔ z ∈ d.marks := by
  induction m generalizing d with
  | zero => exact Iff.rfl
  | succ m ih =>
    change z ∈ (contractLast n m (contract (n + m) (n + 2 * m + 1) d)).marks ↔ _
    rw [ih, mem_marks_contract]

/-- The action of a wiring diagram keeps a diagram bare or not bare. -/
theorem bare_rewire {ins : List (List Bool)} {out : List Bool} (W : WiringDiagram ins out)
    (d : Diagram σ) : (rewire W d).Bare ↔ d.Bare := by
  unfold rewire
  split_ifs with h
  · rw [bare_congr (mem_marks_contractLast _ _ _), bare_juxt]
    refine and_iff_right ?_
    rw [bare_iff]
    constructor
    · intro s hs x hx
      simp only [strands_mk, ofWiring, List.mem_map] at hs
      obtain ⟨p, -, rfl⟩ := hs
      simp at hx
    · intro w hw x hx
      simp only [loops_mk, ofWiring] at hw
      rw [List.eq_of_mem_replicate hw] at hx
      simp at hx
  · exact Iff.rfl

/-- In a valid diagram, the passages of the chord `c` are marks of the diagram. -/
theorem Valid.mem_marks {d : Diagram σ} (h : d.Valid) {c : ℕ} (hc : c < d.chords.length) :
    Mark.over c ∈ d.marks ∧ Mark.under c ∈ d.marks := by
  have h1 : Mark.over c ∈ (List.range d.chords.length).flatMap
      (fun c => [Mark.over c, Mark.under c]) :=
    List.mem_flatMap.2 ⟨c, List.mem_range.2 hc, List.mem_cons_self ..⟩
  have h2 : Mark.under c ∈ (List.range d.chords.length).flatMap
      (fun c => [Mark.over c, Mark.under c]) :=
    List.mem_flatMap.2 ⟨c, List.mem_range.2 hc, List.mem_cons_of_mem _ (List.mem_cons_self ..)⟩
  exact ⟨(List.mem_filter.1 ((h.2.mem_iff).2 h1)).1, (List.mem_filter.1 ((h.2.mem_iff).2 h2)).1⟩

/-- A valid diagram is bare exactly when it has no chords. -/
theorem Valid.bare_iff {d : Diagram σ} (h : d.Valid) : d.Bare ↔ d.chords = [] := by
  constructor
  · intro hb
    by_contra hne
    have hpos : 0 < d.chords.length := List.length_pos_iff.2 hne
    have := hb _ (h.mem_marks hpos).1
    exact Sum.inl_ne_inr this
  · intro hc x hx
    by_contra hxw
    have hmem : x ∈ d.marks.filter (fun x => x ≠ Mark.wen) :=
      List.mem_filter.2 ⟨hx, by simpa using hxw⟩
    have := (h.2.mem_iff).1 hmem
    rw [hc] at this
    simp at this

/-- In a valid diagram every leg of every vertex is an end of a strand. -/
theorem Valid.exists_strand_leg {d : Diagram σ} (h : d.Valid) {v : ℕ}
    (hv : v < d.vertices.length) (l : Fin 3) :
    ∃ s ∈ d.strands, s.1 = End.leg v l ∨ s.2.2 = End.leg v l := by
  have hmem : End.leg v l ∈ d.skeletonEnds := by
    unfold skeletonEnds
    refine List.mem_append_left _ (List.mem_append_right _ ?_)
    refine List.mem_flatMap.2 ⟨v, List.mem_range.2 hv, ?_⟩
    rcases l with ⟨_ | _ | _ | n, hl⟩
    · exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    · exact absurd hl (by omega)
  have hs := (h.1.mem_iff).2 hmem
  unfold strandEnds at hs
  obtain ⟨s, hs, hx⟩ := List.mem_flatMap.1 hs
  refine ⟨s, hs, ?_⟩
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with hx | hx
  · exact Or.inl hx.symm
  · exact Or.inr hx.symm

/-- In a valid diagram every cap is an end of a strand. -/
theorem Valid.exists_strand_cap {d : Diagram σ} (h : d.Valid) {k : ℕ} (hk : k < d.caps) :
    ∃ s ∈ d.strands, s.1 = End.cap k ∨ s.2.2 = End.cap k := by
  have hmem : End.cap k ∈ d.skeletonEnds := by
    unfold skeletonEnds
    exact List.mem_append_right _ (List.mem_map.2 ⟨k, List.mem_range.2 hk, rfl⟩)
  have hs := (h.1.mem_iff).2 hmem
  unfold strandEnds at hs
  obtain ⟨s, hs, hx⟩ := List.mem_flatMap.1 hs
  refine ⟨s, hs, ?_⟩
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with hx | hx
  · exact Or.inl hx.symm
  · exact Or.inr hx.symm

/-- The marks of a diagram in which every mark is replaced by a word. -/
theorem mem_marks_bindMarks (f : Mark → List Mark) (d : Diagram σ) (z : Mark) :
    z ∈ (d.bindMarks f).marks ↔ ∃ y ∈ d.marks, z ∈ f y := by
  rw [mem_marks]
  constructor
  · rintro (⟨s, hs, hz⟩ | ⟨w, hw, hz⟩)
    · obtain ⟨s', hs', rfl⟩ := List.mem_map.1 hs
      obtain ⟨y, hy, hz⟩ := List.mem_flatMap.1 hz
      exact ⟨y, mem_marks.2 (Or.inl ⟨s', hs', hy⟩), hz⟩
    · obtain ⟨w', hw', rfl⟩ := List.mem_map.1 hw
      obtain ⟨y, hy, hz⟩ := List.mem_flatMap.1 hz
      exact ⟨y, mem_marks.2 (Or.inr ⟨w', hw', hy⟩), hz⟩
  · rintro ⟨y, hy, hz⟩
    rcases mem_marks.1 hy with ⟨s, hs, hy⟩ | ⟨w, hw, hy⟩
    · exact Or.inl ⟨_, List.mem_map.2 ⟨s, hs, rfl⟩, List.mem_flatMap.2 ⟨y, hy, hz⟩⟩
    · exact Or.inr ⟨_, List.mem_map.2 ⟨w, hw, rfl⟩, List.mem_flatMap.2 ⟨y, hy, hz⟩⟩

/-- A mark put on an edge at an end of a strand is a mark of the diagram. -/
theorem mem_marks_insertAt {ε : End} {x : Mark} {d : Diagram σ}
    (h : ∃ s ∈ d.strands, s.1 = ε ∨ s.2.2 = ε) : x ∈ (insertAt ε x d).marks := by
  obtain ⟨s, hs, hε⟩ := h
  refine mem_marks.2 (Or.inl ?_)
  by_cases h1 : s.1 = ε
  · refine ⟨_, List.mem_map.2 ⟨s, hs, rfl⟩, ?_⟩
    rw [if_pos h1]
    exact List.mem_cons_self ..
  · have h2 : s.2.2 = ε := hε.resolve_left h1
    refine ⟨_, List.mem_map.2 ⟨s, hs, rfl⟩, ?_⟩
    rw [if_neg h1, if_pos h2]
    exact List.mem_append_right _ (List.mem_cons_self ..)

/-- The marks of a diagram, one of whose strands is singled out. -/
theorem mem_marks_erase {d : Diagram σ} {s : Strand} (hs : s ∈ d.strands) (z : Mark) :
    z ∈ d.marks ↔ z ∈ s.2.1 ∨ z ∈ (d.setStrands (d.strands.erase s)).marks := by
  simp only [setStrands, strands_mk, loops_mk, mem_marks]
  constructor
  · rintro (⟨t, ht, hz⟩ | hz)
    · by_cases hts : t = s
      · subst hts
        exact Or.inl hz
      · exact Or.inr (Or.inl ⟨t, (List.mem_erase_of_ne hts).2 ht, hz⟩)
    · exact Or.inr (Or.inr hz)
  · rintro (hz | ⟨t, ht, hz⟩ | hz)
    · exact Or.inl ⟨s, hs, hz⟩
    · exact Or.inl ⟨t, List.mem_of_mem_erase ht, hz⟩
    · exact Or.inr hz

/-- The marks of an unzipped edge between two vertices: those of the two new edges and
those of the other edges. -/
theorem mem_marks_edgeUnzipWith {d : Diagram σ} {s : Strand} {v v' : ℕ} (wi wo : List Mark)
    (h : d.strandFrom (End.leg v 0) = some s) (z : Mark) :
    z ∈ (edgeUnzipWith v v' wi wo d).marks ↔
      z ∈ wi ∨ z ∈ wo ∨ z ∈ (d.setStrands (d.strands.erase s)).marks := by
  unfold edgeUnzipWith
  rw [h]
  dsimp only
  rw [marks_setVertices, marks_mapEnds, mem_marks_fuse, mem_marks_fuse, mem_marks_fuse,
    mem_marks_fuse]
  simp only [setStrands, strands_mk, loops_mk, mem_marks, List.mem_cons, exists_eq_or_imp]
  constructor
  · rintro ((hz | hz | hz) | hz)
    · exact Or.inl hz
    · exact Or.inr (Or.inl hz)
    · exact Or.inr (Or.inr (Or.inl hz))
    · exact Or.inr (Or.inr (Or.inr hz))
  · rintro (hz | hz | hz | hz)
    · exact Or.inl (Or.inl hz)
    · exact Or.inl (Or.inr (Or.inl hz))
    · exact Or.inl (Or.inr (Or.inr hz))
    · exact Or.inr hz

/-- The marks of an unzipped capped edge: those of the two new edges and those of the other
edges. -/
theorem mem_marks_discUnzipWith {d : Diagram σ} {s : Strand} {v c : ℕ} (wi wo : List Mark)
    (h : d.strandFrom (End.leg v 0) = some s) (z : Mark) :
    z ∈ (discUnzipWith v c wi wo d).marks ↔
      z ∈ wi ∨ z ∈ wo ∨ z ∈ (d.setStrands (d.strands.erase s)).marks := by
  unfold discUnzipWith
  rw [h]
  dsimp only
  rw [marks_setVertices, marks_mapEnds, mem_marks_fuse, mem_marks_fuse]
  simp only [setStrands, strands_mk, loops_mk, mem_marks, List.mem_cons, exists_eq_or_imp]
  constructor
  · rintro ((hz | hz | hz) | hz)
    · exact Or.inl hz
    · exact Or.inr (Or.inl hz)
    · exact Or.inr (Or.inr (Or.inl hz))
    · exact Or.inr (Or.inr (Or.inr hz))
  · rintro (hz | hz | hz | hz)
    · exact Or.inl (Or.inl hz)
    · exact Or.inl (Or.inr (Or.inl hz))
    · exact Or.inl (Or.inr (Or.inr hz))
    · exact Or.inr hz

/-- Removing no chord keeps a diagram bare or not bare. -/
theorem bare_removeChords_nil (d : Diagram σ) : (removeChords [] d).Bare ↔ d.Bare := by
  unfold removeChords compact
  change (mapMarks (Mark.map _) _).Bare ↔ _
  rw [bare_mapMarks_map, bare_iff, bare_iff]
  simp

/-- Removing no chord from a diagram without chord passages and without chords gives it back. -/
theorem removeChords_nil_of_bare {d : Diagram σ} (hb : d.Bare) (h0 : d.chords = []) :
    removeChords [] d = d := by
  obtain ⟨hs, hl⟩ := bare_iff.1 hb
  have hm : ∀ (f : ℕ → ℕ) (w : List Mark), (∀ x ∈ w, x = Mark.wen) →
      w.map (Mark.map f) = w := by
    intro f w hw
    conv_rhs => rw [← List.map_id w]
    exact List.map_congr_left fun x hx => by rw [hw x hx]; rfl
  have h1 : ∀ f : ℕ → ℕ,
      d.strands.map (fun s => (s.1, s.2.1.map (Mark.map f), s.2.2)) = d.strands := by
    intro f
    conv_rhs => rw [← List.map_id d.strands]
    exact List.map_congr_left fun s hs' => by rw [hm f _ (hs s hs')]; rfl
  have h2 : ∀ f : ℕ → ℕ, d.loops.map (fun w => w.map (Mark.map f)) = d.loops := by
    intro f
    conv_rhs => rw [← List.map_id d.loops]
    exact List.map_congr_left fun w hw => by rw [hm f _ (hl w hw)]; rfl
  have h3 : removeChords [] d = compact d := by
    unfold removeChords
    simp
  have h4 : compact d = mk d.ends d.vertices d.caps d.strands d.loops [] := by
    unfold compact mapMarks
    simp [h0, h1, h2]
  rw [h3, h4, ← h0, mk_eta]

/-- Deleting a long strand that carries only wens keeps a diagram bare or not bare. -/
theorem bare_delete {d : Diagram σ} {ε : End} {i j : ℕ} {w : List Mark}
    (h : d.strandAt ε = some (End.tangle i, w, End.tangle j)) (hw : ∀ x ∈ w, x = Mark.wen) :
    (d.delete ε).Bare ↔ d.Bare := by
  have hs : (End.tangle i, w, End.tangle j) ∈ d.strands := List.mem_of_find?_eq_some h
  have hnil : w.filterMap Mark.chord = [] := by
    rw [List.filterMap_eq_nil_iff]
    intro x hx
    rw [hw x hx]
    rfl
  unfold Diagram.delete
  rw [h]
  dsimp only
  split_ifs
  · rw [hnil, bare_setEnds, bare_mapEnds, bare_removeChords_nil]
    constructor
    · intro hb x hx
      rcases (mem_marks_erase hs x).1 hx with hx | hx
      · exact hw x hx
      · exact hb x hx
    · intro hb x hx
      exact hb x ((mem_marks_erase hs x).2 (Or.inr hx))
  · exact Iff.rfl

/-- Exchanging two neighbouring letters permutes a word. -/
theorem swapAdj_perm (x y : Mark) (w : List Mark) : (swapAdj x y w).Perm w := by
  induction w with
  | nil => exact List.Perm.refl _
  | cons a t ih =>
    cases t with
    | nil => exact List.Perm.refl _
    | cons b t =>
      unfold swapAdj
      split_ifs with h
      · exact List.Perm.swap a b t
      · exact List.Perm.cons a ih

end Diagram

namespace ArrowOp

/-- Every mark of a word goes to one of the two copies, and nothing else does. -/
theorem mem_of_mem_splitWord {w : List Mark} {p : List Mark × List Mark}
    (hp : p ∈ splitWord w) (x : Mark) : x ∈ p.1 ∨ x ∈ p.2 ↔ x ∈ w := by
  induction w generalizing p with
  | nil =>
    simp only [splitWord, List.mem_singleton] at hp
    subst hp
    simp
  | cons a t ih =>
    unfold splitWord at hp
    split_ifs at hp with ha
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
      have := ih hq
      simp only [List.mem_cons]
      constructor
      · rintro ((h | h) | (h | h))
        · exact Or.inl h
        · exact Or.inr (this.1 (Or.inl h))
        · exact Or.inl h
        · exact Or.inr (this.1 (Or.inr h))
      · rintro (h | h)
        · exact Or.inl (Or.inl h)
        · rcases this.2 h with h | h
          · exact Or.inl (Or.inr h)
          · exact Or.inr (Or.inr h)
    · obtain ⟨q, hq, hp⟩ := List.mem_flatMap.1 hp
      have := ih hq
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
      rcases hp with rfl | rfl
      · simp only [List.mem_cons]
        constructor
        · rintro ((h | h) | h)
          · exact Or.inl h
          · exact Or.inr (this.1 (Or.inl h))
          · exact Or.inr (this.1 (Or.inr h))
        · rintro (h | h)
          · exact Or.inl (Or.inl h)
          · rcases this.2 h with h | h
            · exact Or.inl (Or.inr h)
            · exact Or.inr h
      · simp only [List.mem_cons]
        constructor
        · rintro (h | (h | h))
          · exact Or.inr (this.1 (Or.inl h))
          · exact Or.inl h
          · exact Or.inr (this.1 (Or.inr h))
        · rintro (h | h)
          · exact Or.inr (Or.inl h)
          · rcases this.2 h with h | h
            · exact Or.inl h
            · exact Or.inr (Or.inr h)

/-- A word of wens is distributed in one way only: it goes to both copies. -/
theorem splitWord_of_wens {w : List Mark} (hw : ∀ x ∈ w, x = Mark.wen) :
    splitWord w = [(w, w)] := by
  induction w with
  | nil => rfl
  | cons a t ih =>
    unfold splitWord
    rw [if_pos (hw a (List.mem_cons_self ..)), ih fun x hx => hw x (List.mem_cons_of_mem _ hx)]
    rfl

/-- A signed list of arrow diagrams has the augmentation of the diagram `d`: each of its
diagrams is bare exactly when `d` is, and when `d` is bare the list is a single diagram with
the sign `1`. -/
def Aug (ts : List (ℤ × Diagram Unit)) (d : Diagram Unit) : Prop :=
  (∀ t ∈ ts, (t.2.Bare ↔ d.Bare)) ∧ (d.Bare → ∃ d', ts = [(1, d')])

/-- A diagram, with the sign `1`, has its own augmentation. -/
theorem aug_self (d : Diagram Unit) : Aug [(1, d)] d :=
  ⟨fun t ht => by rw [List.mem_singleton.1 ht], fun _ => ⟨d, rfl⟩⟩

/-- In a bare diagram every strand carries only wens. -/
theorem wens_of_bare {d : Diagram Unit} (h : d.Bare) {s : Strand} (hs : s ∈ d.strands) :
    ∀ x ∈ s.2.1, x = Mark.wen :=
  fun x hx => h x (mem_marks.2 (Or.inl ⟨s, hs, hx⟩))

/-- The orientation switch preserves the augmentation. -/
theorem aug_switch (ε : End) (d : Diagram Unit) : Aug (switch ε d) d := by
  unfold switch
  cases h : d.strandAt ε with
  | none => exact aug_self d
  | some s =>
    refine ⟨fun t ht => ?_, fun hb => ⟨d.switch id ε, ?_⟩⟩
    · rw [List.mem_singleton.1 ht]
      exact bare_switch id ε d
    · have hs : s ∈ d.strands := List.mem_of_find?_eq_some h
      have hc : wenCount s.2.1 = s.2.1.length :=
        List.count_eq_length.2 fun x hx => (wens_of_bare hb hs x hx).symm
      change [((-1 : ℤ) ^ (s.2.1.length - wenCount s.2.1), d.switch id ε)] = _
      rw [hc, Nat.sub_self, pow_zero]

/-- Wenjugation preserves the augmentation. -/
theorem aug_wenjugate (d : Diagram Unit) : Aug (wenjugate d) d := by
  refine ⟨fun t ht => ?_, fun hb => ⟨d.setVertices (d.vertices.map not), ?_⟩⟩
  · rw [List.mem_singleton.1 ht]
    exact Iff.rfl
  · have hc : d.marks.countP isTail = 0 := by
      rw [List.countP_eq_zero]
      intro x hx
      rw [hb x hx]
      exact Bool.false_ne_true
    change [((-1 : ℤ) ^ d.marks.countP isTail, _)] = _
    rw [hc, pow_zero]

/-- The deletion of a long strand preserves the augmentation. -/
theorem aug_delete (ε : End) (d : Diagram Unit) : Aug (delete ε d) d := by
  unfold delete
  split
  · next i w j h =>
    have hs : (End.tangle i, w, End.tangle j) ∈ d.strands := List.mem_of_find?_eq_some h
    split_ifs with hw
    · have hw' : ∀ x ∈ w, x = Mark.wen := fun x hx =>
        ((List.count_eq_length.1 hw.symm) x hx).symm
      refine ⟨fun t ht => ?_, fun _ => ⟨_, rfl⟩⟩
      rw [List.mem_singleton.1 ht]
      exact bare_delete h hw'
    · refine ⟨fun t ht => absurd ht List.not_mem_nil, fun hb => absurd ?_ hw⟩
      exact (List.count_eq_length.2 fun x hx => (wens_of_bare hb hs x hx).symm).symm
  · exact aug_self d

/-- The unzip of the edge that starts at the stem of a vertex preserves the augmentation. -/
theorem aug_unzipFrom (v : ℕ) (d : Diagram Unit) : Aug (unzipFrom v d) d := by
  unfold unzipFrom
  cases h : d.strandFrom (End.leg v 0) with
  | none => exact aug_self d
  | some s =>
    have hs : s ∈ d.strands := List.mem_of_find?_eq_some h
    have hmarks : ∀ (e : Diagram Unit) (p : List Mark × List Mark), p ∈ splitWord s.2.1 →
        (∀ z, z ∈ e.marks ↔ z ∈ p.1 ∨ z ∈ p.2 ∨
          z ∈ (d.setStrands (d.strands.erase s)).marks) →
        (e.Bare ↔ d.Bare) := by
      intro e p hp he
      refine bare_congr fun z => ?_
      rw [he z, mem_marks_erase hs z, ← mem_of_mem_splitWord hp z, or_assoc]
    simp only
    split
    · next v' l =>
      split_ifs with hc
      · refine ⟨fun t ht => ?_, fun hb => ?_⟩
        · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ht
          exact hmarks _ p hp (mem_marks_edgeUnzipWith p.1 p.2 h)
        · rw [splitWord_of_wens (wens_of_bare hb hs)]
          exact ⟨_, rfl⟩
      · exact aug_self d
    · next c =>
      split_ifs with hc
      · refine ⟨fun t ht => ?_, fun hb => ?_⟩
        · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ht
          exact hmarks _ p hp (mem_marks_discUnzipWith p.1 p.2 h)
        · rw [splitWord_of_wens (wens_of_bare hb hs)]
          exact ⟨_, rfl⟩
      · exact aug_self d
    · exact aug_self d

/-- Applying to every diagram of a list a map that keeps diagrams bare or not bare preserves
the augmentation. -/
theorem Aug.map {ts : List (ℤ × Diagram Unit)} {e d : Diagram Unit} (h : Aug ts e)
    (hed : e.Bare ↔ d.Bare) (g : Diagram Unit → Diagram Unit)
    (hg : ∀ a, (g a).Bare ↔ a.Bare) :
    Aug (ts.map fun t => (t.1, g t.2)) d := by
  refine ⟨fun t ht => ?_, fun hb => ?_⟩
  · obtain ⟨t', ht', rfl⟩ := List.mem_map.1 ht
    exact (hg _).trans ((h.1 t' ht').trans hed)
  · obtain ⟨d', hd'⟩ := h.2 (hed.2 hb)
    rw [hd']
    exact ⟨g d', rfl⟩

/-- The unzip preserves the augmentation. -/
theorem aug_unzip (ε : End) (d : Diagram Unit) : Aug (unzip ε d) d := by
  unfold unzip
  split
  · next v l =>
    split_ifs with hl
    · split
      · exact aug_unzipFrom v d
      · split_ifs
        · exact aug_unzipFrom _ d
        · exact aug_self d
      · split_ifs
        · refine Aug.map (aug_unzipFrom v _) ?_
            (fun a => Diagram.switch id _ (Diagram.switch id _ a)) fun a => ?_
          · rw [bare_switch, bare_switch, bare_switch]
          · rw [bare_switch, bare_switch]
        · exact aug_self d
      · exact aug_self d
    · exact aug_self d
  · exact aug_self d

/-- Every auxiliary operation preserves the augmentation. -/
theorem aug_aux (i : (End ⊕ End ⊕ End) ⊕ Unit) (d : Diagram Unit) : Aug (aux i d) d := by
  rcases i with (ε | ε | ε) | u
  · exact aug_switch ε d
  · exact aug_unzip ε d
  · exact aug_delete ε d
  · exact aug_wenjugate d

end ArrowOp

namespace ArrowRel

/-- A diagram in which a mark has been moved next to a mark of the diagram that is not a wen
is not bare. -/
theorem reattach_not_bare {d : Diagram Unit} {m m' : Mark} (b : Bool) (hm' : m' ∈ d.marks)
    (hw : m' ≠ Mark.wen) (hne : m' ≠ m) : ¬(reattach d m m' b).Bare := by
  intro hb
  refine hw (hb m' ((mem_marks_bindMarks _ d m').2 ⟨m', hm', ?_⟩))
  rw [if_neg hne, if_pos rfl]
  cases b <;> simp

/-- The diagrams obtained by a wen move have the same chords. -/
theorem chords_of_mem_wenMoves {d d' : Diagram Unit} (h : d' ∈ wenMoves d) :
    d'.chords = d.chords := by
  unfold wenMoves at h
  simp only [setVertices, List.mem_append, List.mem_map, List.mem_singleton,
    List.mem_filterMap] at h
  rcases h with ((⟨c, -, rfl⟩ | rfl) | ⟨k, -, hk⟩) | ⟨v, -, hv⟩
  · rfl
  · rfl
  · split_ifs at hk
    cases hk
    rfl
  · split_ifs at hv
    cases hv
    rfl

/-- The two diagrams of an FR relation for a tail are not bare. -/
theorem not_bare_of_mem_wenTailMoves {d d' : Diagram Unit} (h : d' ∈ wenTailMoves d) :
    ¬d.Bare ∧ ¬d'.Bare := by
  unfold wenTailMoves at h
  obtain ⟨c, -, hc⟩ := List.mem_filterMap.1 h
  split_ifs at hc with hb
  cases hc
  obtain ⟨w, hw, hsub⟩ := hb
  have hcw : Mark.over c ∈ w := hsub.subset (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have hw' : w ∈ d.strands.map (fun s => s.2.1) ∨ w ∈ d.loops := List.mem_append.1 hw
  constructor
  · intro hbare
    refine absurd (hbare (Mark.over c) ?_) Sum.inl_ne_inr
    rcases hw' with hw' | hw'
    · obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hw'
      exact mem_marks.2 (Or.inl ⟨s, hs, hcw⟩)
    · exact mem_marks.2 (Or.inr ⟨w, hw', hcw⟩)
  · intro hbare
    refine absurd (hbare (Mark.over c) ?_) Sum.inl_ne_inr
    have hcw' : Mark.over c ∈ swapAdj Mark.wen (Mark.over c) w :=
      (swapAdj_perm _ _ w).mem_iff.2 hcw
    rcases hw' with hw' | hw'
    · obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hw'
      exact mem_marks.2 (Or.inl ⟨_, List.mem_map.2 ⟨s, hs, rfl⟩, hcw'⟩)
    · exact mem_marks.2 (Or.inr ⟨_, List.mem_map.2 ⟨w, hw', rfl⟩, hcw'⟩)

end ArrowRel

namespace ArrowSpace

variable (K : Type*) [Field K]

/-- The augmentation of formal combinations of arrow diagrams: the linear functional that
sends a valid diagram without arrow ends to `1` and every other diagram to `0`. -/
noncomputable def augmentation : (Diagram Unit →₀ K) →ₗ[K] K :=
  Finsupp.linearCombination K fun d => if d.Valid ∧ d.Bare then (1 : K) else 0

/-- The augmentation of a multiple of a diagram. -/
theorem augmentation_single (d : Diagram Unit) (c : K) :
    augmentation K (Finsupp.single d c) = if d.Valid ∧ d.Bare then c else 0 := by
  unfold augmentation
  rw [Finsupp.linearCombination_single]
  split_ifs <;> simp

/-- The augmentation of a combination with integer coefficients. -/
theorem augmentation_formalSum (ts : List (ℤ × Diagram Unit)) :
    augmentation K (ArrowRel.formalSum K ts) =
      (ts.map fun t => if t.2.Valid ∧ t.2.Bare then (t.1 : K) else 0).sum := by
  induction ts with
  | nil => simp [ArrowRel.formalSum]
  | cons t ts ih =>
    have h1 : ArrowRel.formalSum K (t :: ts) =
        Finsupp.single t.2 (t.1 : K) + ArrowRel.formalSum K ts := by
      simp [ArrowRel.formalSum]
    rw [h1, map_add, ih, augmentation_single, List.map_cons, List.sum_cons]

/-- The augmentation of a combination none of whose diagrams is bare. -/
theorem augmentation_formalSum_eq_zero (ts : List (ℤ × Diagram Unit))
    (h : ∀ t ∈ ts, ¬t.2.Bare) : augmentation K (ArrowRel.formalSum K ts) = 0 := by
  rw [augmentation_formalSum]
  refine List.sum_eq_zero ?_
  intro x hx
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hx
  exact if_neg fun hh => h t ht hh.2

/-- The terms of an operation that preserves the augmentation, kept to valid diagrams, have
the augmentation of the diagram. -/
theorem augmentation_guard (d : Diagram Unit) (ts : List (ℤ × Diagram Unit))
    (h : ArrowOp.Aug ts d) :
    augmentation K (ArrowRel.formalSum K (guard d ts)) =
      augmentation K (Finsupp.single d 1) := by
  unfold guard
  by_cases hv : d.Valid
  · by_cases hall : ∀ t ∈ ts, t.2.Valid
    · rw [if_pos hv, if_pos hall, augmentation_formalSum, augmentation_single]
      by_cases hb : d.Bare
      · obtain ⟨d', rfl⟩ := h.2 hb
        have hb' : d'.Bare := (h.1 (1, d') (List.mem_singleton.2 rfl)).2 hb
        have hv' : d'.Valid := hall (1, d') (List.mem_singleton.2 rfl)
        simp [hv, hb, hv', hb']
      · rw [if_neg fun hh => hb hh.2]
        refine List.sum_eq_zero ?_
        intro y hy
        obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hy
        exact if_neg fun hh => hb ((h.1 t ht).1 hh.2)
    · rw [if_pos hv, if_neg hall]
      simp [ArrowRel.formalSum]
  · rw [if_neg hv, augmentation_single, if_neg fun hh => hv hh.1]
    simp [ArrowRel.formalSum]

/-- The auxiliary operations preserve the augmentation. -/
theorem augmentation_auxLin (i : (End ⊕ End ⊕ End) ⊕ Unit) (x : Diagram Unit →₀ K) :
    augmentation K (auxLin K i x) = augmentation K x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, map_add, map_add, hf, hg]
  | single d c =>
    have h1 : auxLin K i (Finsupp.single d c) =
        c • ArrowRel.formalSum K (guard d (ArrowOp.aux i d)) := by
      unfold auxLin
      rw [Finsupp.linearCombination_single]
    rw [h1, map_smul, augmentation_guard K d _ (ArrowOp.aug_aux i d), augmentation_single,
      augmentation_single]
    split_ifs <;> simp

/-- The action of a wiring diagram preserves the augmentation. -/
theorem augmentation_rewireLin {ins : List (List Bool)} {out : List Bool}
    (W : WiringDiagram ins out) (x : Diagram Unit →₀ K) :
    augmentation K (rewireLin K W x) = augmentation K x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, map_add, map_add, hf, hg]
  | single d c =>
    have h1 : rewireLin K W (Finsupp.single d c) =
        c • ArrowRel.formalSum K (guard d [(1, Diagram.rewire W d)]) := by
      unfold rewireLin
      rw [Finsupp.linearCombination_single]
    have h2 : ArrowOp.Aug [(1, Diagram.rewire W d)] d :=
      ⟨fun t ht => by rw [List.mem_singleton.1 ht]; exact bare_rewire W d, fun _ => ⟨_, rfl⟩⟩
    rw [h1, map_smul, augmentation_guard K d _ h2, augmentation_single, augmentation_single]
    split_ifs <;> simp

/-- The augmentation is multiplicative for disjoint unions. -/
theorem augmentation_juxtLin (x y : Diagram Unit →₀ K) :
    augmentation K (juxtLin K x y) = augmentation K x * augmentation K y := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, LinearMap.add_apply, map_add, map_add, hf, hg, add_mul]
  | single a c =>
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg => rw [map_add, map_add, map_add, hf, hg, mul_add]
    | single b e =>
      have h1 : juxtLin K (Finsupp.single a c) (Finsupp.single b e) = (c * e) •
          ArrowRel.formalSum K (juxtTerms a b) := by
        unfold juxtLin
        rw [Finsupp.linearCombination_single, LinearMap.smul_apply,
          Finsupp.linearCombination_single, smul_smul]
      rw [h1, map_smul, augmentation_single, augmentation_single, juxtTerms]
      by_cases hv : a.Valid ∧ b.Valid
      · have hj : (Diagram.juxt a b).Valid := hv.1.juxt hv.2
        rw [if_pos hv, augmentation_formalSum]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
          bare_juxt, hj, hv.1, hv.2, true_and, Int.cast_one]
        by_cases ha : a.Bare <;> by_cases hb : b.Bare <;> simp [ha, hb]
      · rw [if_neg hv]
        have h0 : augmentation K (ArrowRel.formalSum K []) = 0 := by
          simp [ArrowRel.formalSum]
        rw [h0, smul_zero]
        by_cases ha : a.Valid
        · have hb : ¬b.Valid := fun hb => hv ⟨ha, hb⟩
          rw [if_neg fun hh : b.Valid ∧ b.Bare => hb hh.1, mul_zero]
        · rw [if_neg fun hh : a.Valid ∧ a.Bare => ha hh.1, zero_mul]

/-- The augmentation vanishes on the relations of arrow diagrams. -/
theorem augmentation_rel (o : Bool) (r : Diagram Unit →₀ K) (hr : r ∈ ArrowRel K o) :
    augmentation K r = 0 := by
  rcases hr with (((((⟨d, d', hd, hd', h, rfl⟩ | ⟨d, a, b, hd, ha, hb, hab, rfl | rfl⟩) |
    ⟨-, d, a, hd, ha, rfl⟩) | ⟨d, v, m, hd, hv, hm, hmw, rfl⟩) |
    ⟨d, k, a, hd, hk, ha, rfl⟩) | ⟨-, d, d', hd, hd', h, rfl⟩) | ⟨-, d, d', hd, h, rfl⟩
  · have hbb : d.Bare ↔ d'.Bare := by
      rcases h with h | ⟨σ, rfl⟩
      · rw [hd.bare_iff, hd'.bare_iff, h.2.2.2.1]
      · exact (bare_mapMarks_map σ d).symm
    rw [map_sub, augmentation_single, augmentation_single]
    simp only [hbb, hd, hd', sub_self]
  · have hb' := (hd.mem_marks (Finset.mem_range.1 hb)).1
    refine augmentation_formalSum_eq_zero K _ fun t ht => ?_
    simp only [ArrowRel.tcTerms, List.mem_cons, List.mem_nil_iff, or_false] at ht
    have hne : Mark.over b ≠ Mark.over a := fun h => hab (by cases h; rfl)
    rcases ht with rfl | rfl
    · exact ArrowRel.reattach_not_bare true hb' Sum.inl_ne_inr hne
    · exact ArrowRel.reattach_not_bare false hb' Sum.inl_ne_inr hne
  · have hbm := hd.mem_marks (Finset.mem_range.1 hb)
    refine augmentation_formalSum_eq_zero K _ fun t ht => ?_
    simp only [ArrowRel.fourTTerms, List.mem_cons, List.mem_nil_iff, or_false] at ht
    have hne1 : Mark.over b ≠ Mark.under a := fun h => by cases h
    have hne2 : Mark.under b ≠ Mark.under a := fun h => hab (by cases h; rfl)
    rcases ht with rfl | rfl | rfl | rfl
    · exact ArrowRel.reattach_not_bare true hbm.1 Sum.inl_ne_inr hne1
    · exact ArrowRel.reattach_not_bare false hbm.1 Sum.inl_ne_inr hne1
    · exact ArrowRel.reattach_not_bare true hbm.2 Sum.inl_ne_inr hne2
    · exact ArrowRel.reattach_not_bare false hbm.2 Sum.inl_ne_inr hne2
  · have ham := hd.mem_marks (Finset.mem_range.1 ha)
    refine augmentation_formalSum_eq_zero K _ fun t ht => ?_
    simp only [ArrowRel.riTerms, List.mem_cons, List.mem_nil_iff, or_false] at ht
    have hne : Mark.over a ≠ Mark.under a := fun h => by cases h
    rcases ht with rfl | rfl
    · exact ArrowRel.reattach_not_bare true ham.1 Sum.inl_ne_inr hne
    · exact ArrowRel.reattach_not_bare false ham.1 Sum.inl_ne_inr hne
  · refine augmentation_formalSum_eq_zero K _ fun t ht => ?_
    obtain ⟨l, -, rfl⟩ := List.mem_map.1 ht
    intro hbare
    obtain ⟨s, hs, hε⟩ := hd.exists_strand_leg (Finset.mem_range.1 hv) l
    exact hmw (hbare m (mem_marks_insertAt ⟨_, List.mem_map.2 ⟨s, hs, rfl⟩, hε⟩))
  · rw [augmentation_single, if_neg]
    rintro ⟨-, hbare⟩
    obtain ⟨s, hs, hε⟩ := hd.exists_strand_cap (Finset.mem_range.1 hk)
    exact absurd (hbare (Mark.under a)
      (mem_marks_insertAt ⟨_, List.mem_map.2 ⟨s, hs, rfl⟩, hε⟩)) Sum.inl_ne_inr
  · have hbb : d.Bare ↔ d'.Bare := by
      rw [hd.bare_iff, hd'.bare_iff, ArrowRel.chords_of_mem_wenMoves h]
    rw [map_sub, augmentation_single, augmentation_single]
    simp only [hbb, hd, hd', sub_self]
  · obtain ⟨h1, h2⟩ := ArrowRel.not_bare_of_mem_wenTailMoves h
    rw [map_add, augmentation_single, augmentation_single, if_neg fun hh => h1 hh.2,
      if_neg fun hh => h2 hh.2, add_zero]

/-- The relations of arrow diagrams lie in the kernel of the augmentation. -/
theorem rel_subset_ker_augmentation (o : Bool) :
    ArrowRel K o ⊆ LinearMap.ker (augmentation K) :=
  fun r hr => LinearMap.mem_ker.2 (augmentation_rel K o r hr)

/-- The kernel of the augmentation is stable under the operations on arrow diagrams. -/
theorem stable_ker_augmentation : Stable K (LinearMap.ker (augmentation K)) := by
  refine ⟨fun a x hx => ?_, fun a x hx => ?_, fun ins out W x hx => ?_, fun i x hx => ?_⟩
  · rw [LinearMap.mem_ker, augmentation_juxtLin, LinearMap.mem_ker.1 hx, mul_zero]
  · rw [LinearMap.mem_ker, augmentation_juxtLin, LinearMap.mem_ker.1 hx, zero_mul]
  · rw [LinearMap.mem_ker, augmentation_rewireLin]
    exact hx
  · rw [LinearMap.mem_ker, augmentation_auxLin]
    exact hx

end ArrowSpace

/-! ### The augmentation of arrow diagrams on strands -/

namespace ArrowAlgebra

variable (K : Type*) [Field K] (n : ℕ)

/-- The augmentation of formal combinations of arrow diagrams on strands: the sum of the
coefficients of the diagrams without arrows. -/
noncomputable def augmentation : MonoidAlgebra K (StrandDiagram n) →ₐ[K] K :=
  MonoidAlgebra.lift K K (StrandDiagram n)
    { toFun := fun D => if D.degree = 0 then 1 else 0
      map_one' := if_pos (StrandDiagram.degree_empty n)
      map_mul' := fun D E => by
        have h : (D * E).degree = D.degree + E.degree := StrandDiagram.degree_stack D E
        by_cases hD : D.degree = 0
        · by_cases hE : E.degree = 0
          · rw [if_pos hD, if_pos hE, if_pos (by omega), mul_one]
          · rw [if_pos hD, if_neg hE, if_neg (by omega), mul_zero]
        · rw [if_neg hD, if_neg (by omega), zero_mul] }

/-- The augmentation of a multiple of a diagram. -/
theorem augmentation_single (D : StrandDiagram n) (c : K) :
    augmentation K n (MonoidAlgebra.single D c) = if D.degree = 0 then c else 0 := by
  unfold augmentation
  rw [MonoidAlgebra.lift_single]
  change c • (if D.degree = 0 then (1 : K) else 0) = _
  split_ifs <;> simp

/-- The augmentation of a difference of two diagrams of the same degree vanishes. -/
theorem augmentation_sub_single {D E : StrandDiagram n} (h : D.degree = E.degree) (c : K) :
    augmentation K n (MonoidAlgebra.single D c) - augmentation K n (MonoidAlgebra.single E c) =
      0 := by
  rw [augmentation_single, augmentation_single, h, sub_self]

/-- The augmentation vanishes on the relations of arrow diagrams on strands. -/
theorem augmentation_rel (r : MonoidAlgebra K (StrandDiagram n)) (hr : r ∈ arrowRelations K n) :
    augmentation K n r = 0 := by
  rcases hr with
    (⟨D, D', σ, hσ, rfl⟩ | ⟨D, a, b, -, -, -, rfl | rfl⟩) | ⟨D, a, -, rfl⟩
  · rw [map_sub]
    refine augmentation_sub_single K n ?_ 1
    unfold StrandDiagram.degree ArrowWord.degree
    rw [hσ]
    unfold ArrowWord.rename ArrowWord.ends
    simp [List.length_flatMap]
  · have h := augmentation_sub_single K n
      (StrandDiagram.degree_reattach D (Sum.inl a) (Sum.inl b)) 1
    simpa [formalSum, StrandDiagram.tcTerms, sub_eq_add_neg, MonoidAlgebra.single_neg] using h
  · have h1 := augmentation_sub_single K n
      (StrandDiagram.degree_reattach D (Sum.inr a) (Sum.inl b)) 1
    have h2 := augmentation_sub_single K n
      (StrandDiagram.degree_reattach D (Sum.inr a) (Sum.inr b)) 1
    have h3 := congrArg₂ (· + ·) h1 h2
    simpa [formalSum, StrandDiagram.fourTTerms, sub_eq_add_neg, MonoidAlgebra.single_neg,
      add_assoc] using h3
  · have h := augmentation_sub_single K n
      (StrandDiagram.degree_reattach D (Sum.inr a) (Sum.inl a)) 1
    simpa [formalSum, StrandDiagram.riTerms, sub_eq_add_neg, MonoidAlgebra.single_neg] using h

/-- Two formal combinations with the same class in the algebra of arrow diagrams have the
same augmentation. -/
theorem augmentation_eq_of_mk_eq {x y : MonoidAlgebra K (StrandDiagram n)}
    (h : mk K n x = mk K n y) : augmentation K n x = augmentation K n y := by
  have hle : TwoSidedIdeal.span (arrowRelations K n) ≤ TwoSidedIdeal.ker (augmentation K n) :=
    TwoSidedIdeal.span_le.2 fun r hr =>
      (TwoSidedIdeal.mem_ker _).2 (augmentation_rel K n r hr)
  have h1 : x - y ∈ (TwoSidedIdeal.span (arrowRelations K n)).asIdeal :=
    Ideal.Quotient.eq.1 h
  have h2 := (TwoSidedIdeal.mem_ker _).1 (hle (TwoSidedIdeal.mem_asIdeal.1 h1))
  rwa [map_sub, sub_eq_zero] at h2

end ArrowAlgebra



/-! ### Diagrams on strands placed on a skeleton -/

namespace StrandDiagram

variable {n : ℕ}

/-- A diagram on strands placed on a skeleton without arrows, each strand on an edge of the
skeleton, has no arrow ends exactly when the diagram on strands has no arrows. -/
theorem bare_place (s : Diagram Unit) (e : Fin n → End) (D : StrandDiagram n) (hs : s.Bare)
    (he : ∀ i, ∃ t ∈ s.strands, t.1 = e i) : (place s e D).Bare ↔ D.degree = 0 := by
  rw [degree_eq_zero_iff, bare_iff]
  constructor
  · rintro ⟨h, -⟩ i
    by_contra hi
    obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ hi
    obtain ⟨t, ht, hti⟩ := he i
    have hx := h _ (List.mem_map.2 ⟨t, ht, rfl⟩) (Sum.elim Mark.over Mark.under a)
      (List.mem_append_right _ (List.mem_flatMap.2 ⟨i, List.mem_filter.2
        ⟨List.mem_finRange i, by simpa using hti.symm⟩, List.mem_map.2 ⟨a, ha, rfl⟩⟩))
    cases a <;> exact Sum.inl_ne_inr hx
  · intro h
    have hw : ∀ t : Strand, ((List.finRange n).filter fun i => e i = t.1).flatMap
        (fun i => (D.1 i).map (Sum.elim Mark.over Mark.under)) = [] := fun t =>
      List.flatMap_eq_nil_iff.2 fun i _ => by rw [h i]; rfl
    obtain ⟨h1, h2⟩ := bare_iff.1 hs
    refine ⟨?_, h2⟩
    intro t' ht' x hx
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 ht'
    change x ∈ t.2.1 ++ _ at hx
    rw [hw t, List.append_nil] at hx
    exact h1 t ht x hx

end StrandDiagram

/-! ### Placing diagrams on strands respects the relations -/

section Placing

variable {n : ℕ}

namespace Diagram

variable {σ : Type}

/-- In a valid diagram different strands start at different ends. -/
theorem Valid.nodup_starts {d : Diagram σ} (h : d.Valid) : (d.strands.map Prod.fst).Nodup := by
  have h1 : d.strandEnds.Nodup := (List.Perm.nodup_iff h.1).2 d.nodup_skeletonEnds
  have h2 : ∀ l : List Strand, (l.map Prod.fst).Sublist (l.flatMap fun s => [s.1, s.2.2]) := by
    intro l
    induction l with
    | nil => exact List.Sublist.slnil
    | cons a l ih =>
      rw [List.map_cons, List.flatMap_cons]
      exact List.Sublist.cons_cons _ (List.Sublist.cons _ ih)
  exact (h2 d.strands).nodup h1

end Diagram

/-- The items of a list that satisfy one of two conditions that exclude each other. -/
theorem filter_append_filter_perm {α : Type*} (l : List α) (p q : α → Bool)
    (h : ∀ a ∈ l, ¬(p a = true ∧ q a = true)) :
    (l.filter p ++ l.filter q).Perm (l.filter fun a => p a || q a) := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons a l ih =>
    have ih' := ih fun b hb => h b (List.mem_cons_of_mem _ hb)
    have ha := h a List.mem_cons_self
    cases hp : p a <;> cases hq : q a
    · simpa [List.filter_cons, hp, hq] using ih'
    · simp only [List.filter_cons, hp, hq, Bool.false_eq_true, if_false, if_true, Bool.or_true]
      exact List.perm_middle.trans (ih'.cons a)
    · simp only [List.filter_cons, hp, hq, Bool.false_eq_true, if_false, if_true, Bool.or_false,
        List.cons_append]
      exact ih'.cons a
    · exact absurd ⟨hp, hq⟩ ha

namespace StrandDiagram

/-- The words placed on a list of strands with different starting ends: every word whose end
is among the starting ends is placed once. -/
theorem flatMap_strands_perm (e : Fin n → End) (g : Fin n → List Mark) (L : List Strand)
    (hL : (L.map Prod.fst).Nodup) :
    (L.flatMap fun t => ((List.finRange n).filter fun i => e i = t.1).flatMap g).Perm
      (((List.finRange n).filter fun i => e i ∈ L.map Prod.fst).flatMap g) := by
  induction L with
  | nil => simp
  | cons t L ih =>
    rw [List.map_cons, List.nodup_cons] at hL
    rw [List.flatMap_cons]
    refine (List.Perm.append_left _ (ih hL.2)).trans ?_
    rw [← List.flatMap_append]
    refine List.Perm.flatMap_right _ ?_
    have hp := filter_append_filter_perm (List.finRange n) (fun i => decide (e i = t.1))
      (fun i => decide (e i ∈ L.map Prod.fst)) (by
        intro i _ hi
        simp only [decide_eq_true_eq] at hi
        exact hL.1 (hi.1 ▸ hi.2))
    refine hp.trans ?_
    refine List.Perm.of_eq (List.filter_congr fun i _ => ?_)
    rw [List.map_cons, Bool.eq_iff_iff]
    simp only [Bool.or_eq_true, decide_eq_true_eq, List.mem_cons]

/-- A diagram on strands placed on a valid skeleton without arrows, each strand on an edge of
the skeleton, is a valid arrow diagram. -/
theorem valid_place (s : Diagram Unit) (e : Fin n → End) (D : StrandDiagram n) (hs : s.Valid)
    (hb : s.Bare) (he : ∀ i, ∃ t ∈ s.strands, t.1 = e i) : (place s e D).Valid := by
  obtain ⟨hb1, hb2⟩ := bare_iff.1 hb
  refine ⟨?_, ?_⟩
  · have h1 : (place s e D).strandEnds = s.strandEnds := by
      unfold strandEnds place
      simp [List.flatMap_map]
    have h2 : (place s e D).skeletonEnds = s.skeletonEnds := rfl
    rw [h1, h2]
    exact hs.1
  · have hchords : (place s e D).chords.length = D.degree := by
      simp [place]
    rw [hchords]
    have hmarks : (place s e D).marks.filter (fun x => x ≠ Mark.wen) =
        s.strands.flatMap fun t => ((List.finRange n).filter fun i => e i = t.1).flatMap
          fun i => (D.1 i).map (Sum.elim Mark.over Mark.under) := by
      unfold marks words place
      simp only [setStrands, setChords, strands_mk, loops_mk, List.map_map, List.flatten_append,
        List.filter_append, List.filter_flatten]
      have hl : (s.loops.map (List.filter fun x => decide (x ≠ Mark.wen))).flatten = [] := by
        rw [List.flatten_eq_nil_iff]
        intro w hw
        obtain ⟨w', hw', rfl⟩ := List.mem_map.1 hw
        rw [List.filter_eq_nil_iff]
        intro x hx
        simp [hb2 w' hw' x hx]
      rw [hl, List.append_nil, ← List.flatMap_def]
      refine List.flatMap_congr fun t ht => ?_
      simp only [Function.comp, List.filter_append]
      have h0 : t.2.1.filter (fun x => decide (x ≠ Mark.wen)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro x hx
        simp [hb1 t ht x hx]
      rw [h0, List.nil_append, List.filter_eq_self]
      intro x hx
      obtain ⟨i, -, hx⟩ := List.mem_flatMap.1 hx
      obtain ⟨a, -, rfl⟩ := List.mem_map.1 hx
      cases a <;> exact decide_eq_true Sum.inl_ne_inr
    rw [hmarks]
    refine (flatMap_strands_perm e _ s.strands hs.nodup_starts).trans ?_
    have hall : ((List.finRange n).filter fun i => e i ∈ s.strands.map Prod.fst) =
        List.finRange n := by
      rw [List.filter_eq_self]
      intro i _
      obtain ⟨t, ht, hti⟩ := he i
      exact decide_eq_true (List.mem_map.2 ⟨t, ht, hti⟩)
    rw [hall, ← List.map_flatMap]
    have hD : (ArrowWord.ends D.1).Perm _ := D.2
    refine (hD.map _).trans (List.Perm.of_eq ?_)
    rw [List.map_flatMap]
    rfl

/-- The number of arrows of a placed diagram. -/
theorem chords_place (s : Diagram Unit) (e : Fin n → End) (D : StrandDiagram n) :
    (place s e D).chords.length = D.degree := by
  simp [place]

/-- Placing commutes with moving an arrow end next to another end. -/
theorem place_reattach (s : Diagram Unit) (e : Fin n → End) (D : StrandDiagram n) (hb : s.Bare)
    {m m' : ℕ ⊕ ℕ} (hm : m ∈ ArrowWord.ends D.1) (hm' : m' ∈ ArrowWord.ends D.1) (hne : m ≠ m')
    (below : Bool) :
    place s e (D.reattach m m' below) =
      ArrowRel.reattach (place s e D) (Sum.elim Mark.over Mark.under m)
        (Sum.elim Mark.over Mark.under m') below := by
  obtain ⟨hb1, hb2⟩ := bare_iff.1 hb
  have hinj : Function.Injective (Sum.elim Mark.over Mark.under : ℕ ⊕ ℕ → Mark) := by
    intro a b h
    cases a <;> cases b
    · exact congrArg Sum.inl (Sum.inl.inj (Sum.inl.inj h))
    · exact absurd (Sum.inl.inj h) Sum.inl_ne_inr
    · exact absurd (Sum.inl.inj h) Sum.inr_ne_inl
    · exact congrArg Sum.inr (Sum.inr.inj (Sum.inl.inj h))
  have hwen : ∀ a : ℕ ⊕ ℕ, Mark.wen ≠ Sum.elim Mark.over Mark.under a := by
    intro a
    cases a <;> exact Sum.inr_ne_inl
  -- the rule of the move on marks
  generalize hf : (fun x : Mark =>
    if x = Sum.elim Mark.over Mark.under m then []
    else if x = Sum.elim Mark.over Mark.under m' then
      (if below then [Sum.elim Mark.over Mark.under m, Sum.elim Mark.over Mark.under m']
        else [Sum.elim Mark.over Mark.under m', Sum.elim Mark.over Mark.under m])
    else [x]) = f
  have hfw : ∀ w : List Mark, (∀ x ∈ w, x = Mark.wen) → w.flatMap f = w := by
    intro w hw
    have : ∀ x ∈ w, f x = [x] := by
      intro x hx
      rw [hw x hx, ← hf]
      change (if Mark.wen = _ then _ else _) = _
      rw [if_neg (hwen m), if_neg (hwen m')]
    rw [List.flatMap_congr this]
    simp
  have hfm : ∀ w : List (ℕ ⊕ ℕ), (w.map (Sum.elim Mark.over Mark.under)).flatMap f =
      (w.flatMap (ArrowWord.move m m' below)).map (Sum.elim Mark.over Mark.under) := by
    intro w
    rw [List.flatMap_map, List.map_flatMap]
    refine List.flatMap_congr fun x _ => ?_
    rw [← hf]
    unfold ArrowWord.move
    beta_reduce
    by_cases h1 : x = m
    · rw [if_pos h1, if_pos (congrArg _ h1)]
      rfl
    · rw [if_neg h1, if_neg fun h => h1 (hinj h)]
      by_cases h2 : x = m'
      · rw [if_pos h2, if_pos (congrArg _ h2)]
        cases below <;> rfl
      · rw [if_neg h2, if_neg fun h => h2 (hinj h)]
        rfl
  have hdeg := degree_reattach_eq D hm hm' hne below
  have hval := reattach_val D hm hm' hne below
  unfold ArrowRel.reattach bindMarks place
  rw [hf, hdeg, hval]
  simp only [setStrands, setLoops, setChords, strands_mk, loops_mk, ends_mk, vertices_mk,
    caps_mk, chords_mk]
  congr 1
  · rw [List.map_map]
    refine List.map_congr_left fun t ht => ?_
    simp only [Function.comp]
    rw [List.flatMap_append, hfw _ (hb1 t ht), List.flatMap_assoc]
    congr 3
    refine List.flatMap_congr fun i _ => ?_
    exact (hfm _).symm
  · conv_lhs => rw [← List.map_id s.loops]
    refine List.map_congr_left fun w hw => ?_
    exact (hfw w (hb2 w hw)).symm

/-- Placing commutes with renaming the arrows. -/
theorem place_rename (s : Diagram Unit) (e : Fin n → End) (D D' : StrandDiagram n)
    (hb : s.Bare) (σ : ℕ → ℕ) (h : D'.1 = ArrowWord.rename σ D.1) :
    place s e D' = (place s e D).mapMarks (Mark.map σ) := by
  obtain ⟨hb1, hb2⟩ := bare_iff.1 hb
  have hd : D'.degree = D.degree := by
    unfold degree
    rw [h, ArrowWord.degree_rename]
  have hfw : ∀ w : List Mark, (∀ x ∈ w, x = Mark.wen) → w.map (Mark.map σ) = w := by
    intro w hw
    conv_rhs => rw [← List.map_id w]
    refine List.map_congr_left fun x hx => ?_
    rw [hw x hx]
    rfl
  unfold mapMarks place
  rw [hd, h]
  simp only [setStrands, setLoops, setChords, strands_mk, loops_mk, ends_mk, vertices_mk,
    caps_mk, chords_mk]
  congr 1
  · rw [List.map_map]
    refine List.map_congr_left fun t ht => ?_
    simp only [Function.comp]
    rw [List.map_append, hfw _ (hb1 t ht), List.map_flatMap]
    congr 3
    refine List.flatMap_congr fun i _ => ?_
    unfold ArrowWord.rename
    rw [List.map_map, List.map_map]
    refine List.map_congr_left fun x _ => ?_
    cases x <;> rfl
  · conv_lhs => rw [← List.map_id s.loops]
    refine List.map_congr_left fun w hw => ?_
    exact (hfw w (hb2 w hw)).symm

end StrandDiagram

namespace ArrowSpace

variable (K : Type*) [Field K]

/-- The augmentation of a combination of diagrams on strands placed on a valid skeleton
without arrows is the augmentation of the combination. -/
theorem augmentation_mapDomain_place (s : Diagram Unit) (e : Fin n → End) (hv : s.Valid)
    (hs : s.Bare) (he : ∀ i, ∃ t ∈ s.strands, t.1 = e i)
    (x : MonoidAlgebra K (StrandDiagram n)) :
    augmentation K (Finsupp.mapDomain (StrandDiagram.place s e) x.coeff) =
      ArrowAlgebra.augmentation K n x := by
  unfold ArrowAlgebra.augmentation
  rw [MonoidAlgebra.lift_apply, Finsupp.mapDomain, map_finsuppSum]
  refine Finsupp.sum_congr fun D _ => ?_
  rw [augmentation_single]
  change _ = x.coeff D • (if D.degree = 0 then (1 : K) else 0)
  have hD := StrandDiagram.valid_place s e D hv hs he
  by_cases h : D.degree = 0
  · rw [if_pos ⟨hD, (StrandDiagram.bare_place s e D hs he).2 h⟩, if_pos h, smul_eq_mul,
      mul_one]
  · rw [if_neg fun hb => h ((StrandDiagram.bare_place s e D hs he).1 hb.2), if_neg h,
      smul_zero]

end ArrowSpace

namespace StrandDiagram

variable (K : Type*) [Field K] (o : Bool)

/-- A combination of diagrams on strands placed on a skeleton, as a linear map to the
combinations of arrow diagrams. -/
noncomputable def placeLin (s : Diagram Unit) (e : Fin n → End) :
    MonoidAlgebra K (StrandDiagram n) →ₗ[K] (Diagram Unit →₀ K) :=
  Finsupp.lmapDomain K K (place s e) ∘ₗ (MonoidAlgebra.coeffLinearEquiv K).toLinearMap

/-- A placed combination, written out. -/
theorem placeLin_apply (s : Diagram Unit) (e : Fin n → End)
    (x : MonoidAlgebra K (StrandDiagram n)) :
    placeLin K s e x = Finsupp.mapDomain (place s e) x.coeff :=
  rfl

/-- A multiple of a diagram that stands between two diagrams, placed. -/
theorem placeLin_context_single (s : Diagram Unit) (e : Fin n → End)
    (D₀ X E₀ : StrandDiagram n) (c : K) :
    placeLin K s e (MonoidAlgebra.single D₀ 1 * MonoidAlgebra.single X c *
        MonoidAlgebra.single E₀ 1) =
      Finsupp.single (place s e (stack (stack D₀ X) E₀)) c := by
  rw [MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single, one_mul, mul_one,
    placeLin_apply, MonoidAlgebra.coeff_single, Finsupp.mapDomain_single]
  rfl

/-- A multiple of a diagram with a moved arrow end that stands between two diagrams, placed
on a skeleton without arrows: the same move in the placed stack. -/
theorem placeLin_context_reattach (s : Diagram Unit) (e : Fin n → End) (hb : s.Bare)
    (D₀ D E₀ : StrandDiagram n) {m m' : ℕ ⊕ ℕ} (hm : m ∈ ArrowWord.ends D.1)
    (hm' : m' ∈ ArrowWord.ends D.1) (hne : m ≠ m') (below : Bool) (c : K) :
    placeLin K s e (MonoidAlgebra.single D₀ 1 *
        MonoidAlgebra.single (D.reattach m m' below) c * MonoidAlgebra.single E₀ 1) =
      Finsupp.single (ArrowRel.reattach (place s e (stack (stack D₀ D) E₀))
        (Sum.elim Mark.over Mark.under (Sum.map (· + D₀.degree) (· + D₀.degree) m))
        (Sum.elim Mark.over Mark.under (Sum.map (· + D₀.degree) (· + D₀.degree) m')) below) c := by
  have hinj : Function.Injective (Sum.map (· + D₀.degree) (· + D₀.degree) : ℕ ⊕ ℕ → ℕ ⊕ ℕ) :=
    Sum.map_injective.2 ⟨add_left_injective _, add_left_injective _⟩
  rw [placeLin_context_single, stack_reattach_stack D₀ D E₀ hm hm' hne below,
    place_reattach s e _ hb (mem_ends_stack_stack D₀ D E₀ hm)
      (mem_ends_stack_stack D₀ D E₀ hm') (fun h => hne (hinj h)) below]

/-- A relation of arrow diagrams on strands, read between two diagrams and placed on a valid
skeleton without arrows, is a relation of arrow diagrams on foam skeleta. -/
theorem placeLin_context_rel (s : Diagram Unit) (e : Fin n → End) (hs : s.Valid) (hb : s.Bare)
    (he : ∀ i, ∃ t ∈ s.strands, t.1 = e i) (D₀ E₀ : StrandDiagram n)
    {r : MonoidAlgebra K (StrandDiagram n)} (hr : r ∈ arrowRelations K n) :
    placeLin K s e (MonoidAlgebra.single D₀ 1 * r * MonoidAlgebra.single E₀ 1) ∈
      ArrowRel K o := by
  have hmemL : ∀ (D : StrandDiagram n) (a : ℕ), a ∈ Finset.range D.degree →
      (Sum.inl a : ℕ ⊕ ℕ) ∈ ArrowWord.ends D.1 := fun D a ha =>
    (ArrowWord.IsValid.mem_ends D.2 _).2 (Finset.mem_range.1 ha)
  have hmemR : ∀ (D : StrandDiagram n) (a : ℕ), a ∈ Finset.range D.degree →
      (Sum.inr a : ℕ ⊕ ℕ) ∈ ArrowWord.ends D.1 := fun D a ha =>
    (ArrowWord.IsValid.mem_ends D.2 _).2 (Finset.mem_range.1 ha)
  have hvalid : ∀ D : StrandDiagram n, (place s e (stack (stack D₀ D) E₀)).Valid := fun D =>
    valid_place s e _ hs hb he
  have hlen : ∀ (D : StrandDiagram n) (a : ℕ), a ∈ Finset.range D.degree →
      a + D₀.degree ∈ Finset.range (place s e (stack (stack D₀ D) E₀)).chords.length := by
    intro D a ha
    rw [chords_place, degree_stack, degree_stack]
    have := Finset.mem_range.1 ha
    exact Finset.mem_range.2 (by omega)
  rcases hr with
    (⟨D, D', σ, hσ, rfl⟩ | ⟨D, a, b, ha, hb', hab, rfl | rfl⟩) | ⟨D, a, ha, rfl⟩
  · rw [mul_sub, sub_mul, map_sub, placeLin_context_single, placeLin_context_single]
    have h1 := stack_rename_stack D₀ D D' E₀ σ hσ
    have h2 := place_rename s e _ _ hb _ h1
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl
      ⟨_, _, hvalid D, hvalid D', Or.inr ⟨_, h2⟩, rfl⟩)))))
  · have hrel : ArrowRel.formalSum K (ArrowRel.tcTerms (place s e (stack (stack D₀ D) E₀))
        (a + D₀.degree) (b + D₀.degree)) ∈ ArrowRel K o :=
      Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨_, _, _, hvalid D, hlen D a ha,
        hlen D b hb', fun h => hab (Nat.add_right_cancel h), Or.inl rfl⟩)))))
    have hne : (Sum.inl a : ℕ ⊕ ℕ) ≠ Sum.inl b := fun h => hab (Sum.inl.inj h)
    simp only [formalSum, tcTerms, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero, mul_add, add_mul, map_add]
    rw [placeLin_context_reattach K s e hb D₀ D E₀ (hmemL D a ha) (hmemL D b hb') hne,
      placeLin_context_reattach K s e hb D₀ D E₀ (hmemL D a ha) (hmemL D b hb') hne]
    simp only [ArrowRel.formalSum, ArrowRel.tcTerms, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero] at hrel
    exact hrel
  · have hrel : ArrowRel.formalSum K (ArrowRel.fourTTerms (place s e (stack (stack D₀ D) E₀))
        (a + D₀.degree) (b + D₀.degree)) ∈ ArrowRel K o :=
      Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨_, _, _, hvalid D, hlen D a ha,
        hlen D b hb', fun h => hab (Nat.add_right_cancel h), Or.inr rfl⟩)))))
    have hne : (Sum.inr a : ℕ ⊕ ℕ) ≠ Sum.inl b := Sum.inr_ne_inl
    have hne' : (Sum.inr a : ℕ ⊕ ℕ) ≠ Sum.inr b := fun h => hab (Sum.inr.inj h)
    simp only [formalSum, fourTTerms, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero, mul_add, add_mul, map_add]
    rw [placeLin_context_reattach K s e hb D₀ D E₀ (hmemR D a ha) (hmemL D b hb') hne,
      placeLin_context_reattach K s e hb D₀ D E₀ (hmemR D a ha) (hmemL D b hb') hne,
      placeLin_context_reattach K s e hb D₀ D E₀ (hmemR D a ha) (hmemR D b hb') hne',
      placeLin_context_reattach K s e hb D₀ D E₀ (hmemR D a ha) (hmemR D b hb') hne']
    simp only [ArrowRel.formalSum, ArrowRel.fourTTerms, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero] at hrel
    exact hrel
  · have hrel : ArrowRel.formalSum K (ArrowRel.riTerms (place s e (stack (stack D₀ D) E₀))
        (a + D₀.degree)) ∈ ArrowRel K o :=
      Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨rfl, _, _, hvalid D, hlen D a ha, rfl⟩))))
    have hne : (Sum.inr a : ℕ ⊕ ℕ) ≠ Sum.inl a := Sum.inr_ne_inl
    simp only [formalSum, riTerms, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero, mul_add, add_mul, map_add]
    rw [placeLin_context_reattach K s e hb D₀ D E₀ (hmemR D a ha) (hmemL D a ha) hne,
      placeLin_context_reattach K s e hb D₀ D E₀ (hmemR D a ha) (hmemL D a ha) hne]
    simp only [ArrowRel.formalSum, ArrowRel.riTerms, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero] at hrel
    exact hrel

/-- Placing on a valid skeleton without arrows is compatible with the relations: two
combinations of diagrams on strands with the same class in the algebra of arrow diagrams on
strands differ, once placed on the skeleton, by a combination of relations of arrow diagrams
on foam skeleta. -/
theorem placeLin_sub_mem_span (s : Diagram Unit) (e : Fin n → End) (hs : s.Valid) (hb : s.Bare)
    (he : ∀ i, ∃ t ∈ s.strands, t.1 = e i) {x y : MonoidAlgebra K (StrandDiagram n)}
    (h : ArrowAlgebra.mk K n x = ArrowAlgebra.mk K n y) :
    placeLin K s e x - placeLin K s e y ∈ Submodule.span K (ArrowRel K o) := by
  let J : TwoSidedIdeal (MonoidAlgebra K (StrandDiagram n)) := TwoSidedIdeal.mk'
    {z | ∀ D₀ E₀ : StrandDiagram n,
      placeLin K s e (MonoidAlgebra.single D₀ 1 * z * MonoidAlgebra.single E₀ 1) ∈
        Submodule.span K (ArrowRel K o)}
    (fun D₀ E₀ => by
      rw [mul_zero, zero_mul, map_zero]
      exact Submodule.zero_mem _)
    (fun {z w} hz hw D₀ E₀ => by
      rw [mul_add, add_mul, map_add]
      exact Submodule.add_mem _ (hz D₀ E₀) (hw D₀ E₀))
    (fun {z} hz D₀ E₀ => by
      rw [mul_neg, neg_mul, map_neg]
      exact Submodule.neg_mem _ (hz D₀ E₀))
    (fun {a z} hz D₀ E₀ => by
      induction a using MonoidAlgebra.induction_linear with
      | zero =>
        rw [zero_mul, mul_zero, zero_mul, map_zero]
        exact Submodule.zero_mem _
      | add a b ha hb =>
        rw [add_mul, mul_add, add_mul, map_add]
        exact Submodule.add_mem _ ha hb
      | single F c =>
        have h1 : MonoidAlgebra.single D₀ (1 : K) * (MonoidAlgebra.single F c * z) *
            MonoidAlgebra.single E₀ 1 =
            c • (MonoidAlgebra.single (D₀ * F) (1 : K) * z * MonoidAlgebra.single E₀ 1) := by
          rw [← mul_assoc, MonoidAlgebra.single_mul_single, one_mul, ← smul_mul_assoc,
            ← smul_mul_assoc, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
        rw [h1, map_smul]
        exact Submodule.smul_mem _ c (hz (D₀ * F) E₀))
    (fun {z a} hz D₀ E₀ => by
      induction a using MonoidAlgebra.induction_linear with
      | zero =>
        rw [mul_zero, mul_zero, zero_mul, map_zero]
        exact Submodule.zero_mem _
      | add a b ha hb =>
        rw [mul_add, mul_add, add_mul, map_add]
        exact Submodule.add_mem _ ha hb
      | single F c =>
        have h1 : MonoidAlgebra.single D₀ (1 : K) * (z * MonoidAlgebra.single F c) *
            MonoidAlgebra.single E₀ 1 =
            c • (MonoidAlgebra.single D₀ (1 : K) * z * MonoidAlgebra.single (F * E₀) 1) := by
          rw [mul_assoc, mul_assoc, MonoidAlgebra.single_mul_single, mul_one, ← mul_assoc,
            ← mul_smul_comm, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
        rw [h1, map_smul]
        exact Submodule.smul_mem _ c (hz D₀ (F * E₀)))
  have hle : TwoSidedIdeal.span (arrowRelations K n) ≤ J :=
    TwoSidedIdeal.span_le.2 fun r hr =>
      (TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _).2 fun D₀ E₀ =>
        Submodule.subset_span (placeLin_context_rel K o s e hs hb he D₀ E₀ hr)
  have h1 : x - y ∈ (TwoSidedIdeal.span (arrowRelations K n)).asIdeal := Ideal.Quotient.eq.1 h
  have h2 := (TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _).1 (hle (TwoSidedIdeal.mem_asIdeal.1 h1)) 1 1
  rw [← MonoidAlgebra.one_def, one_mul, mul_one, map_sub] at h2
  exact h2

end StrandDiagram

end Placing

end WFoamB
