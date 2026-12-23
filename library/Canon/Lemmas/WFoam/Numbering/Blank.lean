import Canon.Lemmas.WFoam.Numbering.Permute
import Canon.Lemmas.WFoam.SameOps
import Canon.Lemmas.WFoam.RelSpan.Juxt

/-!
# Operations beside further vertices, caps and edges

A diagram is *blank* (`WFoamB.Diagram.IsBlank`) when it has no crossings and all of its words
are empty: it has vertices, caps, bare edges and bare circles only. The disjoint union with a
blank diagram on the right commutes with the moves and with the operations at an end of the
left diagram, and it carries each relation of w-tangled foams to the same relation
(`WFoamB.WRel.juxt_blank`). The gluing of two tangle ends of the left diagram commutes with the
disjoint union with any diagram on the right (`WFoamB.Diagram.contract_juxt_right`).
-/

namespace WFoamB

open Diagram

namespace Diagram

variable {σ : Type}

/-- A valid diagram without crossings in which all words are empty. -/
def IsBlank (f : Diagram σ) : Prop :=
  f.Valid ∧ f.chords = [] ∧ ∀ w ∈ f.words, w = []

/-- The name in a disjoint union of an end of the right diagram. -/
def rightEnd (d : Diagram σ) : End → End :=
  End.map (· + d.ends) (· + d.vertices.length) (· + d.caps)

/-- An edge of the right diagram in a disjoint union, without its marks. -/
def rightEdge (d : Diagram σ) (s : Strand) : Strand :=
  (d.rightEnd s.1, [], d.rightEnd s.2.2)

/-- The ends of the right diagram are no ends of the left one. -/
theorem rightEnd_ne {d : Diagram σ} {ε : End} (hε : ε ∈ d.skeletonEnds) (e : End) :
    d.rightEnd e ≠ ε := by
  intro h
  rcases mem_skeletonEnds_cases hε with ⟨k, hk, rfl⟩ | ⟨v, hv, l, rfl⟩ | ⟨c, hc, rfl⟩ <;>
    rcases e with k' | ⟨v', l'⟩ | c'
  · have : k' + d.ends = k := Sum.inl.inj h
    omega
  · exact Sum.inr_ne_inl h
  · exact Sum.inr_ne_inl h
  · exact Sum.inl_ne_inr h
  · have : v' + d.vertices.length = v := (leg_inj.1 h).1
    omega
  · exact leg_ne_cap _ _ _ h.symm
  · exact Sum.inl_ne_inr h
  · exact leg_ne_cap _ _ _ h
  · have : c' + d.caps = c := Sum.inr.inj (Sum.inr.inj h)
    omega

/-- A leg of a vertex of a diagram is an end of its skeleton. -/
theorem leg_mem_skeletonEnds {d : Diagram σ} {v : ℕ} (hv : v < d.vertices.length) (l : Leg) :
    End.leg v l ∈ d.skeletonEnds := by
  refine List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.2
    ⟨v, List.mem_range.2 hv, ?_⟩))
  fin_cases l <;> simp

/-- Nothing is found in a part where the test fails. -/
theorem find?_append_of_false {α : Type} {p : α → Bool} (A : List α) {B : List α}
    (h : ∀ s ∈ B, p s = false) : (A ++ B).find? p = A.find? p := by
  have e : B.find? p = none := List.find?_eq_none.2 fun s hs => by simp [h s hs]
  rw [List.find?_append, e, Option.or_none]

/-- The strand found among the strands of the left diagram is the strand found. -/
theorem find?_append_rightEdge (d : Diagram σ) (p : Strand → Bool) (B : List Strand)
    (h : ∀ s, p (d.rightEdge s) = false) :
    (d.strands ++ B.map d.rightEdge).find? p = d.strands.find? p := by
  refine find?_append_of_false _ fun s hs => ?_
  obtain ⟨t, -, rfl⟩ := List.mem_map.1 hs
  exact h t

section Blank

variable {f : Diagram σ} (hf : f.IsBlank)
include hf

/-- The disjoint union with a blank diagram on the right. -/
theorem juxt_blank (d : Diagram σ) :
    juxt d f = mk (d.ends + f.ends) (d.vertices ++ f.vertices) (d.caps + f.caps)
      (d.strands ++ f.strands.map d.rightEdge) (d.loops ++ f.loops.map fun _ => []) d.chords := by
  obtain ⟨-, h0, hw⟩ := hf
  have e1 : ∀ s ∈ f.strands, s.2.1 = [] := fun s hs =>
    hw _ (List.mem_append_left _ (List.mem_map_of_mem hs))
  have e2 : ∀ w ∈ f.loops, w = [] := fun w hw' => hw _ (List.mem_append_right _ hw')
  have h1 : f.strands.map (fun s => (d.rightEnd s.1,
      s.2.1.map (Mark.map (· + d.chords.length)), d.rightEnd s.2.2)) = f.strands.map d.rightEdge :=
    List.map_congr_left fun s hs => by rw [e1 s hs]; rfl
  have h2 : f.loops.map (fun w => w.map (Mark.map (· + d.chords.length))) =
      f.loops.map fun _ => [] :=
    List.map_congr_left fun w hw => by rw [e2 w hw]; rfl
  change Diagram.mk (d.ends + f.ends) (d.vertices ++ f.vertices) (d.caps + f.caps)
    (d.strands ++ f.strands.map fun s => (d.rightEnd s.1,
      s.2.1.map (Mark.map (· + d.chords.length)), d.rightEnd s.2.2))
    (d.loops ++ f.loops.map fun w => w.map (Mark.map (· + d.chords.length)))
    (d.chords ++ f.chords) = _
  rw [h1, h2, h0, List.append_nil]

/-- The edges of a disjoint union with a blank diagram. -/
theorem strands_juxt_blank (d : Diagram σ) :
    (juxt d f).strands = d.strands ++ f.strands.map d.rightEdge := by
  rw [juxt_blank hf]
  rfl

/-- The closed components of a disjoint union with a blank diagram. -/
theorem loops_juxt_blank (d : Diagram σ) :
    (juxt d f).loops = d.loops ++ f.loops.map fun _ => [] := by
  rw [juxt_blank hf]
  rfl

/-- The crossings of a disjoint union with a blank diagram. -/
theorem chords_juxt_blank (d : Diagram σ) : (juxt d f).chords = d.chords := by
  rw [juxt_blank hf]
  rfl

/-- Replacing the crossings commutes with the disjoint union with a blank diagram. -/
theorem juxt_setChords_blank (cs : List σ) (d : Diagram σ) :
    juxt (d.setChords cs) f = (juxt d f).setChords cs := by
  rw [juxt_blank hf, juxt_blank hf]
  rfl

/-- Replacing the types of the vertices commutes with the disjoint union with a blank
diagram. -/
theorem juxt_setVertices_blank {vs : List Bool} (d : Diagram σ)
    (h : vs.length = d.vertices.length) :
    juxt (d.setVertices vs) f = (juxt d f).setVertices (vs ++ f.vertices) := by
  rw [juxt_blank hf, juxt_blank hf]
  unfold rightEdge rightEnd
  change mk _ _ _ (d.strands ++ f.strands.map fun s => (End.map _ (· + vs.length) _ s.1, _,
    End.map _ (· + vs.length) _ s.2.2)) _ _ = _
  rw [h]
  rfl

/-- A change of the words that keeps the empty word commutes with the disjoint union with a
blank diagram. -/
theorem juxt_mapWords_blank {φ : List Mark → List Mark} (hφ : φ [] = []) (d : Diagram σ) :
    juxt (d.mapWords φ) f = (juxt d f).mapWords φ := by
  rw [juxt_blank hf, juxt_blank hf]
  refine congrArg₂ (fun S L => Diagram.mk _ _ _ S L _) ?_ ?_
  · change _ = List.map _ (d.strands ++ f.strands.map d.rightEdge)
    rw [List.map_append, List.map_map]
    refine congrArg (_ ++ ·) (List.map_congr_left fun s _ => ?_)
    change _ = (_, φ [], _)
    rw [hφ]
    rfl
  · change _ = List.map φ (d.loops ++ f.loops.map fun _ => [])
    rw [List.map_append, List.map_map]
    refine congrArg (_ ++ ·) (List.map_congr_left fun w _ => ?_)
    exact hφ.symm

/-- The words of a disjoint union with a blank diagram that are not empty are those of the
left diagram. -/
theorem mem_words_juxt_blank {d : Diagram σ} {w : List Mark} (hne : w ≠ []) :
    w ∈ (juxt d f).words ↔ w ∈ d.words := by
  rw [juxt_blank hf]
  simp only [words, strands_mk, loops_mk, List.map_append, List.mem_append, List.mem_map,
    List.map_map, rightEdge, Function.comp_def]
  constructor
  · rintro ((h | ⟨_, -, rfl⟩) | h | ⟨_, -, rfl⟩)
    · exact Or.inl h
    · exact absurd rfl hne
    · exact Or.inr h
    · exact absurd rfl hne
  · rintro (h | h)
    · exact Or.inl (Or.inl h)
    · exact Or.inr (Or.inl h)

/-- The marks of a disjoint union with a blank diagram are those of the left diagram. -/
theorem mem_marks_juxt_blank {d : Diagram σ} (x : Mark) :
    x ∈ (juxt d f).marks ↔ x ∈ d.marks := by
  simp only [marks, List.mem_flatten]
  constructor <;> rintro ⟨w, hw, hx⟩ <;>
    exact ⟨w, by simpa [mem_words_juxt_blank hf (List.ne_nil_of_mem hx)] using hw, hx⟩

/-- Forgetting unused crossings commutes with the disjoint union with a blank diagram. -/
theorem juxt_compact_blank (d : Diagram σ) : juxt (compact d) f = compact (juxt d f) := by
  unfold compact
  simp only [chords_juxt_blank hf, mem_marks_juxt_blank hf]
  exact (juxt_setChords_blank hf _ _).trans (congrArg (fun x => setChords x _)
    (juxt_mapWords_blank hf (φ := fun w => w.map _) rfl d))

/-- Removing crossings commutes with the disjoint union with a blank diagram. -/
theorem juxt_removeChords_blank (cs : List ℕ) (d : Diagram σ) :
    juxt (removeChords cs d) f = removeChords cs (juxt d f) :=
  (juxt_compact_blank hf _).trans (congrArg compact
    (juxt_mapWords_blank hf (φ := fun w => w.filter _) rfl d))

/-- Exchanging two marks commutes with the disjoint union with a blank diagram. -/
theorem juxt_swapMarks_blank (x y : Mark) (d : Diagram σ) :
    juxt (d.swapMarks x y) f = (juxt d f).swapMarks x y :=
  juxt_mapWords_blank hf (φ := fun w => w.map _) rfl d

/-- Replacing every mark by a word commutes with the disjoint union with a blank diagram. -/
theorem juxt_bindMarks_blank (φ : Mark → List Mark) (d : Diagram σ) :
    juxt (d.bindMarks φ) f = (juxt d f).bindMarks φ :=
  juxt_mapWords_blank hf (φ := fun w => w.flatMap φ) rfl d

/-- Exchanging two crossings commutes with the disjoint union with a blank diagram. -/
theorem juxt_swapChords_blank (a b : ℕ) (d : Diagram σ) :
    juxt (d.swapChords a b) f = (juxt d f).swapChords a b := by
  unfold swapChords
  rw [juxt_setChords_blank hf, chords_juxt_blank hf]
  exact congrArg (fun x => setChords x _) (juxt_mapWords_blank hf (φ := fun w => w.map _) rfl d)

/-- Changing the attribute of a crossing commutes with the disjoint union with a blank
diagram. -/
theorem juxt_modifyChord_blank (g : σ → σ) (c : ℕ) (d : Diagram σ) :
    juxt (d.modifyChord g c) f = (juxt d f).modifyChord g c := by
  unfold modifyChord
  rw [juxt_setChords_blank hf, chords_juxt_blank hf]

/-- Two marks that follow each other are seen in the left diagram. -/
theorem before_juxt_blank (x y : Mark) (d : Diagram σ) :
    Before x y (juxt d f) ↔ Before x y d := by
  constructor <;> rintro ⟨w, hw, hi⟩ <;>
  · have hne : w ≠ [] := by
      rintro rfl
      simpa using hi.length_le
    exact ⟨w, by simpa [mem_words_juxt_blank hf hne] using hw, hi⟩

/-- Adjacent marks are seen in the left diagram. -/
theorem adjacent_juxt_blank (x y : Mark) (d : Diagram σ) :
    Adjacent x y (juxt d f) ↔ Adjacent x y d := by
  unfold Adjacent
  rw [before_juxt_blank hf, before_juxt_blank hf]

/-- The mark nearest to an end is seen in the left diagram. -/
theorem nextTo_juxt_blank (x : Mark) (ε : End) (d : Diagram σ) :
    NextTo x ε (juxt d f) ↔ NextTo x ε d := by
  unfold NextTo
  rw [strands_juxt_blank hf]
  constructor
  · rintro ⟨s, hs, h⟩
    rcases List.mem_append.1 hs with hs | hs
    · exact ⟨s, hs, h⟩
    · obtain ⟨t, -, rfl⟩ := List.mem_map.1 hs
      simp [rightEdge] at h
  · rintro ⟨s, hs, h⟩
    exact ⟨s, List.mem_append_left _ hs, h⟩

/-- A change of the edges that keeps those of the right diagram commutes with the disjoint
union with a blank diagram. -/
theorem juxt_mapStrands_blank (F : Strand → Strand) (d : Diagram σ)
    (hF : ∀ s, F (d.rightEdge s) = d.rightEdge s) :
    juxt (d.setStrands (d.strands.map F)) f = (juxt d f).setStrands ((juxt d f).strands.map F) := by
  rw [juxt_blank hf, juxt_blank hf]
  refine congrArg (fun S => Diagram.mk _ _ _ S _ _) ?_
  change _ = List.map F (d.strands ++ f.strands.map d.rightEdge)
  rw [List.map_append, List.map_map]
  exact congrArg (_ ++ ·) (List.map_congr_left fun s _ => (hF s).symm)

/-- Putting a mark next to an end of the left diagram. -/
theorem juxt_insertAt_blank {ε : End} (x : Mark) {d : Diagram σ} (hε : ε ∈ d.skeletonEnds) :
    juxt (insertAt ε x d) f = insertAt ε x (juxt d f) :=
  juxt_mapStrands_blank hf _ d fun s => by
    simp [rightEdge, rightEnd_ne hε]

/-- Removing the mark next to an end of the left diagram. -/
theorem juxt_dropAt_blank {ε : End} {d : Diagram σ} (hε : ε ∈ d.skeletonEnds) :
    juxt (dropAt ε d) f = dropAt ε (juxt d f) :=
  juxt_mapStrands_blank hf _ d fun s => by
    simp [rightEdge, rightEnd_ne hε]

/-- The edge that starts at an end of the left diagram. -/
theorem strandFrom_juxt_blank {ε : End} {d : Diagram σ} (hε : ε ∈ d.skeletonEnds) :
    (juxt d f).strandFrom ε = d.strandFrom ε := by
  unfold strandFrom
  rw [strands_juxt_blank hf]
  exact find?_append_rightEdge d _ _ fun s => decide_eq_false (rightEnd_ne hε _)

/-- The edge that stops at an end of the left diagram. -/
theorem strandInto_juxt_blank {ε : End} {d : Diagram σ} (hε : ε ∈ d.skeletonEnds) :
    (juxt d f).strandInto ε = d.strandInto ε := by
  unfold strandInto
  rw [strands_juxt_blank hf]
  exact find?_append_rightEdge d _ _ fun s => decide_eq_false (rightEnd_ne hε _)

/-- The edge at an end of the left diagram. -/
theorem strandAt_juxt_blank {ε : End} {d : Diagram σ} (hε : ε ∈ d.skeletonEnds) :
    (juxt d f).strandAt ε = d.strandAt ε := by
  unfold strandAt
  rw [strands_juxt_blank hf]
  exact find?_append_rightEdge d _ _ fun s => decide_eq_false fun h =>
    h.elim (rightEnd_ne hε _) (rightEnd_ne hε _)

end Blank

/-- Diagrams with the same parts are equal. -/
theorem eq_of_parts {X Y : Diagram σ} (h1 : X.ends = Y.ends) (h2 : X.vertices = Y.vertices)
    (h3 : X.caps = Y.caps) (h4 : X.strands = Y.strands) (h5 : X.loops = Y.loops)
    (h6 : X.chords = Y.chords) : X = Y := by
  rw [← mk_eta X, ← mk_eta Y, h1, h2, h3, h4, h5, h6]

/-- Further edges that avoid an end stay when edges are joined at this end. -/
theorem fuse_append {ε : End} {X Y : Diagram σ} {B : List Strand} {L : List (List Mark)}
    (hS : Y.strands = X.strands ++ B) (hL : Y.loops = X.loops ++ L)
    (hB : ∀ s ∈ B, s.1 ≠ ε ∧ s.2.2 ≠ ε) :
    (fuse ε Y).strands = (fuse ε X).strands ++ B ∧ (fuse ε Y).loops = (fuse ε X).loops ++ L := by
  have hI : Y.strandInto ε = X.strandInto ε := by
    unfold strandInto
    rw [hS, find?_append_of_false X.strands fun s hs => decide_eq_false (hB s hs).2]
  have hF : Y.strandFrom ε = X.strandFrom ε := by
    unfold strandFrom
    rw [hS, find?_append_of_false X.strands fun s hs => decide_eq_false (hB s hs).1]
  unfold fuse
  rw [hI, hF]
  cases hx : X.strandInto ε with
  | none => exact ⟨hS, hL⟩
  | some x =>
    cases hy : X.strandFrom ε with
    | none => exact ⟨hS, hL⟩
    | some y =>
      have hxm := List.mem_of_find?_eq_some hx
      have hym := List.mem_of_find?_eq_some hy
      dsimp only
      split_ifs with hxy
      · refine ⟨?_, ?_⟩
        · change Y.strands.erase x = X.strands.erase x ++ B
          rw [hS, List.erase_append_left _ hxm]
        · change x.2.1 :: Y.loops = x.2.1 :: X.loops ++ L
          rw [hL, List.cons_append]
      · refine ⟨?_, hL⟩
        change (x.1, x.2.1 ++ y.2.1, y.2.2) :: (Y.strands.erase x).erase y =
          (x.1, x.2.1 ++ y.2.1, y.2.2) :: (X.strands.erase x).erase y ++ B
        rw [hS, List.erase_append_left _ hxm,
          List.erase_append_left _ ((List.mem_erase_of_ne (Ne.symm hxy)).2 hym), List.cons_append]

/-- The gluing of two tangle ends of the left diagram commutes with the disjoint union. -/
theorem contract_juxt_right {x : Diagram σ} {i j : ℕ} (hi : i < x.ends) (hj : j < x.ends)
    (e : Diagram σ) : contract i j (juxt x e) = juxt (contract i j x) e := by
  obtain ⟨B, hB⟩ : ∃ B, B = e.strands.map fun s : Strand => (x.rightEnd s.1,
      s.2.1.map (Mark.map (· + x.chords.length)), x.rightEnd s.2.2) := ⟨_, rfl⟩
  have hne : ∀ k < x.ends, ∀ s ∈ B, s.1 ≠ End.tangle k ∧ s.2.2 ≠ End.tangle k := by
    intro k hk s hs
    rw [hB] at hs
    obtain ⟨t, -, rfl⟩ := List.mem_map.1 hs
    exact ⟨rightEnd_ne (mem_skeletonEnds_tangle hk) _,
      rightEnd_ne (mem_skeletonEnds_tangle hk) _⟩
  have hS : (juxt x e).strands = x.strands ++ B := by rw [hB]; rfl
  have hO : ∀ k < x.ends, (juxt x e).isOut (End.tangle k) = x.isOut (End.tangle k) := by
    intro k hk
    unfold isOut strandInto
    rw [hS, find?_append_of_false x.strands fun s hs => decide_eq_false (hne k hk s hs).2]
  unfold contract
  rw [hO i hi, hO j hj]
  by_cases hc : i ≠ j ∧ x.isOut (End.tangle i) ≠ x.isOut (End.tangle j)
  swap
  · rw [if_neg fun h => hc h.2.2, if_neg fun h => hc h.2.2]
  rw [if_pos ⟨Nat.lt_add_right _ hi, Nat.lt_add_right _ hj, hc⟩, if_pos ⟨hi, hj, hc⟩]
  obtain ⟨m, hm⟩ : ∃ m : End → End, m = End.map (fun k => if k = j then i else k) id id :=
    ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r : End → End, r = End.map (shiftDown [i, j]) id id := ⟨_, rfl⟩
  rw [← hm, ← hr]
  have hfix : ∀ s : End, m (x.rightEnd s) = x.rightEnd s := by
    rintro (k | ⟨v, l⟩ | c)
    · rw [hm]
      exact congrArg End.tangle (if_neg (Nat.ne_of_gt (Nat.lt_add_left k hj)))
    · rw [hm]; rfl
    · rw [hm]; rfl
  have hS₁ : ((juxt x e).mapEnds m).strands = (x.mapEnds m).strands ++ B := by
    change List.map _ (juxt x e).strands = _
    rw [hS, List.map_append]
    refine congrArg₂ (· ++ ·) rfl ?_
    rw [hB, List.map_map]
    refine List.map_congr_left fun s _ => ?_
    dsimp only [Function.comp_def]
    rw [hfix, hfix]
  obtain ⟨h1, h2⟩ := fuse_append (ε := End.tangle i) (X := x.mapEnds m) hS₁
    (L := e.loops.map fun w => w.map (Mark.map (· + x.chords.length))) rfl (hne i hi)
  dsimp only
  refine eq_of_parts ?_ ?_ ?_ ?_ ?_ ?_
  · change x.ends + e.ends - 2 = x.ends - 2 + e.ends
    omega
  · change (fuse _ _).vertices = (fuse _ _).vertices ++ e.vertices
    rw [vertices_fuse, vertices_fuse]
    rfl
  · change (fuse _ _).caps = (fuse _ _).caps + e.caps
    rw [caps_fuse, caps_fuse]
    rfl
  · change List.map _ (fuse _ _).strands = List.map _ (fuse _ _).strands ++ e.strands.map _
    rw [h1, List.map_append, hB, List.map_map]
    refine congrArg (_ ++ ·) (List.map_congr_left fun s _ => ?_)
    have key : ∀ ε : End, r (x.rightEnd ε) = End.map (· + (x.ends - 2))
        (· + (fuse (End.tangle i) (x.mapEnds m)).vertices.length)
        (· + (fuse (End.tangle i) (x.mapEnds m)).caps) ε := by
      rw [vertices_fuse, caps_fuse, hr]
      rintro (k | ⟨v, l⟩ | c)
      · refine congrArg End.tangle ?_
        change shiftDown [i, j] (k + x.ends) = k + (x.ends - 2)
        rw [shiftDown_pair, if_pos (by omega), if_pos (by omega)]
        omega
      · rfl
      · rfl
    dsimp only [Function.comp_def]
    have hch : (((fuse (End.tangle i) (x.mapEnds m)).mapEnds r).setEnds (x.ends - 2)).chords =
        x.chords := chords_fuse _ _
    rw [key, key, hch]
    rfl
  · change (fuse _ _).loops = (fuse _ _).loops ++ e.loops.map _
    have hch : (((fuse (End.tangle i) (x.mapEnds m)).mapEnds r).setEnds (x.ends - 2)).chords =
        x.chords := chords_fuse _ _
    rw [h2, hch]
  · change (fuse _ _).chords = (fuse _ _).chords ++ e.chords
    rw [chords_fuse, chords_fuse]
    rfl

/-- The gluing of the last tangle ends of the left diagram commutes with the disjoint
union. -/
theorem contractLast_juxt_right (n : ℕ) : ∀ (m : ℕ) (x e : Diagram σ), n + 2 * m ≤ x.ends →
    contractLast n m (juxt x e) = juxt (contractLast n m x) e
  | 0, _, _, _ => rfl
  | m + 1, x, e, h => by
    change contractLast n m (contract (n + m) (n + 2 * m + 1) (juxt x e)) = _
    rw [contract_juxt_right (by omega) (by omega)]
    refine contractLast_juxt_right n m _ e ?_
    unfold contract
    split_ifs
    · change n + 2 * m ≤ x.ends - 2
      omega
    · omega

section BlankOps

variable {f : Diagram σ} (hf : f.IsBlank)
include hf

/-- The reversal of an edge of the left diagram. -/
theorem juxt_switch_blank (flip : σ → σ) {ε : End} {d : Diagram σ} (hd : d.Valid)
    (hε : ε ∈ d.skeletonEnds) : juxt (switch flip ε d) f = switch flip ε (juxt d f) := by
  unfold switch
  rw [strandAt_juxt_blank hf hε]
  cases hs : d.strandAt ε with
  | none => rfl
  | some s =>
    dsimp only
    have hm := hd.ends_mem (List.mem_of_find?_eq_some hs)
    have hF : ∀ t, (if d.rightEdge t = s then (s.2.2, s.2.1.reverse, s.1) else d.rightEdge t) =
        d.rightEdge t := fun t =>
      if_neg fun h => rightEnd_ne hm.1 t.1 (congrArg Prod.fst h)
    rw [juxt_setChords_blank hf, juxt_mapStrands_blank hf
      (fun t => if t = s then (s.2.2, s.2.1.reverse, s.1) else t) d hF, chords_juxt_blank hf]

/-- The deletion of a long edge of the left diagram. -/
theorem juxt_delete_blank {ε : End} {d : Diagram σ} (hd : d.Valid) (hε : ε ∈ d.skeletonEnds) :
    juxt (Diagram.delete ε d) f = Diagram.delete ε (juxt d f) := by
  unfold Diagram.delete
  rw [strandAt_juxt_blank hf hε]
  cases hs : d.strandAt ε with
  | none => rfl
  | some s =>
    have hsm := List.mem_of_find?_eq_some hs
    rcases s with ⟨a, w, b⟩
    rcases a with i | a
    swap
    · rfl
    rcases b with j | b
    swap
    · rfl
    change juxt (if i < d.ends ∧ j < d.ends ∧ i ≠ j then _ else _) f =
      if i < d.ends + f.ends ∧ j < d.ends + f.ends ∧ i ≠ j then _ else _
    by_cases hij : i < d.ends ∧ j < d.ends ∧ i ≠ j
    swap
    · rw [if_neg hij, if_neg]
      rintro ⟨h1, h2, h3⟩
      have hd := hd.ends_mem hsm
      exact hij ⟨ArrowFlow.tangle_lt_of_mem hd.1, ArrowFlow.tangle_lt_of_mem hd.2, h3⟩
    rw [if_pos hij, if_pos ⟨by omega, by omega, hij.2.2⟩]
    dsimp only
    obtain ⟨Y, hY⟩ : ∃ Y, Y = removeChords (List.filterMap Mark.chord w)
      (d.setStrands (d.strands.erase (End.tangle i, w, End.tangle j))) := ⟨_, rfl⟩
    have hJ : (juxt d f).setStrands ((juxt d f).strands.erase (End.tangle i, w, End.tangle j)) =
        juxt (d.setStrands (d.strands.erase (End.tangle i, w, End.tangle j))) f := by
      rw [strands_juxt_blank hf, juxt_blank hf, juxt_blank hf]
      have e := List.erase_append_left (f.strands.map d.rightEdge) hsm
      exact congrArg (fun S => Diagram.mk _ _ _ S _ _) e
    rw [hJ, ← juxt_removeChords_blank hf, ← hY]
    have hYe : Y.ends = d.ends := by rw [hY]; rfl
    change juxt ((Y.mapEnds _).setEnds (d.ends - 2)) f =
      ((juxt Y f).mapEnds _).setEnds (d.ends + f.ends - 2)
    rw [juxt_blank hf, juxt_blank hf]
    refine eq_of_parts ?_ rfl rfl ?_ rfl rfl
    · change d.ends - 2 + f.ends = d.ends + f.ends - 2
      omega
    · change List.map _ Y.strands ++ f.strands.map _ =
        List.map _ (Y.strands ++ f.strands.map Y.rightEdge)
      rw [List.map_append, List.map_map]
      refine congrArg (_ ++ ·) (List.map_congr_left fun s _ => ?_)
      have key : ∀ ε : End, End.map (shiftDown [i, j]) id id (Y.rightEnd ε) =
          ((Y.mapEnds (End.map (shiftDown [i, j]) id id)).setEnds (d.ends - 2)).rightEnd ε := by
        rintro (k | ⟨v, l⟩ | c)
        · refine congrArg End.tangle ?_
          change shiftDown [i, j] (k + Y.ends) = k + (d.ends - 2)
          rw [shiftDown_pair, hYe, if_pos (by omega), if_pos (by omega)]
          omega
        · rfl
        · rfl
      dsimp only [Function.comp_def, rightEdge]
      rw [key, key]

end BlankOps

end Diagram

variable {f : Diagram Bool} {d d' : Diagram Bool}

/-- The fourth move beside a blank diagram. -/
theorem moveR4_juxt_blank (hf : f.IsBlank) (up : Bool) {v : ℕ} (hv : v < d.vertices.length)
    (c : ℕ) : juxt (moveR4 up v c d) f = moveR4 up v c (juxt d f) := by
  have hV : (juxt d f).vertices.getD v true = d.vertices.getD v true := by
    change (d.vertices ++ f.vertices).getD v true = _
    rw [List.getD_append _ _ _ _ hv]
  have hA : ∀ l, (juxt d f).strandFrom (End.leg v l) = d.strandFrom (End.leg v l) := fun l =>
    strandFrom_juxt_blank hf (leg_mem_skeletonEnds hv l)
  have hL : ∀ (l : Leg) (x : Diagram Bool), x.vertices = d.vertices →
      End.leg v l ∈ x.skeletonEnds := fun l x hx => leg_mem_skeletonEnds (hx.symm ▸ hv) l
  unfold moveR4
  simp only [sgn, chords_juxt_blank hf, hV, hA]
  rw [juxt_setChords_blank hf]
  refine congrArg (fun x => setChords x _) ?_
  have e : ∀ (φ : Mark → List Mark) (x y : Mark),
      juxt (insertAt (End.leg v 2) y (insertAt (End.leg v 1) x (d.bindMarks φ))) f =
        insertAt (End.leg v 2) y (insertAt (End.leg v 1) x ((juxt d f).bindMarks φ)) := by
    intro φ x y
    rw [juxt_insertAt_blank hf y (hL 2 (insertAt (End.leg v 1) x (d.bindMarks φ)) rfl),
      juxt_insertAt_blank hf x (hL 1 (d.bindMarks φ) rfl), juxt_bindMarks_blank hf]
  exact e _ _ _

/-- The relations of orientable w-tangled foams are kept beside a blank diagram. -/
theorem ORel.juxt_blank (hf : f.IsBlank) (h : ORel d d') : ORel (juxt d f) (juxt d' f) := by
  obtain ⟨hd, hd', hm⟩ := h
  refine ⟨hd.juxt hf.1, hd'.juxt hf.1, ?_⟩
  have hC : crossings (juxt d f) = crossings d := by
    unfold crossings
    rw [chords_juxt_blank hf]
  have hS : ∀ c, sgn (juxt d f) c = sgn d c := fun c => by
    unfold sgn
    rw [chords_juxt_blank hf]
  rcases hm with h | h | h | h | h | h | h | h
  · exact Or.inl (h.juxt ⟨rfl, rfl, rfl, rfl, List.Perm.refl _, List.Perm.refl _⟩)
  · obtain ⟨a, ha, b, hb, rfl⟩ := h
    exact Or.inr (Or.inl ⟨a, hC ▸ ha, b, hC ▸ hb, juxt_swapChords_blank hf a b d⟩)
  · obtain ⟨c, hc, hadj, rfl⟩ := h
    exact Or.inr (Or.inr (Or.inl ⟨c, hC ▸ hc, (adjacent_juxt_blank hf _ _ d).2 hadj,
      juxt_swapMarks_blank hf _ _ d⟩))
  · obtain ⟨a, ha, b, hb, hs, h1, h2, rfl⟩ := h
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨a, hC ▸ ha, b, hC ▸ hb, by rw [hS, hS]; exact hs,
      (adjacent_juxt_blank hf _ _ d).2 h1, (adjacent_juxt_blank hf _ _ d).2 h2,
      juxt_removeChords_blank hf _ d⟩)))
  · obtain ⟨a, ha, b, hb, c, hc, hac, h1, h2, h3, h4, h5, rfl⟩ := h
    refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨a, hC ▸ ha, b, hC ▸ hb, c, hC ▸ hc, hac,
      (adjacent_juxt_blank hf _ _ d).2 h1, (adjacent_juxt_blank hf _ _ d).2 h2,
      (adjacent_juxt_blank hf _ _ d).2 h3, ?_, ?_, ?_⟩))))
    · simp only [hS, before_juxt_blank hf]
      exact h4
    · simp only [hS, before_juxt_blank hf]
      exact h5
    · rw [juxt_swapMarks_blank hf, juxt_swapMarks_blank hf, juxt_swapMarks_blank hf]
  · obtain ⟨up, v, hv, c, hc, hn, rfl⟩ := h
    have hv' : v ∈ List.range (juxt d f).vertices.length := List.mem_range.2 (by
      have := List.mem_range.1 hv
      change v < (d.vertices ++ f.vertices).length
      rw [List.length_append]
      omega)
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨up, v, hv', c, hC ▸ hc,
      (nextTo_juxt_blank hf _ _ d).2 hn, moveR4_juxt_blank hf up (List.mem_range.1 hv) c⟩)))))
  · obtain ⟨a, ha, b, hb, h1, rfl⟩ := h
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨a, hC ▸ ha, b, hC ▸ hb,
      (adjacent_juxt_blank hf _ _ d).2 h1, juxt_swapMarks_blank hf _ _ d⟩))))))
  · obtain ⟨c, hc, k, hk, hn, rfl⟩ := h
    have hk' : k ∈ List.range (juxt d f).caps := List.mem_range.2
      (Nat.lt_add_right _ (List.mem_range.1 hk))
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨c, hC ▸ hc, k, hk',
      (nextTo_juxt_blank hf _ _ d).2 hn, juxt_removeChords_blank hf _ d⟩))))))

/-- The relations of w-tangled foams are kept beside a blank diagram. -/
theorem WRel.juxt_blank (hf : f.IsBlank) (h : WRel d d') : WRel (juxt d f) (juxt d' f) := by
  rcases h with h | ⟨hd, hd', hm⟩
  · exact Or.inl (h.juxt_blank hf)
  refine Or.inr ⟨hd.juxt hf.1, hd'.juxt hf.1, ?_⟩
  have hC : crossings (juxt d f) = crossings d := by
    unfold crossings
    rw [chords_juxt_blank hf]
  rcases hm with h | h | h | h
  · obtain ⟨c, hc, rfl | ⟨hb, rfl⟩⟩ := h
    · exact Or.inl ⟨c, hC ▸ hc, Or.inl (juxt_mapWords_blank hf rfl d)⟩
    · refine Or.inl ⟨c, hC ▸ hc, Or.inr ⟨(before_juxt_blank hf _ _ d).2 hb, ?_⟩⟩
      rw [juxt_modifyChord_blank hf, juxt_mapWords_blank hf rfl]
  · obtain rfl := h
    exact Or.inr (Or.inl (juxt_mapWords_blank hf rfl d))
  · obtain ⟨k, hk, hn, rfl⟩ := h
    have hk' : k ∈ List.range (juxt d f).caps := List.mem_range.2
      (Nat.lt_add_right _ (List.mem_range.1 hk))
    exact Or.inr (Or.inr (Or.inl ⟨k, hk', (nextTo_juxt_blank hf _ _ d).2 hn,
      juxt_dropAt_blank hf (cap_mem_skeletonEnds.2 (List.mem_range.1 hk))⟩))
  · obtain ⟨v, hv, h0, h1, h2, rfl⟩ := h
    have hv := List.mem_range.1 hv
    have hL : ∀ (l : Leg) (x : Diagram Bool), x.vertices = d.vertices →
        End.leg v l ∈ x.skeletonEnds := fun l x hx => leg_mem_skeletonEnds (hx.symm ▸ hv) l
    have e0 := juxt_dropAt_blank hf (hL 0 d rfl)
    have e1 := juxt_dropAt_blank hf (hL 1 (dropAt (End.leg v 0) d) rfl)
    have e2 := juxt_dropAt_blank hf (hL 2 (dropAt (End.leg v 1) (dropAt (End.leg v 0) d)) rfl)
    refine Or.inr (Or.inr (Or.inr ⟨v, List.mem_range.2 ?_, (nextTo_juxt_blank hf _ _ d).2 h0,
      ?_, ?_, ?_⟩))
    · change v < (d.vertices ++ f.vertices).length
      rw [List.length_append]
      omega
    · rw [← e0]
      exact (nextTo_juxt_blank hf _ _ _).2 h1
    · rw [← e0, ← e1]
      exact (nextTo_juxt_blank hf _ _ _).2 h2
    · rw [← e0, ← e1, ← e2, juxt_setVertices_blank hf _ (by simp [dropAt, setStrands, vertices_mk])]
      refine congrArg (fun V => Diagram.setVertices _ V) ?_
      change _ = (d.vertices ++ f.vertices).modify v not
      rw [modify_append_of_lt not f.vertices d.vertices v hv]

/-- The forgetting of the crossings is kept beside a blank diagram. -/
theorem Forget.juxt_blank (hf : f.IsBlank) (h : Forget d d') :
    Forget (juxt d f) (juxt d' f) := by
  obtain ⟨hd, rfl⟩ := h
  refine ⟨hd.juxt hf.1, ?_⟩
  exact (juxt_setChords_blank hf [] _).trans
    (congrArg (fun x => setChords x []) (juxt_mapWords_blank hf rfl d))

/-- An edge between two vertices of the left diagram can be unzipped beside a blank diagram
exactly when it can be unzipped alone. -/
theorem edgeUnzippable_juxt_blank (hf : f.IsBlank) {v v' : ℕ} (hv : v < d.vertices.length)
    (hv' : v' < d.vertices.length) :
    EdgeUnzippable v v' (juxt d f) ↔ EdgeUnzippable v v' d := by
  have hA : ∀ u < d.vertices.length, ∀ l,
      (juxt d f).strandFrom (End.leg u l) = d.strandFrom (End.leg u l) := fun u hu l =>
    strandFrom_juxt_blank hf (leg_mem_skeletonEnds hu l)
  have hO : ∀ u < d.vertices.length, ∀ l,
      (juxt d f).isOut (End.leg u l) = d.isOut (End.leg u l) := fun u hu l => by
    unfold isOut
    rw [strandInto_juxt_blank hf (leg_mem_skeletonEnds hu l)]
  have hV : ∀ u < d.vertices.length, (juxt d f).vertices.getD u true = d.vertices.getD u true :=
    fun u hu => by
      change (d.vertices ++ f.vertices).getD u true = _
      rw [List.getD_append _ _ _ _ hu]
  unfold EdgeUnzippable
  simp only [hA v hv, hA v' hv', hO v hv, hV v hv, hV v' hv']

/-- The unzip of an edge between two vertices of the left diagram. -/
theorem juxt_edgeUnzipFrom_blank (hf : f.IsBlank) (hd : d.Valid) {v : ℕ}
    (hv : v < d.vertices.length) :
    juxt (edgeUnzipFrom v d) f = edgeUnzipFrom v (juxt d f) := by
  have hlt : ∀ {x : Diagram Bool} {u u' : ℕ}, x.Valid → EdgeUnzippable u u' x →
      u' < x.vertices.length := by
    intro x u u' hx hu
    obtain ⟨-, -, -, -, -, w, hs, -⟩ := hu
    exact lt_of_leg_mem_skeletonEnds (hx.ends_mem (List.mem_of_find?_eq_some hs)).2
  by_cases hu : ∃ v', EdgeUnzippable v v' d
  swap
  · rw [edgeUnzipFrom_of_not fun v' h => hu ⟨v', h⟩, edgeUnzipFrom_of_not]
    intro v' h
    obtain ⟨-, -, -, -, -, w, hs, -⟩ := id h
    rw [strandFrom_juxt_blank hf (leg_mem_skeletonEnds hv 0)] at hs
    exact hu ⟨v', (edgeUnzippable_juxt_blank hf hv (lt_of_leg_mem_skeletonEnds
      (hd.ends_mem (List.mem_of_find?_eq_some hs)).2)).1 h⟩
  obtain ⟨v', hu⟩ := hu
  have hv' := hlt hd hu
  have huJ := (edgeUnzippable_juxt_blank hf hv hv').2 hu
  obtain ⟨hvv, -, -, -, -, w, hs, -⟩ := id hu
  have hsJ : (juxt d f).strandFrom (End.leg v 0) = some (End.leg v 0, w, End.leg v' 0) :=
    (strandFrom_juxt_blank hf (leg_mem_skeletonEnds hv 0)).trans hs
  rw [edgeUnzipFrom_of hs hu, edgeUnzipFrom_of hsJ huJ, juxt_compact_blank hf]
  refine congrArg compact ?_
  have hV : (juxt d f).vertices.getD v true = d.vertices.getD v true := by
    change (d.vertices ++ f.vertices).getD v true = _
    rw [List.getD_append _ _ _ _ hv]
  have hdbl : doubled v w (juxt d f) =
      (juxt (doubled v w d).1 f, (doubled v w d).2.1, (doubled v w d).2.2) := by
    unfold doubled
    simp only [hV, chords_juxt_blank hf]
    rw [← juxt_bindMarks_blank hf, ← juxt_setChords_blank hf]
  rw [hdbl]
  obtain ⟨X, hX⟩ : ∃ X, X = (doubled v w d).1 := ⟨_, rfl⟩
  rw [← hX]
  obtain ⟨t, ht⟩ : ∃ t, t = ((End.leg v 0, w.flatMap (unzipMark d.chords
      (d.vertices.getD v true) w false), End.leg v' 0) : Strand) := ⟨_, rfl⟩
  have hXv : X.vertices.length = d.vertices.length := by rw [hX]; rfl
  have hXs : X.strandFrom (End.leg v 0) = some t := by
    rw [hX, ht, strandFrom_doubled, hs]
    rfl
  have hXJ : (juxt X f).strandFrom (End.leg v 0) = some t :=
    (strandFrom_juxt_blank hf (leg_mem_skeletonEnds (hXv.symm ▸ hv) 0)).trans hXs
  unfold edgeUnzipWith
  rw [hXs, hXJ]
  dsimp only
  obtain ⟨X₁, hX₁⟩ : ∃ X₁, X₁ = X.setStrands ((End.leg v 1, (doubled v w d).2.1, End.leg v' 1) ::
      (End.leg v 2, (doubled v w d).2.2, End.leg v' 2) :: X.strands.erase t) := ⟨_, rfl⟩
  obtain ⟨Y₁, hY₁⟩ : ∃ Y₁, Y₁ = (juxt X f).setStrands
      ((End.leg v 1, (doubled v w d).2.1, End.leg v' 1) ::
      (End.leg v 2, (doubled v w d).2.2, End.leg v' 2) :: (juxt X f).strands.erase t) := ⟨_, rfl⟩
  rw [← hX₁, ← hY₁]
  obtain ⟨B, hB⟩ : ∃ B, B = f.strands.map X.rightEdge := ⟨_, rfl⟩
  have hne : ∀ u < d.vertices.length, ∀ l, ∀ s ∈ B,
      s.1 ≠ End.leg u l ∧ s.2.2 ≠ End.leg u l := by
    intro u hu l s hs
    rw [hB] at hs
    obtain ⟨r, -, rfl⟩ := List.mem_map.1 hs
    exact ⟨rightEnd_ne (leg_mem_skeletonEnds (hXv.symm ▸ hu) l) _,
      rightEnd_ne (leg_mem_skeletonEnds (hXv.symm ▸ hu) l) _⟩
  have h0 : Y₁.strands = X₁.strands ++ B := by
    rw [hX₁, hY₁, hB]
    change _ :: _ :: (juxt X f).strands.erase t = _ :: _ :: (X.strands.erase t ++ _)
    rw [strands_juxt_blank hf, List.erase_append_left _ (List.mem_of_find?_eq_some hXs)]
  have l0 : Y₁.loops = X₁.loops ++ f.loops.map fun _ => [] := by
    rw [hX₁, hY₁]
    exact loops_juxt_blank hf X
  obtain ⟨a1, b1⟩ := fuse_append h0 l0 (hne v hv 1)
  obtain ⟨a2, b2⟩ := fuse_append a1 b1 (hne v' hv' 1)
  obtain ⟨a3, b3⟩ := fuse_append a2 b2 (hne v hv 2)
  obtain ⟨a4, b4⟩ := fuse_append a3 b3 (hne v' hv' 2)
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = fuse (End.leg v' 2) (fuse (End.leg v 2)
      (fuse (End.leg v' 1) (fuse (End.leg v 1) X₁))) := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W, W = fuse (End.leg v' 2) (fuse (End.leg v 2)
      (fuse (End.leg v' 1) (fuse (End.leg v 1) Y₁))) := ⟨_, rfl⟩
  rw [← hZ, ← hW] at a4 b4
  rw [← hZ, ← hW]
  have zE : Z.ends = X.ends := by
    rw [hZ, hX₁, ends_fuse, ends_fuse, ends_fuse, ends_fuse]; rfl
  have wE : W.ends = X.ends + f.ends := by
    rw [hW, hY₁, ends_fuse, ends_fuse, ends_fuse, ends_fuse]; rfl
  have zC : Z.caps = X.caps := by
    rw [hZ, hX₁, caps_fuse, caps_fuse, caps_fuse, caps_fuse]; rfl
  have wC : W.caps = X.caps + f.caps := by
    rw [hW, hY₁, caps_fuse, caps_fuse, caps_fuse, caps_fuse]; rfl
  have zH : Z.chords = X.chords := by
    rw [hZ, hX₁, chords_fuse, chords_fuse, chords_fuse, chords_fuse]; rfl
  have wH : W.chords = X.chords := by
    rw [hW, hY₁, chords_fuse, chords_fuse, chords_fuse, chords_fuse]
    exact chords_juxt_blank hf X
  have hlen : ((X.vertices.eraseIdx (max v v')).eraseIdx (min v v')).length =
      X.vertices.length - 2 := by
    simp only [List.length_eraseIdx]
    rcases Nat.lt_or_gt_of_ne hvv with h | h
    · rw [min_eq_left h.le, max_eq_right h.le, hXv]
      split_ifs <;> omega
    · rw [min_eq_right h.le, max_eq_left h.le, hXv]
      split_ifs <;> omega
  rw [juxt_blank hf]
  refine eq_of_parts ?_ ?_ ?_ ?_ ?_ ?_
  · change Z.ends + f.ends = W.ends
    rw [zE, wE]
  · change (X.vertices.eraseIdx _).eraseIdx _ ++ f.vertices =
      ((X.vertices ++ f.vertices).eraseIdx _).eraseIdx _
    rw [List.eraseIdx_append_of_lt_length, List.eraseIdx_append_of_lt_length]
    · rw [List.length_eraseIdx, hXv]
      split_ifs <;> omega
    · rw [hXv]
      omega
  · change Z.caps + f.caps = W.caps
    rw [zC, wC]
  · change List.map _ Z.strands ++ f.strands.map _ = List.map _ W.strands
    rw [a4, List.map_append, hB, List.map_map]
    refine congrArg (_ ++ ·) (List.map_congr_left fun s _ => ?_)
    have key : ∀ ε : End, End.map id (shiftDown [v, v']) id (X.rightEnd ε) =
        ((Z.mapEnds (End.map id (shiftDown [v, v']) id)).setVertices
          ((X.vertices.eraseIdx (max v v')).eraseIdx (min v v'))).rightEnd ε := by
      rintro (k | ⟨u, l⟩ | c)
      · exact congrArg (fun n => End.tangle (k + n)) zE.symm
      · refine congrArg (fun n => End.leg n l) ?_
        change shiftDown [v, v'] (u + X.vertices.length) =
          u + ((X.vertices.eraseIdx (max v v')).eraseIdx (min v v')).length
        rw [hlen, shiftDown_pair, hXv, if_pos (by omega), if_pos (by omega)]
        omega
      · exact congrArg (fun n => End.cap (c + n)) zC.symm
    dsimp only [Function.comp_def, rightEdge]
    rw [key, key]
  · change Z.loops ++ _ = W.loops
    rw [b4]
  · change Z.chords = W.chords
    rw [zH, wH]

/-- A blank diagram stays blank under wenjugation. -/
theorem Diagram.IsBlank.wenjugate (hf : f.IsBlank) : (WFoamB.wenjugate f).IsBlank := by
  obtain ⟨h1, h2, h3⟩ := hf
  refine ⟨(valid_wenjugate f).2 h1, ?_, h3⟩
  change f.chords.map not = []
  rw [h2]
  rfl

end WFoamB
