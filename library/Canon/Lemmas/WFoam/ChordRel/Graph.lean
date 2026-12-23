import Canon.Lemmas.WFoam.ChordRel.Stable
import Canon.Lemmas.WFoam.SKTG.Skeleton

/-!
# Chord diagrams over the operations on graphs

The chord diagrams that an operation makes of a chord diagram lie over the graph that the
operation makes of its skeleton, so an operation takes a graph with one or two ends and without
caps and wens to such a graph.

## Main results

* `WFoamB.ChordRel.skeleton_of_mem_chordUnary`, `WFoamB.ChordRel.exists_mem_chordUnary`.
* `WFoamB.ChordRel.isChordDiagram_graphUnary`, `WFoamB.ChordRel.isChordDiagram_glue_graph`.
-/

namespace WFoamB.ChordRel

open Diagram SKTG ArrowFlow ChordSpace

/-- The wens of a word without wens. -/
theorem wens_eq_nil {w : List Mark} (h : Mark.wen ∉ w) : wens w = [] :=
  List.filter_eq_nil_iff.2 fun x hx => by simpa using fun e : x = Mark.wen => h (e ▸ hx)

/-- The two words into which a word is split consist of its marks. -/
theorem mem_of_mem_splitWord : ∀ (w : List Mark) {p : List Mark × List Mark},
    p ∈ ArrowOp.splitWord w → (∀ x ∈ p.1, x ∈ w) ∧ ∀ x ∈ p.2, x ∈ w
  | [], p, h => by
    rw [ArrowOp.splitWord, List.mem_singleton] at h
    simp [h]
  | x :: w, p, h => by
    rw [ArrowOp.splitWord] at h
    split_ifs at h
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 h
      obtain ⟨h1, h2⟩ := mem_of_mem_splitWord w hq
      constructor <;> intro y hy <;> simp only [List.mem_cons] at hy ⊢ <;> grind
    · obtain ⟨q, hq, hp⟩ := List.mem_flatMap.1 h
      obtain ⟨h1, h2⟩ := mem_of_mem_splitWord w hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> constructor <;> intro y hy <;>
        simp only [List.mem_cons] at hy ⊢ <;> grind

/-- A word can be split. -/
theorem splitWord_ne_nil : ∀ w : List Mark, ArrowOp.splitWord w ≠ []
  | [] => by simp [ArrowOp.splitWord]
  | x :: w => by
    obtain ⟨q, hq⟩ := List.exists_mem_of_ne_nil _ (splitWord_ne_nil w)
    intro e
    rw [ArrowOp.splitWord] at e
    split_ifs at e
    · simp [List.map_eq_nil_iff.1 e] at hq
    · simpa using List.flatMap_eq_nil_iff.1 e q hq

/-- An operation with two inputs gives back the first input when the two do not fit it. -/
theorem glue_of_not_fits (j : Op₂) {T S : Diagram Unit} (h : ¬Fits j T S) : glue j T S = T := by
  rcases j with (ε | k) | u | ⟨ε | k, sg⟩
  · show SKTG.insert ε T S = T
    unfold SKTG.insert
    cases e : T.strandAt ε with
    | none => rfl
    | some s => exact if_neg fun hS => h ⟨by rw [e]; rfl, hS⟩
  · show insertLoop k T S = T
    unfold insertLoop
    cases e : T.loops[k]? with
    | none => rfl
    | some w => exact if_neg fun hS => h ⟨(List.getElem?_eq_some_iff.1 e).1, hS⟩
  · exact if_neg h
  · show stick ε sg T S = T
    unfold stick
    cases e : T.strandAt ε with
    | none => rfl
    | some s => exact if_neg fun hS => h ⟨by rw [e]; rfl, hS⟩
  · show stickLoop k sg T S = T
    unfold stickLoop
    cases e : T.loops[k]? with
    | none => rfl
    | some w => exact if_neg fun hS => h ⟨(List.getElem?_eq_some_iff.1 e).1, hS⟩

/-- Every term of the unzip that starts at a vertex lies on the unzipped skeleton. -/
theorem skeleton_of_mem_chordUnzipFrom (v : ℕ) {d : Diagram Unit} (hd : IsChordDiagram d)
    {t : ℤ × Diagram Unit} (ht : t ∈ chordUnzipFrom v d) :
    (t.2.skeleton : Diagram Unit) = graphUnzipFrom v d.skeleton := by
  unfold chordUnzipFrom at ht
  unfold graphUnzipFrom
  rw [show (d.skeleton : Diagram Unit).strandFrom (End.leg v 0) =
    (d.strandFrom (End.leg v 0)).map (fun s => (s.1, wens s.2.1, s.2.2)) from
      strandFrom_reword _ _ d _]
  rcases hs : d.strandFrom (End.leg v 0) with _ | ⟨a, w, i | ⟨v', l⟩ | c⟩
  · simp only [hs, List.mem_singleton] at ht
    rw [ht]
    rfl
  · simp only [hs, List.mem_singleton] at ht
    rw [ht]
    rfl
  · simp only [hs] at ht
    simp only [Option.map_some]
    by_cases h : l = 0 ∧ Unzippable v v' d
    · rw [if_pos h] at ht
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ht
      rw [if_pos (show l = 0 ∧ Unzippable v v' (d.skeleton : Diagram Unit) from
        ⟨h.1, (unzippable_skeleton v v' d).2 h.2⟩), SKTG.skeleton_unzipWith]
      have hw : Mark.wen ∉ w := fun hw => hd.2.2.1 <|
        Diagram.mem_marks.2 (Or.inl ⟨_, List.mem_of_find?_eq_some hs, hw⟩)
      have hp' := mem_of_mem_splitWord _ hp
      rw [wens_eq_nil fun h' => hw (hp'.1 _ h'), wens_eq_nil fun h' => hw (hp'.2 _ h'),
        wens_eq_nil hw]
    · rw [if_neg h, List.mem_singleton] at ht
      rw [if_neg fun g => h ⟨g.1, (unzippable_skeleton v v' d).1 g.2⟩, ht]
  · simp only [hs, List.mem_singleton] at ht
    rw [ht]
    rfl

/-- Every term of an operation with one input lies on the skeleton that the operation makes of
the skeleton of the diagram. -/
theorem skeleton_of_mem_chordUnary (i : Op₁) {d : Diagram Unit} (hd : IsChordDiagram d)
    {t : ℤ × Diagram Unit} (ht : t ∈ chordUnary i d) :
    (t.2.skeleton : Diagram Unit) = graphUnary i d.skeleton := by
  rcases i with (ε | k) | ε
  · change t ∈ chordSwitch ε d at ht
    change _ = switchWith id ε (d.skeleton : Diagram Unit)
    rw [← SKTG.skeleton_switchWith (flip := id) hd.1.1]
    unfold chordSwitch at ht
    unfold switchWith
    split at ht <;> rw [List.mem_singleton] at ht <;> subst ht <;> simp [*, switchWith]
  · change t ∈ chordSwitchLoop k d at ht
    change _ = switchLoop id k (d.skeleton : Diagram Unit)
    rw [← SKTG.skeleton_switchLoop (flip := id) k d]
    unfold chordSwitchLoop at ht
    unfold switchLoop
    split at ht <;> rw [List.mem_singleton] at ht <;> subst ht <;> simp [*, switchLoop]
  · change t ∈ chordUnzip ε d at ht
    change _ = graphUnzip ε (d.skeleton : Diagram Unit)
    rcases ε with i | ⟨v, l⟩ | c
    · simp only [chordUnzip, List.mem_singleton] at ht
      rw [ht]
      rfl
    · simp only [chordUnzip] at ht
      simp only [graphUnzip]
      by_cases hl : l = 0
      · rw [if_pos hl] at ht
        rw [if_pos hl, skeleton_reword d, strandFrom_reword, strandInto_reword]
        rcases hf : d.strandFrom (End.leg v 0) with _ | s
        · rcases hi : d.strandInto (End.leg v 0) with _ | ⟨j | ⟨v', l'⟩ | c, w, e⟩
          · simp only [hf, hi, List.mem_singleton] at ht
            rw [ht]
            rfl
          · simp only [hf, hi, List.mem_singleton] at ht
            rw [ht]
            rfl
          · simp only [hf, hi] at ht
            simp only [Option.map_none, Option.map_some]
            split_ifs at ht ⊢
            · rw [skeleton_of_mem_chordUnzipFrom v' hd ht, skeleton_reword]
            · rw [List.mem_singleton.1 ht]
              rfl
          · simp only [hf, hi, List.mem_singleton] at ht
            rw [ht]
            rfl
        · simp only [hf] at ht
          simp only [Option.map_some]
          rw [skeleton_of_mem_chordUnzipFrom v hd ht, skeleton_reword]
      · rw [if_neg hl, List.mem_singleton] at ht
        rw [if_neg hl, ht]
    · simp only [chordUnzip, List.mem_singleton] at ht
      rw [ht]
      rfl

/-- An operation with one input has a term on every chord diagram. -/
theorem exists_mem_chordUnary (i : Op₁) (d : Diagram Unit) : ∃ t, t ∈ chordUnary i d :=
  List.exists_mem_of_ne_nil _ (by
      intro e
      rcases i with (ε | k) | ε
      · simp only [chordUnary, chordSwitch] at e
        split at e <;> simp at e
      · simp only [chordUnary, chordSwitchLoop] at e
        split at e <;> simp at e
      · simp only [chordUnary, chordUnzip, chordUnzipFrom] at e
        split at e <;> try split_ifs at e
        all_goals try split at e
        all_goals try split_ifs at e
        all_goals try split at e
        all_goals try split_ifs at e
        all_goals first
          | (simp at e; done)
          | exact splitWord_ne_nil _ (List.map_eq_nil_iff.1 e))

/-- An operation with one input takes the skeleton of a chord diagram to the skeleton of one. -/
theorem isChordDiagram_graphUnary (i : Op₁) {d : Diagram Unit} (hd : IsChordDiagram d) :
    IsChordDiagram (graphUnary i d.skeleton) := by
  obtain ⟨t, ht⟩ := exists_mem_chordUnary i d
  rw [← skeleton_of_mem_chordUnary i hd ht]
  exact isChordDiagram_skeleton (isChordDiagram_of_mem_chordUnary i hd ht)

/-- An operation with two inputs takes two chord diagrams to a chord diagram, whether they fit
it or not. -/
theorem isChordDiagram_glue_graph (j : Op₂) {a b : Diagram Unit} (ha : IsChordDiagram a)
    (hb : IsChordDiagram b) : IsChordDiagram (glue j a b) := by
  by_cases h : Fits j a b
  · exact isChordDiagram_glue j ha hb h
  · rw [glue_of_not_fits j h]
    exact ha

end WFoamB.ChordRel
