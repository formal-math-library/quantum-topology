/-
The relations of arrow diagrams under disjoint union with a valid diagram.
-/
import Canon.Lemmas.WFoam.RelSpan.Frame
import Canon.Lemmas.WFoam.ArrowCoproductJuxt

/-!
# The relations of arrow diagrams under disjoint union

The subspace divided out in the space of arrow diagrams on foam skeleta
(`WFoamB.ArrowSpace.ideal`) is the smallest subspace that contains the relations of
`WFoamB.ArrowRel` and is stable under disjoint union, under the wiring diagrams and under the
auxiliary operations (`WFoamB.ArrowSpace.Stable`).  This file proves the first part of the
stability of the linear span of the relations itself: the disjoint union with a diagram, on
either side, carries a combination of relations to a combination of relations.

A relation is read in a valid diagram `d`; its terms are obtained from `d` by moving marks
along the words of its edges and closed components.  The disjoint union with a diagram `A`
puts `d` in a *context* (`WFoamB.Diagram.Context`): the ends, vertices, caps, chords, edges and
closed components of `A` are added, numbered before or after those of `d`, and those of `d` are
renamed.  A context that is *clean* (`WFoamB.Diagram.Context.IsClean`: it keeps valid diagrams
valid and uses none of the new names of the arrow ends, of the legs of the vertices and of the
caps of `d`) carries each term of a relation on `d` to the corresponding term of the same
relation on `d` in the context.  The only relation which is not carried to a relation is W²,
which removes the first two neighbouring wens of every word, those of the context included;
there the two images have the same words once their wens are cancelled.

## Main results

* `WFoamB.ArrowSpace.lmapDomain_put_mem_span`: a family of clean contexts carries relations to
  combinations of relations.
* `WFoamB.ArrowSpace.lmapDomain_juxt_left_mem_span`,
  `WFoamB.ArrowSpace.lmapDomain_juxt_right_mem_span`: the disjoint union of diagrams with a
  valid diagram, term by term, keeps the span of the relations.
* `WFoamB.ArrowSpace.juxtLin_single_mem_span_arrowRel`,
  `WFoamB.ArrowSpace.juxtLin_mem_span_arrowRel_single`: the first two clauses of
  `WFoamB.ArrowSpace.Stable` for the span of the relations.
-/

namespace WFoamB

open Diagram

/-- Removing the first two neighbouring wens of a word does not change the word with its wens
cancelled. -/
theorem Mark.cancelWens_dropWens (w : List Mark) :
    Mark.cancelWens (dropWens w) = Mark.cancelWens w := by
  rcases OneArrow.dropWens_cases w with e | ⟨p, r, hw, e⟩
  · rw [e]
  · rw [e, hw]
    exact (Mark.cancelWensAux_append_wen_wen p false r).symm

namespace Diagram

variable {σ : Type}

/-- The cyclic words of a list of words, in the form in which they occur in the equality of
diagrams on a skeleton. -/
theorem cycles_eq (L : List (List Mark)) :
    List.map (fun (w : Cycle Mark) => w) (L >>= fun a => pure (a : Cycle Mark)) =
      L.map fun w : List Mark => (w : Cycle Mark) := by
  induction L with
  | nil => rfl
  | cons w L ih =>
    change (w : Cycle Mark) :: _ = (w : Cycle Mark) :: _
    exact congrArg _ ih

/-- Exchanging two neighbouring marks commutes with an injective renaming of the marks. -/
theorem swapAdj_map {g : Mark → Mark} (hg : Function.Injective g) (x y : Mark) :
    ∀ w : List Mark, swapAdj (g x) (g y) (w.map g) = (swapAdj x y w).map g
  | [] => rfl
  | [_] => rfl
  | a :: b :: t => by
    rw [List.map_cons, List.map_cons, swapAdj, swapAdj]
    by_cases h : a = x ∧ b = y
    · rw [if_pos h, if_pos ⟨congrArg g h.1, congrArg g h.2⟩]
      rfl
    · rw [if_neg h, if_neg fun h' => h ⟨hg h'.1, hg h'.2⟩, List.map_cons,
        ← swapAdj_map hg x y (b :: t)]
      rfl

/-- Removing the first two neighbouring wens commutes with an injective renaming of the marks
that keeps the wen. -/
theorem dropWens_map {g : Mark → Mark} (hg : Function.Injective g)
    (hw : g Mark.wen = Mark.wen) : ∀ w : List Mark, dropWens (w.map g) = (dropWens w).map g
  | [] => rfl
  | [_] => rfl
  | a :: b :: t => by
    rw [List.map_cons, List.map_cons, dropWens, dropWens]
    by_cases h : a = Mark.wen ∧ b = Mark.wen
    · rw [if_pos h, if_pos ⟨by rw [h.1, hw], by rw [h.2, hw]⟩]
    · rw [if_neg h, if_neg fun h' => h ⟨hg (h'.1.trans hw.symm), hg (h'.2.trans hw.symm)⟩,
        List.map_cons, ← dropWens_map hg hw (b :: t)]
      rfl

/-- Changing the type of a vertex that is listed after the vertices of a first list. -/
theorem modify_append_add (f : Bool → Bool) (l₁ l : List Bool) (i : ℕ) :
    (l₁ ++ l).modify (i + l₁.length) f = l₁ ++ l.modify i f := by
  induction l₁ with
  | nil => rfl
  | cons a l₁ ih =>
    rw [List.cons_append, List.length_cons, ← Nat.add_assoc, List.modify_succ_cons, ih,
      List.cons_append]

/-- Changing the type of a vertex of a first list of vertices. -/
theorem modify_append_of_lt (f : Bool → Bool) (l₂ : List Bool) :
    ∀ (l : List Bool) (i : ℕ), i < l.length → (l ++ l₂).modify i f = l.modify i f ++ l₂
  | [], i, h => absurd h (Nat.not_lt_zero i)
  | a :: l, 0, _ => rfl
  | a :: l, i + 1, h => by
    rw [List.cons_append, List.modify_succ_cons, List.modify_succ_cons,
      modify_append_of_lt f l₂ l i (Nat.lt_of_succ_lt_succ h), List.cons_append]

/-- What is put around a diagram: further tangle ends, vertices, caps, edges, closed components
and chords, numbered before (left) and after (right) those of the diagram. -/
structure Context (σ : Type) where
  /-- The number of tangle ends numbered before those of the diagram. -/
  endsL : ℕ
  /-- The number of tangle ends numbered after those of the diagram. -/
  endsR : ℕ
  /-- The types of the vertices numbered before those of the diagram. -/
  verticesL : List Bool
  /-- The types of the vertices numbered after those of the diagram. -/
  verticesR : List Bool
  /-- The number of caps numbered before those of the diagram. -/
  capsL : ℕ
  /-- The number of caps numbered after those of the diagram. -/
  capsR : ℕ
  /-- The edges listed before those of the diagram. -/
  strandsL : List Strand
  /-- The edges listed after those of the diagram. -/
  strandsR : List Strand
  /-- The closed components listed before those of the diagram. -/
  loopsL : List (List Mark)
  /-- The closed components listed after those of the diagram. -/
  loopsR : List (List Mark)
  /-- The chords numbered before those of the diagram. -/
  chordsL : List σ
  /-- The chords numbered after those of the diagram. -/
  chordsR : List σ

namespace Context

variable (Γ : Context σ)

/-- The name, in the context, of an end of the diagram. -/
def mapEnd : End → End :=
  End.map (· + Γ.endsL) (· + Γ.verticesL.length) (· + Γ.capsL)

/-- The name, in the context, of a mark of the diagram. -/
def mapMark : Mark → Mark :=
  Mark.map (· + Γ.chordsL.length)

/-- The words of the edges and of the closed components of the context. -/
def words : List (List Mark) :=
  (Γ.strandsL ++ Γ.strandsR).map (fun s => s.2.1) ++ (Γ.loopsL ++ Γ.loopsR)

/-- The diagram `d` in the context `Γ`. -/
def put (d : Diagram σ) : Diagram σ :=
  Diagram.mk (Γ.endsL + d.ends + Γ.endsR) (Γ.verticesL ++ d.vertices ++ Γ.verticesR)
    (Γ.capsL + d.caps + Γ.capsR)
    (Γ.strandsL ++
      d.strands.map (fun s => (Γ.mapEnd s.1, s.2.1.map Γ.mapMark, Γ.mapEnd s.2.2)) ++ Γ.strandsR)
    (Γ.loopsL ++ d.loops.map (List.map Γ.mapMark) ++ Γ.loopsR)
    (Γ.chordsL ++ d.chords ++ Γ.chordsR)

/-- The names in a context of different marks are different. -/
theorem mapMark_injective : Function.Injective Γ.mapMark :=
  Mark.map_injective (add_left_injective _)

/-- The names in a context of different ends are different. -/
theorem mapEnd_injective : Function.Injective Γ.mapEnd :=
  End.map_injective (add_left_injective _) (add_left_injective _) (add_left_injective _)

/-- The name in a context of a leg of a vertex. -/
theorem mapEnd_leg (v : ℕ) (l : Leg) :
    Γ.mapEnd (End.leg v l) = End.leg (v + Γ.verticesL.length) l := rfl

/-- The name in a context of a cap. -/
theorem mapEnd_cap (k : ℕ) : Γ.mapEnd (End.cap k) = End.cap (k + Γ.capsL) := rfl

/-- The name in a context of the tail of an arrow. -/
theorem mapMark_over (c : ℕ) : Γ.mapMark (Mark.over c) = Mark.over (c + Γ.chordsL.length) := rfl

/-- The name in a context of the head of an arrow. -/
theorem mapMark_under (c : ℕ) :
    Γ.mapMark (Mark.under c) = Mark.under (c + Γ.chordsL.length) := rfl

/-- The name in a context of the wen is the wen. -/
theorem mapMark_wen : Γ.mapMark Mark.wen = Mark.wen := rfl

/-- The edge of the diagram in the context: its ends and its marks are renamed. -/
def mapStrand (s : Strand) : Strand :=
  (Γ.mapEnd s.1, s.2.1.map Γ.mapMark, Γ.mapEnd s.2.2)

/-- The edges of a diagram in a context. -/
theorem strands_put (d : Diagram σ) :
    (Γ.put d).strands = Γ.strandsL ++ d.strands.map Γ.mapStrand ++ Γ.strandsR := rfl

/-- The closed components of a diagram in a context. -/
theorem loops_put (d : Diagram σ) :
    (Γ.put d).loops = Γ.loopsL ++ d.loops.map (List.map Γ.mapMark) ++ Γ.loopsR := rfl

/-- The chords of a diagram in a context. -/
theorem chords_put (d : Diagram σ) : (Γ.put d).chords = Γ.chordsL ++ d.chords ++ Γ.chordsR := rfl

/-- The vertices of a diagram in a context. -/
theorem vertices_put (d : Diagram σ) :
    (Γ.put d).vertices = Γ.verticesL ++ d.vertices ++ Γ.verticesR := rfl

/-- The number of caps of a diagram in a context. -/
theorem caps_put (d : Diagram σ) : (Γ.put d).caps = Γ.capsL + d.caps + Γ.capsR := rfl

/-- A change of the edges and of the closed components of a diagram, one by one, is the same
change of the diagram in a context, when the change in the context keeps the edges and the
closed components of the context. -/
theorem put_map {F F' : Strand → Strand} {G G' : List Mark → List Mark} (d : Diagram σ)
    (hL : ∀ s ∈ Γ.strandsL ++ Γ.strandsR, F' s = s)
    (hF : ∀ s ∈ d.strands, F' (Γ.mapStrand s) = Γ.mapStrand (F s))
    (hL' : ∀ w ∈ Γ.loopsL ++ Γ.loopsR, G' w = w)
    (hG : ∀ w ∈ d.loops, G' (w.map Γ.mapMark) = (G w).map Γ.mapMark) :
    Γ.put ((d.setStrands (d.strands.map F)).setLoops (d.loops.map G)) =
      ((Γ.put d).setStrands ((Γ.put d).strands.map F')).setLoops ((Γ.put d).loops.map G') := by
  have h1 : Γ.strandsL ++ (d.strands.map F).map Γ.mapStrand ++ Γ.strandsR =
      (Γ.strandsL ++ d.strands.map Γ.mapStrand ++ Γ.strandsR).map F' := by
    rw [List.map_append, List.map_append, List.map_map, List.map_map,
      List.map_congr_left fun s hs => hL s (List.mem_append_left _ hs),
      List.map_congr_left fun s hs => hL s (List.mem_append_right _ hs), List.map_id',
      List.map_id']
    exact congrArg (fun l => Γ.strandsL ++ l ++ Γ.strandsR)
      (List.map_congr_left fun s hs => (hF s hs).symm)
  have h2 : Γ.loopsL ++ (d.loops.map G).map (List.map Γ.mapMark) ++ Γ.loopsR =
      (Γ.loopsL ++ d.loops.map (List.map Γ.mapMark) ++ Γ.loopsR).map G' := by
    rw [List.map_append, List.map_append, List.map_map, List.map_map,
      List.map_congr_left fun w hw => hL' w (List.mem_append_left _ hw),
      List.map_congr_left fun w hw => hL' w (List.mem_append_right _ hw), List.map_id',
      List.map_id']
    exact congrArg (fun l => Γ.loopsL ++ l ++ Γ.loopsR)
      (List.map_congr_left fun w hw => (hG w hw).symm)
  show Diagram.mk _ _ _ (Γ.strandsL ++ (d.strands.map F).map Γ.mapStrand ++ Γ.strandsR)
    (Γ.loopsL ++ (d.loops.map G).map (List.map Γ.mapMark) ++ Γ.loopsR) _ = _
  rw [h1, h2]
  rfl

/-- A change of the edges of a diagram, one by one, is the same change of the diagram in a
context, when the change in the context keeps the edges of the context. -/
theorem put_mapStrands {F F' : Strand → Strand} (d : Diagram σ)
    (hL : ∀ s ∈ Γ.strandsL ++ Γ.strandsR, F' s = s)
    (hF : ∀ s ∈ d.strands, F' (Γ.mapStrand s) = Γ.mapStrand (F s)) :
    Γ.put (d.setStrands (d.strands.map F)) =
      (Γ.put d).setStrands ((Γ.put d).strands.map F') := by
  have h := Γ.put_map (G := id) (G' := id) d hL hF (fun _ _ => rfl) (fun _ _ => rfl)
  rw [List.map_id, List.map_id] at h
  exact h

/-- The word of an edge of a context is a word of the context. -/
theorem mem_words_of_mem_strands {s : Strand} (hs : s ∈ Γ.strandsL ++ Γ.strandsR) :
    s.2.1 ∈ Γ.words :=
  List.mem_append_left _ (List.mem_map.2 ⟨s, hs, rfl⟩)

/-- A closed component of a context is a word of the context. -/
theorem mem_words_of_mem_loops {w : List Mark} (hw : w ∈ Γ.loopsL ++ Γ.loopsR) : w ∈ Γ.words :=
  List.mem_append_right _ hw

/-- Replacing every mark by a word in a diagram and in the diagram in a context, when the marks
of the context are kept. -/
theorem put_bindMarks {f f' : Mark → List Mark} (d : Diagram σ)
    (hΓ : ∀ w ∈ Γ.words, ∀ x ∈ w, f' x = [x])
    (hf : ∀ x, f' (Γ.mapMark x) = (f x).map Γ.mapMark) :
    Γ.put (d.bindMarks f) = (Γ.put d).bindMarks f' := by
  have hw : ∀ w ∈ Γ.words, w.flatMap f' = w := fun w hw => by
    rw [List.flatMap_congr (hΓ w hw)]
    exact List.flatMap_singleton' w
  have hm : ∀ w : List Mark, (w.map Γ.mapMark).flatMap f' = (w.flatMap f).map Γ.mapMark :=
    fun w => by
      rw [List.flatMap_map, List.map_flatMap]
      exact List.flatMap_congr fun x _ => hf x
  refine Γ.put_map (F := fun s => (s.1, s.2.1.flatMap f, s.2.2))
    (F' := fun s => (s.1, s.2.1.flatMap f', s.2.2)) (G := fun w => w.flatMap f)
    (G' := fun w => w.flatMap f') d (fun s hs => ?_) (fun s _ => ?_)
    (fun w hwl => hw w (Γ.mem_words_of_mem_loops hwl)) (fun w _ => hm w)
  · show (s.1, s.2.1.flatMap f', s.2.2) = s
    rw [hw s.2.1 (Γ.mem_words_of_mem_strands hs)]
  · show (Γ.mapEnd s.1, (s.2.1.map Γ.mapMark).flatMap f', Γ.mapEnd s.2.2) = _
    rw [hm]
    rfl

/-- Renaming the marks of a diagram and of the diagram in a context, when the marks of the
context are kept. -/
theorem put_mapMarks {g g' : Mark → Mark} (d : Diagram σ)
    (hΓ : ∀ w ∈ Γ.words, ∀ x ∈ w, g' x = x)
    (hg : ∀ x ∈ d.marks, g' (Γ.mapMark x) = Γ.mapMark (g x)) :
    Γ.put (d.mapMarks g) = (Γ.put d).mapMarks g' := by
  have hw : ∀ w ∈ Γ.words, w.map g' = w := fun w hw => by
    rw [List.map_congr_left (hΓ w hw), List.map_id']
  have hm : ∀ w : List Mark, (∀ x ∈ w, x ∈ d.marks) →
      (w.map Γ.mapMark).map g' = (w.map g).map Γ.mapMark := fun w hwd => by
    rw [List.map_map, List.map_map]
    exact List.map_congr_left fun x hx => hg x (hwd x hx)
  refine Γ.put_map (F := fun s => (s.1, s.2.1.map g, s.2.2))
    (F' := fun s => (s.1, s.2.1.map g', s.2.2)) (G := fun w => w.map g)
    (G' := fun w => w.map g') d (fun s hs => ?_) (fun s hs => ?_)
    (fun w hwl => hw w (Γ.mem_words_of_mem_loops hwl))
    (fun w hwl => hm w fun x hx => mem_marks.2 (Or.inr ⟨w, hwl, hx⟩))
  · show (s.1, s.2.1.map g', s.2.2) = s
    rw [hw s.2.1 (Γ.mem_words_of_mem_strands hs)]
  · show (Γ.mapEnd s.1, (s.2.1.map Γ.mapMark).map g', Γ.mapEnd s.2.2) = _
    rw [hm s.2.1 fun x hx => mem_marks.2 (Or.inl ⟨s, hs, hx⟩)]
    rfl

/-- Changing the words of a diagram and of the diagram in a context, when the words of the
context are kept. -/
theorem put_mapWords {φ φ' : List Mark → List Mark} (d : Diagram σ)
    (hΓ : ∀ w ∈ Γ.words, φ' w = w)
    (hφ : ∀ w ∈ d.words, φ' (w.map Γ.mapMark) = (φ w).map Γ.mapMark) :
    Γ.put (d.mapWords φ) = (Γ.put d).mapWords φ' := by
  refine Γ.put_map (F := fun s => (s.1, φ s.2.1, s.2.2)) (F' := fun s => (s.1, φ' s.2.1, s.2.2))
    (G := φ) (G' := φ') d (fun s hs => ?_) (fun s hs => ?_)
    (fun w hw => hΓ w (Γ.mem_words_of_mem_loops hw))
    (fun w hw => hφ w (List.mem_append_right _ hw))
  · show (s.1, φ' s.2.1, s.2.2) = s
    rw [hΓ s.2.1 (Γ.mem_words_of_mem_strands hs)]
  · show (Γ.mapEnd s.1, φ' (s.2.1.map Γ.mapMark), Γ.mapEnd s.2.2) = _
    rw [hφ s.2.1 (List.mem_append_left _ (List.mem_map.2 ⟨s, hs, rfl⟩))]
    rfl

/-- A change of the words of a diagram that is undone by a change of the renamed words does
not change what the latter gives for the diagram in a context. -/
theorem mapWords_put_mapWords {φ ψ : List Mark → List Mark} (d : Diagram σ)
    (h : ∀ w ∈ d.words, φ ((ψ w).map Γ.mapMark) = φ (w.map Γ.mapMark)) :
    (Γ.put (d.mapWords ψ)).mapWords φ = (Γ.put d).mapWords φ := by
  have h1 : (Γ.strandsL ++ (d.strands.map fun s => (s.1, ψ s.2.1, s.2.2)).map Γ.mapStrand ++
      Γ.strandsR).map (fun s => (s.1, φ s.2.1, s.2.2)) =
      (Γ.strandsL ++ d.strands.map Γ.mapStrand ++ Γ.strandsR).map
        (fun s => (s.1, φ s.2.1, s.2.2)) := by
    rw [List.map_append, List.map_append, List.map_append, List.map_append, List.map_map,
      List.map_map, List.map_map]
    refine congrArg (fun l => _ ++ l ++ _) (List.map_congr_left fun s hs => ?_)
    show (Γ.mapEnd s.1, φ ((ψ s.2.1).map Γ.mapMark), Γ.mapEnd s.2.2) =
      (Γ.mapEnd s.1, φ (s.2.1.map Γ.mapMark), Γ.mapEnd s.2.2)
    rw [h s.2.1 (List.mem_append_left _ (List.mem_map.2 ⟨s, hs, rfl⟩))]
  have h2 : (Γ.loopsL ++ (d.loops.map ψ).map (List.map Γ.mapMark) ++ Γ.loopsR).map φ =
      (Γ.loopsL ++ d.loops.map (List.map Γ.mapMark) ++ Γ.loopsR).map φ := by
    rw [List.map_append, List.map_append, List.map_append, List.map_append, List.map_map,
      List.map_map, List.map_map]
    refine congrArg (fun l => _ ++ l ++ _) (List.map_congr_left fun w hw => ?_)
    exact h w (List.mem_append_right _ hw)
  show Diagram.mk _ _ _ ((Γ.strandsL ++
      (d.strands.map fun s => (s.1, ψ s.2.1, s.2.2)).map Γ.mapStrand ++ Γ.strandsR).map
        (fun s => (s.1, φ s.2.1, s.2.2)))
    ((Γ.loopsL ++ (d.loops.map ψ).map (List.map Γ.mapMark) ++ Γ.loopsR).map φ) _ = _
  rw [h1, h2]
  rfl

/-- Putting a mark next to an end of a diagram and of the diagram in a context, when the end
is not an end of an edge of the context. -/
theorem put_insertAt (ε : End) (x : Mark) (d : Diagram σ)
    (hΓ : ∀ s ∈ Γ.strandsL ++ Γ.strandsR, s.1 ≠ Γ.mapEnd ε ∧ s.2.2 ≠ Γ.mapEnd ε) :
    Γ.put (insertAt ε x d) = insertAt (Γ.mapEnd ε) (Γ.mapMark x) (Γ.put d) := by
  refine Γ.put_mapStrands d (fun s hs => ?_) (fun s _ => ?_)
  · rw [if_neg (hΓ s hs).1, if_neg (hΓ s hs).2]
  · show (if Γ.mapEnd s.1 = Γ.mapEnd ε then _ else if Γ.mapEnd s.2.2 = Γ.mapEnd ε then _ else _) =
      Γ.mapStrand (if s.1 = ε then _ else if s.2.2 = ε then _ else _)
    by_cases h1 : s.1 = ε
    · rw [if_pos h1, if_pos (congrArg Γ.mapEnd h1)]
      rfl
    · rw [if_neg h1, if_neg fun h => h1 (Γ.mapEnd_injective h)]
      by_cases h2 : s.2.2 = ε
      · rw [if_pos h2, if_pos (congrArg Γ.mapEnd h2)]
        show (_, s.2.1.map Γ.mapMark ++ [Γ.mapMark x], _) = (_, (s.2.1 ++ [x]).map Γ.mapMark, _)
        rw [List.map_append]
        rfl
      · rw [if_neg h2, if_neg fun h => h2 (Γ.mapEnd_injective h)]

/-- Removing the mark next to an end of a diagram and of the diagram in a context, when the
end is not an end of an edge of the context. -/
theorem put_dropAt (ε : End) (d : Diagram σ)
    (hΓ : ∀ s ∈ Γ.strandsL ++ Γ.strandsR, s.1 ≠ Γ.mapEnd ε ∧ s.2.2 ≠ Γ.mapEnd ε) :
    Γ.put (dropAt ε d) = dropAt (Γ.mapEnd ε) (Γ.put d) := by
  refine Γ.put_mapStrands d (fun s hs => ?_) (fun s _ => ?_)
  · rw [if_neg (hΓ s hs).1, if_neg (hΓ s hs).2]
  · show (if Γ.mapEnd s.1 = Γ.mapEnd ε then _ else if Γ.mapEnd s.2.2 = Γ.mapEnd ε then _ else _) =
      Γ.mapStrand (if s.1 = ε then _ else if s.2.2 = ε then _ else _)
    by_cases h1 : s.1 = ε
    · rw [if_pos h1, if_pos (congrArg Γ.mapEnd h1)]
      show (_, (s.2.1.map Γ.mapMark).tail, _) = (_, s.2.1.tail.map Γ.mapMark, _)
      rw [List.map_tail]
      rfl
    · rw [if_neg h1, if_neg fun h => h1 (Γ.mapEnd_injective h)]
      by_cases h2 : s.2.2 = ε
      · rw [if_pos h2, if_pos (congrArg Γ.mapEnd h2)]
        show (_, (s.2.1.map Γ.mapMark).dropLast, _) = (_, s.2.1.dropLast.map Γ.mapMark, _)
        rw [List.map_dropLast]
        rfl
      · rw [if_neg h2, if_neg fun h => h2 (Γ.mapEnd_injective h)]

/-- Changing the types of the vertices of a diagram and of the diagram in a context. -/
theorem put_setVertices (d : Diagram σ) (vs : List Bool) :
    Γ.put (d.setVertices vs) = (Γ.put d).setVertices (Γ.verticesL ++ vs ++ Γ.verticesR) := rfl

/-- The direction of an end of a diagram is its direction in the diagram in a context, when no
edge of the context stops at the end. -/
theorem isOut_put (ε : End) (d : Diagram σ)
    (hΓ : ∀ s ∈ Γ.strandsL ++ Γ.strandsR, s.2.2 ≠ Γ.mapEnd ε) :
    (Γ.put d).isOut (Γ.mapEnd ε) = d.isOut ε := by
  rw [Bool.eq_iff_iff]
  unfold isOut strandInto
  rw [List.find?_isSome, List.find?_isSome, strands_put]
  constructor
  · rintro ⟨s, hs, h⟩
    rw [decide_eq_true_eq] at h
    rcases List.mem_append.1 hs with hs | hs
    · rcases List.mem_append.1 hs with hs | hs
      · exact absurd h (hΓ s (List.mem_append_left _ hs))
      · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hs
        exact ⟨t, ht, decide_eq_true (Γ.mapEnd_injective h)⟩
    · exact absurd h (hΓ s (List.mem_append_right _ hs))
  · rintro ⟨s, hs, h⟩
    rw [decide_eq_true_eq] at h
    exact ⟨Γ.mapStrand s, List.mem_append_left _ (List.mem_append_right _
      (List.mem_map.2 ⟨s, hs, rfl⟩)), decide_eq_true (congrArg Γ.mapEnd h)⟩

/-- The name in a context of a mark of a diagram is a mark of the diagram in the context. -/
theorem mem_marks_put {x : Mark} {d : Diagram σ} (h : x ∈ d.marks) :
    Γ.mapMark x ∈ (Γ.put d).marks := by
  rcases mem_marks.1 h with ⟨s, hs, hx⟩ | ⟨w, hw, hx⟩
  · exact mem_marks.2 (Or.inl ⟨Γ.mapStrand s, List.mem_append_left _ (List.mem_append_right _
      (List.mem_map.2 ⟨s, hs, rfl⟩)), List.mem_map.2 ⟨x, hx, rfl⟩⟩)
  · exact mem_marks.2 (Or.inr ⟨w.map Γ.mapMark, List.mem_append_left _ (List.mem_append_right _
      (List.mem_map.2 ⟨w, hw, rfl⟩)), List.mem_map.2 ⟨x, hx, rfl⟩⟩)

/-- The name in a context of an arrow end is not the wen. -/
theorem mapMark_ne_wen {x : Mark} (h : x ≠ Mark.wen) : Γ.mapMark x ≠ Mark.wen :=
  fun e => h (Γ.mapMark_injective e)

/-- A mark next to an end of a diagram is next to this end in the diagram in a context. -/
theorem nextTo_put {x : Mark} {ε : End} {d : Diagram σ} (h : NextTo x ε d) :
    NextTo (Γ.mapMark x) (Γ.mapEnd ε) (Γ.put d) := by
  obtain ⟨s, hs, h⟩ := h
  refine ⟨Γ.mapStrand s, List.mem_append_left _ (List.mem_append_right _
    (List.mem_map.2 ⟨s, hs, rfl⟩)), ?_⟩
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine Or.inl ⟨congrArg Γ.mapEnd h1, ?_⟩
    show (s.2.1.map Γ.mapMark).head? = _
    rw [List.head?_map, h2]
    rfl
  · refine Or.inr ⟨congrArg Γ.mapEnd h1, ?_⟩
    show (s.2.1.map Γ.mapMark).getLast? = _
    rw [List.getLast?_map, h2]
    rfl

/-- A mark immediately before another one in a diagram is immediately before it in the diagram
in a context. -/
theorem before_put {x y : Mark} {d : Diagram σ} (h : Before x y d) :
    Before (Γ.mapMark x) (Γ.mapMark y) (Γ.put d) := by
  obtain ⟨w, hw, h⟩ := h
  refine ⟨w.map Γ.mapMark, ?_, h.map Γ.mapMark⟩
  rcases List.mem_append.1 hw with hw | hw
  · obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hw
    exact List.mem_append_left _ (List.mem_map.2 ⟨Γ.mapStrand s, List.mem_append_left _
      (List.mem_append_right _ (List.mem_map.2 ⟨s, hs, rfl⟩)), rfl⟩)
  · exact List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _
      (List.mem_map.2 ⟨w, hw, rfl⟩)))

/-- Two diagrams that are equal as diagrams on a skeleton stay so in a context. -/
theorem same_put {d d' : Diagram σ} (h : Same d d') : Same (Γ.put d) (Γ.put d') := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · show Γ.endsL + d'.ends + Γ.endsR = Γ.endsL + d.ends + Γ.endsR
    rw [h1]
  · show Γ.verticesL ++ d'.vertices ++ Γ.verticesR = Γ.verticesL ++ d.vertices ++ Γ.verticesR
    rw [h2]
  · show Γ.capsL + d'.caps + Γ.capsR = Γ.capsL + d.caps + Γ.capsR
    rw [h3]
  · show Γ.chordsL ++ d'.chords ++ Γ.chordsR = Γ.chordsL ++ d.chords ++ Γ.chordsR
    rw [h4]
  · rw [strands_put, strands_put]
    exact ((h5.map _).append_left _).append_right _
  · rw [cycles_eq, cycles_eq] at h6 ⊢
    rw [loops_put, loops_put, List.map_append, List.map_append, List.map_append, List.map_append,
      List.map_map, List.map_map]
    refine (List.Perm.append_left _ ?_).append_right _
    have e : ∀ l : List (List Mark),
        l.map ((fun w : List Mark => (w : Cycle Mark)) ∘ List.map Γ.mapMark) =
          (l.map fun w : List Mark => (w : Cycle Mark)).map (Cycle.map Γ.mapMark) := fun l => by
      rw [List.map_map]
      rfl
    rw [e, e]
    exact h6.map _

/-- Removing a mark from a diagram and from the diagram in a context, when the context does
not carry its name. -/
theorem put_bindMarks_remove (d : Diagram σ) {m : Mark} (h : ∀ w ∈ Γ.words, Γ.mapMark m ∉ w) :
    Γ.put (d.bindMarks fun e => if e = m then [] else [e]) =
      (Γ.put d).bindMarks fun e => if e = Γ.mapMark m then [] else [e] := by
  refine Γ.put_bindMarks d (fun w hw x hx => ?_) (fun x => ?_)
  · rw [if_neg fun e : x = Γ.mapMark m => h w hw (e ▸ hx)]
  · by_cases hx : x = m
    · rw [if_pos (congrArg Γ.mapMark hx), if_pos hx]
      rfl
    · rw [if_neg fun e => hx (Γ.mapMark_injective e), if_neg hx]
      rfl

/-- Exchanging two neighbouring marks in a diagram and in the diagram in a context, when the
context does not carry the name of the second one. -/
theorem put_mapWords_swapAdj (d : Diagram σ) (x : Mark) {y : Mark}
    (h : ∀ w ∈ Γ.words, Γ.mapMark y ∉ w) :
    Γ.put (d.mapWords (swapAdj x y)) =
      (Γ.put d).mapWords (swapAdj (Γ.mapMark x) (Γ.mapMark y)) :=
  Γ.put_mapWords d (fun w hw => ArrowFlow.swapAdj_of_not_mem _ _ w (h w hw))
    fun w _ => swapAdj_map Γ.mapMark_injective x y w

end Context

namespace Context

open ArrowRel

variable (Γ : Context Unit)

/-- Moving a mark next to another one in a diagram and in the diagram in a context, when the
context does not carry the names of the two marks. -/
theorem put_reattach (d : Diagram Unit) {m m' : Mark} (b : Bool)
    (h1 : ∀ w ∈ Γ.words, Γ.mapMark m ∉ w) (h2 : ∀ w ∈ Γ.words, Γ.mapMark m' ∉ w) :
    Γ.put (reattach d m m' b) = reattach (Γ.put d) (Γ.mapMark m) (Γ.mapMark m') b := by
  unfold reattach
  refine Γ.put_bindMarks d (fun w hw x hx => ?_) (fun x => ?_)
  · rw [if_neg fun e : x = Γ.mapMark m => h1 w hw (e ▸ hx),
      if_neg fun e : x = Γ.mapMark m' => h2 w hw (e ▸ hx)]
  · by_cases hx : x = m
    · rw [if_pos (congrArg Γ.mapMark hx), if_pos hx]
      rfl
    · rw [if_neg fun e => hx (Γ.mapMark_injective e), if_neg hx]
      by_cases hx' : x = m'
      · rw [if_pos (congrArg Γ.mapMark hx'), if_pos hx']
        cases b <;> rfl
      · rw [if_neg fun e => hx' (Γ.mapMark_injective e), if_neg hx']
        rfl

/-- A wen relation that keeps the sign does not change the size of a diagram. -/
theorem size_eq_of_mem_wenMoves {d d' : Diagram Unit} (h : d' ∈ wenMoves d) :
    d'.ends = d.ends ∧ d'.vertices.length = d.vertices.length ∧ d'.caps = d.caps ∧
      d'.chords.length = d.chords.length := by
  unfold wenMoves at h
  rcases List.mem_append.1 h with h | h
  · rcases List.mem_append.1 h with h | h
    · rcases List.mem_append.1 h with h | h
      · obtain ⟨c, -, rfl⟩ := List.mem_map.1 h
        exact ⟨rfl, rfl, rfl, rfl⟩
      · rw [List.mem_singleton.1 h]
        exact ⟨rfl, rfl, rfl, rfl⟩
    · obtain ⟨k, -, hsome⟩ := List.mem_filterMap.1 h
      by_cases hn : NextTo Mark.wen (End.cap k) d
      · rw [if_pos hn] at hsome
        cases hsome
        exact ⟨rfl, rfl, rfl, rfl⟩
      · rw [if_neg hn] at hsome
        cases hsome
  · obtain ⟨v, -, hsome⟩ := List.mem_filterMap.1 h
    by_cases hn : NextTo Mark.wen (End.leg v 0) d ∧
        NextTo Mark.wen (End.leg v 1) (dropAt (End.leg v 0) d) ∧
        NextTo Mark.wen (End.leg v 2) (dropAt (End.leg v 1) (dropAt (End.leg v 0) d))
    · rw [if_pos hn] at hsome
      cases hsome
      exact ⟨rfl, List.length_modify _ _ _, rfl, rfl⟩
    · rw [if_neg hn] at hsome
      cases hsome

/-- The relation FR for a tail does not change the size of a diagram. -/
theorem size_eq_of_mem_wenTailMoves {d d' : Diagram Unit} (h : d' ∈ wenTailMoves d) :
    d'.ends = d.ends ∧ d'.vertices.length = d.vertices.length ∧ d'.caps = d.caps ∧
      d'.chords.length = d.chords.length := by
  unfold wenTailMoves at h
  obtain ⟨c, -, hsome⟩ := List.mem_filterMap.1 h
  by_cases hb : Before Mark.wen (Mark.over c) d
  · rw [if_pos hb] at hsome
    cases hsome
    exact ⟨rfl, rfl, rfl, rfl⟩
  · rw [if_neg hb] at hsome
    cases hsome

/-- The context `Γ` is clean for the diagrams with `ne` tangle ends, `nv` vertices, `nc` caps
and `nch` chords: it makes a valid diagram of each valid one of them, and it uses none of the
names that it gives to their arrow ends, to the legs of their vertices and to their caps. -/
structure IsClean (ne nv nc nch : ℕ) : Prop where
  /-- A valid diagram of this size is valid in the context. -/
  valid : ∀ d : Diagram Unit, d.Valid → d.ends = ne → d.vertices.length = nv → d.caps = nc →
    d.chords.length = nch → (Γ.put d).Valid
  /-- The context does not carry the names of the tails of the arrows. -/
  over_notMem : ∀ c < nch, ∀ w ∈ Γ.words, Γ.mapMark (Mark.over c) ∉ w
  /-- The context does not carry the names of the heads of the arrows. -/
  under_notMem : ∀ c < nch, ∀ w ∈ Γ.words, Γ.mapMark (Mark.under c) ∉ w
  /-- No edge of the context has an end at the name of a leg of a vertex. -/
  leg_ne : ∀ v < nv, ∀ l, ∀ s ∈ Γ.strandsL ++ Γ.strandsR,
    s.1 ≠ Γ.mapEnd (End.leg v l) ∧ s.2.2 ≠ Γ.mapEnd (End.leg v l)
  /-- No edge of the context has an end at the name of a cap. -/
  cap_ne : ∀ k < nc, ∀ s ∈ Γ.strandsL ++ Γ.strandsR,
    s.1 ≠ Γ.mapEnd (End.cap k) ∧ s.2.2 ≠ Γ.mapEnd (End.cap k)

variable {Γ} {d : Diagram Unit}

/-- A clean context does not carry the name of an arrow end of a valid diagram. -/
theorem IsClean.notMem (hΓ : Γ.IsClean d.ends d.vertices.length d.caps d.chords.length)
    (hd : d.Valid) {m : Mark} (hm : m ∈ d.marks) (hw : m ≠ Mark.wen) :
    ∀ w ∈ Γ.words, Γ.mapMark m ∉ w := by
  rcases ArrowFlow.mark_cases m with ⟨c, rfl⟩ | ⟨c, rfl⟩ | rfl
  · exact hΓ.over_notMem c (hd.chord_lt hm rfl)
  · exact hΓ.under_notMem c (hd.chord_lt hm rfl)
  · exact absurd rfl hw

/-- The terms of a TC relation in a clean context. -/
theorem IsClean.map_tcTerms (hΓ : Γ.IsClean d.ends d.vertices.length d.caps d.chords.length)
    {a b : ℕ} (ha : a < d.chords.length) (hb : b < d.chords.length) :
    (tcTerms d a b).map (Prod.map id Γ.put) =
      tcTerms (Γ.put d) (a + Γ.chordsL.length) (b + Γ.chordsL.length) := by
  have e := fun bf => Γ.put_reattach d (m := Mark.over a) (m' := Mark.over b) bf
    (hΓ.over_notMem a ha) (hΓ.over_notMem b hb)
  show [((1 : ℤ), Γ.put (reattach d (Mark.over a) (Mark.over b) true)),
    (-1, Γ.put (reattach d (Mark.over a) (Mark.over b) false))] = _
  rw [e true, e false]
  rfl

/-- The terms of a 4T relation in a clean context. -/
theorem IsClean.map_fourTTerms (hΓ : Γ.IsClean d.ends d.vertices.length d.caps d.chords.length)
    {a b : ℕ} (ha : a < d.chords.length) (hb : b < d.chords.length) :
    (fourTTerms d a b).map (Prod.map id Γ.put) =
      fourTTerms (Γ.put d) (a + Γ.chordsL.length) (b + Γ.chordsL.length) := by
  have e := fun bf => Γ.put_reattach d (m := Mark.under a) (m' := Mark.over b) bf
    (hΓ.under_notMem a ha) (hΓ.over_notMem b hb)
  have e' := fun bf => Γ.put_reattach d (m := Mark.under a) (m' := Mark.under b) bf
    (hΓ.under_notMem a ha) (hΓ.under_notMem b hb)
  show [((1 : ℤ), Γ.put (reattach d (Mark.under a) (Mark.over b) true)),
    (-1, Γ.put (reattach d (Mark.under a) (Mark.over b) false)),
    (1, Γ.put (reattach d (Mark.under a) (Mark.under b) true)),
    (-1, Γ.put (reattach d (Mark.under a) (Mark.under b) false))] = _
  rw [e true, e false, e' true, e' false]
  rfl

/-- The terms of an RI relation in a clean context. -/
theorem IsClean.map_riTerms (hΓ : Γ.IsClean d.ends d.vertices.length d.caps d.chords.length)
    {a : ℕ} (ha : a < d.chords.length) :
    (riTerms d a).map (Prod.map id Γ.put) = riTerms (Γ.put d) (a + Γ.chordsL.length) := by
  have e := fun bf => Γ.put_reattach d (m := Mark.under a) (m' := Mark.over a) bf
    (hΓ.under_notMem a ha) (hΓ.over_notMem a ha)
  show [((1 : ℤ), Γ.put (reattach d (Mark.under a) (Mark.over a) true)),
    (-1, Γ.put (reattach d (Mark.under a) (Mark.over a) false))] = _
  rw [e true, e false]
  rfl

/-- The terms of a VI relation in a clean context. -/
theorem IsClean.map_viTerms (hΓ : Γ.IsClean d.ends d.vertices.length d.caps d.chords.length)
    (hd : d.Valid) {v : ℕ} (hv : v < d.vertices.length) {m : Mark} (hm : m ∈ d.marks)
    (hw : m ≠ Mark.wen) :
    (viTerms d v m).map (Prod.map id Γ.put) =
      viTerms (Γ.put d) (v + Γ.verticesL.length) (Γ.mapMark m) := by
  unfold viTerms
  rw [List.map_map]
  refine List.map_congr_left fun l _ => ?_
  show ((if d.isOut (End.leg v l) then (1 : ℤ) else -1),
    Γ.put (insertAt (End.leg v l) m (d.bindMarks fun e => if e = m then [] else [e]))) = _
  rw [Γ.put_insertAt _ _ _ (hΓ.leg_ne v hv l), Γ.put_bindMarks_remove d (hΓ.notMem hd hm hw),
    ← Γ.isOut_put (End.leg v l) d fun s hs => (hΓ.leg_ne v hv l s hs).2]
  rfl

/-- The diagram of a CP relation in a clean context. -/
theorem IsClean.put_cpTerm (hΓ : Γ.IsClean d.ends d.vertices.length d.caps d.chords.length)
    {k a : ℕ} (hk : k < d.caps) (ha : a < d.chords.length) :
    Γ.put (cpTerm d k a) = cpTerm (Γ.put d) (k + Γ.capsL) (a + Γ.chordsL.length) := by
  unfold cpTerm
  rw [Γ.put_insertAt _ _ _ (hΓ.cap_ne k hk), Γ.put_bindMarks_remove d (hΓ.under_notMem a ha)]
  rfl

/-- A diagram obtained by a wen relation that keeps the sign is, in a clean context, obtained
by such a relation, unless the relation is W². -/
theorem IsClean.mem_wenMoves (hΓ : Γ.IsClean d.ends d.vertices.length d.caps d.chords.length)
    {d' : Diagram Unit} (h : d' ∈ wenMoves d) :
    d' = d.mapWords dropWens ∨ Γ.put d' ∈ wenMoves (Γ.put d) := by
  unfold wenMoves at h ⊢
  rcases List.mem_append.1 h with h | h
  · rcases List.mem_append.1 h with h | h
    · rcases List.mem_append.1 h with h | h
      · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 h
        have hc' := List.mem_range.1 hc
        refine Or.inr (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_map.2 ⟨c + Γ.chordsL.length, List.mem_range.2 ?_, ?_⟩))))
        · rw [chords_put, List.length_append, List.length_append]
          omega
        · exact (Γ.put_mapWords_swapAdj d Mark.wen (hΓ.under_notMem c hc')).symm
      · exact Or.inl (List.mem_singleton.1 h)
    · obtain ⟨k, hk, hsome⟩ := List.mem_filterMap.1 h
      have hk' := List.mem_range.1 hk
      by_cases hn : NextTo Mark.wen (End.cap k) d
      · rw [if_pos hn] at hsome
        cases hsome
        refine Or.inr (List.mem_append_left _ (List.mem_append_right _
          (List.mem_filterMap.2 ⟨k + Γ.capsL, List.mem_range.2 ?_, ?_⟩)))
        · rw [caps_put]
          omega
        · have hn' : NextTo Mark.wen (End.cap (k + Γ.capsL)) (Γ.put d) := Γ.nextTo_put hn
          rw [if_pos hn', Γ.put_dropAt _ _ (hΓ.cap_ne k hk'), mapEnd_cap]
      · rw [if_neg hn] at hsome
        cases hsome
  · obtain ⟨v, hv, hsome⟩ := List.mem_filterMap.1 h
    have hv' := List.mem_range.1 hv
    by_cases hn : NextTo Mark.wen (End.leg v 0) d ∧
        NextTo Mark.wen (End.leg v 1) (dropAt (End.leg v 0) d) ∧
        NextTo Mark.wen (End.leg v 2) (dropAt (End.leg v 1) (dropAt (End.leg v 0) d))
    · rw [if_pos hn] at hsome
      cases hsome
      have e0 := Γ.put_dropAt (End.leg v 0) d (hΓ.leg_ne v hv' 0)
      have e1 := Γ.put_dropAt (End.leg v 1) (dropAt (End.leg v 0) d) (hΓ.leg_ne v hv' 1)
      have e2 := Γ.put_dropAt (End.leg v 2) (dropAt (End.leg v 1) (dropAt (End.leg v 0) d))
        (hΓ.leg_ne v hv' 2)
      rw [mapEnd_leg] at e0 e1 e2
      rw [e0] at e1
      rw [e1] at e2
      have n0 : NextTo Mark.wen (End.leg (v + Γ.verticesL.length) 0) (Γ.put d) :=
        Γ.nextTo_put hn.1
      have n1 : NextTo Mark.wen (End.leg (v + Γ.verticesL.length) 1)
          (Γ.put (dropAt (End.leg v 0) d)) := Γ.nextTo_put hn.2.1
      have n2 : NextTo Mark.wen (End.leg (v + Γ.verticesL.length) 2)
          (Γ.put (dropAt (End.leg v 1) (dropAt (End.leg v 0) d))) := Γ.nextTo_put hn.2.2
      rw [e0] at n1
      rw [e1] at n2
      refine Or.inr (List.mem_append_right _
        (List.mem_filterMap.2 ⟨v + Γ.verticesL.length, List.mem_range.2 ?_, ?_⟩))
      · rw [vertices_put, List.length_append, List.length_append]
        omega
      · rw [if_pos ⟨n0, n1, n2⟩, Γ.put_setVertices, e2, vertices_put, List.append_assoc,
          modify_append_add, modify_append_of_lt _ _ _ _ hv', List.append_assoc]
    · rw [if_neg hn] at hsome
      cases hsome

/-- A diagram obtained by the relation FR for a tail is, in a clean context, obtained by this
relation. -/
theorem IsClean.mem_wenTailMoves
    (hΓ : Γ.IsClean d.ends d.vertices.length d.caps d.chords.length) {d' : Diagram Unit}
    (h : d' ∈ wenTailMoves d) : Γ.put d' ∈ wenTailMoves (Γ.put d) := by
  unfold wenTailMoves at h ⊢
  obtain ⟨c, hc, hsome⟩ := List.mem_filterMap.1 h
  have hc' := List.mem_range.1 hc
  by_cases hb : Before Mark.wen (Mark.over c) d
  · rw [if_pos hb] at hsome
    cases hsome
    refine List.mem_filterMap.2 ⟨c + Γ.chordsL.length, List.mem_range.2 ?_, ?_⟩
    · rw [chords_put, List.length_append, List.length_append]
      omega
    · have hb' : Before Mark.wen (Mark.over (c + Γ.chordsL.length)) (Γ.put d) := Γ.before_put hb
      rw [if_pos hb', Γ.put_mapWords_swapAdj d Mark.wen (hΓ.over_notMem c hc')]
      rfl
  · rw [if_neg hb] at hsome
    cases hsome

/-- Renumbering the arrows of a valid diagram is, in a clean context, a renumbering of the
arrows. -/
theorem IsClean.put_mapMarks_map (hΓ : Γ.IsClean d.ends d.vertices.length d.caps d.chords.length)
    (hd : d.Valid) (τ : ℕ → ℕ) :
    Γ.put (d.mapMarks (Mark.map τ)) = (Γ.put d).mapMarks (Mark.map fun k =>
      if Γ.chordsL.length ≤ k ∧ k < Γ.chordsL.length + d.chords.length then
        τ (k - Γ.chordsL.length) + Γ.chordsL.length else k) := by
  refine Γ.put_mapMarks d (fun w hw x hx => ?_) (fun x hx => ?_)
  · rcases ArrowFlow.mark_cases x with ⟨c, rfl⟩ | ⟨c, rfl⟩ | rfl
    · show Mark.over (if _ then _ else c) = Mark.over c
      rw [if_neg]
      rintro ⟨h1, h2⟩
      refine hΓ.over_notMem (c - Γ.chordsL.length) (by omega) w hw ?_
      rw [mapMark_over, Nat.sub_add_cancel h1]
      exact hx
    · show Mark.under (if _ then _ else c) = Mark.under c
      rw [if_neg]
      rintro ⟨h1, h2⟩
      refine hΓ.under_notMem (c - Γ.chordsL.length) (by omega) w hw ?_
      rw [mapMark_under, Nat.sub_add_cancel h1]
      exact hx
    · rfl
  · rcases ArrowFlow.mark_cases x with ⟨c, rfl⟩ | ⟨c, rfl⟩ | rfl
    · have hc : c < d.chords.length := hd.chord_lt hx rfl
      show Mark.over (if Γ.chordsL.length ≤ c + Γ.chordsL.length ∧
          c + Γ.chordsL.length < Γ.chordsL.length + d.chords.length then
            τ (c + Γ.chordsL.length - Γ.chordsL.length) + Γ.chordsL.length
          else c + Γ.chordsL.length) = Mark.over (τ c + Γ.chordsL.length)
      rw [if_pos ⟨by omega, by omega⟩, Nat.add_sub_cancel]
    · have hc : c < d.chords.length := hd.chord_lt hx rfl
      show Mark.under (if Γ.chordsL.length ≤ c + Γ.chordsL.length ∧
          c + Γ.chordsL.length < Γ.chordsL.length + d.chords.length then
            τ (c + Γ.chordsL.length - Γ.chordsL.length) + Γ.chordsL.length
          else c + Γ.chordsL.length) = Mark.under (τ c + Γ.chordsL.length)
      rw [if_pos ⟨by omega, by omega⟩, Nat.add_sub_cancel]
    · rfl

end Context

namespace Context

/-- The context of the second diagram of a disjoint union: the first diagram `A`. -/
def ofLeft (A : Diagram σ) : Context σ where
  endsL := A.ends
  endsR := 0
  verticesL := A.vertices
  verticesR := []
  capsL := A.caps
  capsR := 0
  strandsL := A.strands
  strandsR := []
  loopsL := A.loops
  loopsR := []
  chordsL := A.chords
  chordsR := []

/-- The second diagram of a disjoint union is in the context of the first one. -/
theorem put_ofLeft (A d : Diagram σ) : (ofLeft A).put d = juxt A d := by
  show Diagram.mk (A.ends + d.ends + 0) (A.vertices ++ d.vertices ++ []) (A.caps + d.caps + 0)
    (A.strands ++ d.strands.map (ofLeft A).mapStrand ++ [])
    (A.loops ++ d.loops.map (List.map (ofLeft A).mapMark) ++ []) (A.chords ++ d.chords ++ []) = _
  rw [List.append_nil, List.append_nil, List.append_nil, List.append_nil]
  rfl

/-- The context of the first diagram of a disjoint union, when it has `ne` tangle ends, `nv`
vertices, `nc` caps and `nch` chords: the second diagram `A`, renumbered. -/
def ofRight (A : Diagram σ) (ne nv nc nch : ℕ) : Context σ where
  endsL := 0
  endsR := A.ends
  verticesL := []
  verticesR := A.vertices
  capsL := 0
  capsR := A.caps
  strandsL := []
  strandsR := A.strands.map fun s =>
    (End.map (· + ne) (· + nv) (· + nc) s.1, s.2.1.map (Mark.map (· + nch)),
      End.map (· + ne) (· + nv) (· + nc) s.2.2)
  loopsL := []
  loopsR := A.loops.map fun w => w.map (Mark.map (· + nch))
  chordsL := []
  chordsR := A.chords

/-- The first diagram of a disjoint union is in the context of the second one. -/
theorem put_ofRight (A d : Diagram σ) :
    (ofRight A d.ends d.vertices.length d.caps d.chords.length).put d = juxt d A := by
  have he : ∀ ε : End, End.map (· + 0) (· + 0) (· + 0) ε = ε := fun ε => by
    rcases ε with i | ⟨v, l⟩ | k <;> rfl
  have hm : ∀ x : Mark, Mark.map (· + 0) x = x := fun x => by
    rcases x with (a | a) | u <;> rfl
  have h1 : d.strands.map (ofRight A d.ends d.vertices.length d.caps d.chords.length).mapStrand =
      d.strands := by
    refine (List.map_congr_left fun s _ => ?_).trans (List.map_id' _)
    show (End.map (· + 0) (· + 0) (· + 0) s.1, s.2.1.map (Mark.map (· + 0)),
      End.map (· + 0) (· + 0) (· + 0) s.2.2) = s
    rw [he, he, List.map_congr_left fun x _ => hm x, List.map_id']
  have h2 : d.loops.map
      (List.map (ofRight A d.ends d.vertices.length d.caps d.chords.length).mapMark) =
      d.loops := by
    refine (List.map_congr_left fun w _ => ?_).trans (List.map_id' _)
    show w.map (Mark.map (· + 0)) = w
    rw [List.map_congr_left fun x _ => hm x, List.map_id']
  show Diagram.mk (0 + d.ends + A.ends) ([] ++ d.vertices ++ A.vertices) (0 + d.caps + A.caps)
    ([] ++ d.strands.map (ofRight A d.ends d.vertices.length d.caps d.chords.length).mapStrand ++
      _)
    ([] ++ d.loops.map
      (List.map (ofRight A d.ends d.vertices.length d.caps d.chords.length).mapMark) ++ _)
    ([] ++ d.chords ++ A.chords) = _
  rw [h1, h2, Nat.zero_add, Nat.zero_add]
  rfl

/-- The first diagram of a disjoint union, when it is valid, is a clean context. -/
theorem isClean_ofLeft {A : Diagram Unit} (hA : A.Valid) (ne nv nc nch : ℕ) :
    (ofLeft A).IsClean ne nv nc nch := by
  have hw : ∀ w ∈ (ofLeft A).words, w ∈ A.words := fun w hw => by
    rcases List.mem_append.1 hw with hw | hw
    · obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hw
      exact List.mem_append_left _ (List.mem_map.2 ⟨s, by simpa [ofLeft] using hs, rfl⟩)
    · exact List.mem_append_right _ (by simpa [ofLeft] using hw)
  have hs : ∀ s ∈ (ofLeft A).strandsL ++ (ofLeft A).strandsR,
      s.1 ∈ A.skeletonEnds ∧ s.2.2 ∈ A.skeletonEnds := fun s hs => by
    have hs' : s ∈ A.strands := by simpa [ofLeft] using hs
    exact ⟨hA.1.mem_iff.1 (List.mem_flatMap.2 ⟨s, hs', List.mem_cons_self⟩),
      hA.1.mem_iff.1 (List.mem_flatMap.2 ⟨s, hs', List.mem_cons_of_mem _ List.mem_cons_self⟩)⟩
  refine ⟨fun d hd _ _ _ _ => ?_, fun c _ w hwm h => ?_, fun c _ w hwm h => ?_,
    fun v _ l s hsm => ⟨fun e => ?_, fun e => ?_⟩, fun k _ s hsm => ⟨fun e => ?_, fun e => ?_⟩⟩
  · rw [put_ofLeft]
    exact hA.juxt hd
  · have := hA.chord_lt (mem_marks_of_mem_words (hw w hwm) h) (c := c + A.chords.length) rfl
    omega
  · have := hA.chord_lt (mem_marks_of_mem_words (hw w hwm) h) (c := c + A.chords.length) rfl
    omega
  · have h := (hs s hsm).1
    rw [e] at h
    have := lt_of_leg_mem_skeletonEnds (d := A) (v := v + A.vertices.length) (l := l) h
    omega
  · have h := (hs s hsm).2
    rw [e] at h
    have := lt_of_leg_mem_skeletonEnds (d := A) (v := v + A.vertices.length) (l := l) h
    omega
  · have h := (hs s hsm).1
    rw [e] at h
    have := lt_of_cap_mem_skeletonEnds (d := A) (k := k + A.caps) h
    omega
  · have h := (hs s hsm).2
    rw [e] at h
    have := lt_of_cap_mem_skeletonEnds (d := A) (k := k + A.caps) h
    omega

/-- The second diagram of a disjoint union, when it is valid, is a clean context for the
diagrams of the size for which it is renumbered. -/
theorem isClean_ofRight {A : Diagram Unit} (hA : A.Valid) (ne nv nc nch : ℕ) :
    (ofRight A ne nv nc nch).IsClean ne nv nc nch := by
  have hw : ∀ w ∈ (ofRight A ne nv nc nch).words, ∃ w₀ : List Mark,
      w = w₀.map (Mark.map (· + nch)) := fun w hw => by
    rcases List.mem_append.1 hw with hw | hw
    · obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hw
      obtain ⟨s₀, -, rfl⟩ := List.mem_map.1 (show s ∈ A.strands.map _ from hs)
      exact ⟨s₀.2.1, rfl⟩
    · obtain ⟨w₀, -, rfl⟩ := List.mem_map.1 (show w ∈ A.loops.map _ from hw)
      exact ⟨w₀, rfl⟩
  have hs : ∀ s ∈ (ofRight A ne nv nc nch).strandsL ++ (ofRight A ne nv nc nch).strandsR,
      ∃ ε ε' : End, s.1 = End.map (· + ne) (· + nv) (· + nc) ε ∧
        s.2.2 = End.map (· + ne) (· + nv) (· + nc) ε' := fun s hs => by
    obtain ⟨s₀, -, rfl⟩ := List.mem_map.1 (show s ∈ A.strands.map _ from hs)
    exact ⟨s₀.1, s₀.2.2, rfl, rfl⟩
  have hleg : ∀ (ε : End) (v : ℕ) (l : Leg), v < nv →
      End.map (· + ne) (· + nv) (· + nc) ε ≠ End.leg (v + 0) l := fun ε v l hv e => by
    rcases ε with i | ⟨v', l'⟩ | k
    · exact Sum.inl_ne_inr e
    · have : v' + nv = v + 0 := (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj e))).1
      omega
    · exact Sum.inr_ne_inl (Sum.inr.inj e)
  have hcap : ∀ (ε : End) (k : ℕ), k < nc →
      End.map (· + ne) (· + nv) (· + nc) ε ≠ End.cap (k + 0) := fun ε k hk e => by
    rcases ε with i | ⟨v', l'⟩ | k'
    · exact Sum.inl_ne_inr e
    · exact Sum.inl_ne_inr (Sum.inr.inj e)
    · have : k' + nc = k + 0 := Sum.inr.inj (Sum.inr.inj e)
      omega
  refine ⟨fun d hd h1 h2 h3 h4 => ?_, fun c hc w hwm h => ?_, fun c hc w hwm h => ?_,
    fun v hv l s hsm => ?_, fun k hk s hsm => ?_⟩
  · subst h1 h2 h3 h4
    rw [put_ofRight]
    exact hd.juxt hA
  · obtain ⟨w₀, rfl⟩ := hw w hwm
    obtain ⟨x, -, hx⟩ := List.mem_map.1 h
    rcases x with (a | a) | u
    · have : a + nch = c + 0 := Sum.inl.inj (Sum.inl.inj hx)
      omega
    · exact Sum.inr_ne_inl (Sum.inl.inj hx)
    · exact Sum.inr_ne_inl hx
  · obtain ⟨w₀, rfl⟩ := hw w hwm
    obtain ⟨x, -, hx⟩ := List.mem_map.1 h
    rcases x with (a | a) | u
    · exact Sum.inl_ne_inr (Sum.inl.inj hx)
    · have : a + nch = c + 0 := Sum.inr.inj (Sum.inl.inj hx)
      omega
    · exact Sum.inr_ne_inl hx
  · obtain ⟨ε, ε', e1, e2⟩ := hs s hsm
    exact ⟨fun e => hleg ε v l hv (e1 ▸ e), fun e => hleg ε' v l hv (e2 ▸ e)⟩
  · obtain ⟨ε, ε', e1, e2⟩ := hs s hsm
    exact ⟨fun e => hcap ε k hk (e1 ▸ e), fun e => hcap ε' k hk (e2 ▸ e)⟩

end Context

end Diagram

namespace ArrowSpace

variable (K : Type*) [Field K] (o : Bool)

/-- **Relations in a context.**  A family of contexts, one for each size of diagrams and clean
for this size, carries every relation of arrow diagrams to a combination of relations. -/
theorem lmapDomain_put_mem_span (Γ : ℕ → ℕ → ℕ → ℕ → Context Unit)
    (hΓ : ∀ ne nv nc nch, (Γ ne nv nc nch).IsClean ne nv nc nch) {r : Diagram Unit →₀ K}
    (hr : r ∈ ArrowRel K o) :
    Finsupp.lmapDomain K K
      (fun d : Diagram Unit => (Γ d.ends d.vertices.length d.caps d.chords.length).put d) r ∈
        Submodule.span K (ArrowRel K o) := by
  have key : ∀ (d : Diagram Unit) (ts : List (ℤ × Diagram Unit)),
      (∀ t ∈ ts, t.2.ends = d.ends ∧ t.2.vertices.length = d.vertices.length ∧
        t.2.caps = d.caps ∧ t.2.chords.length = d.chords.length) →
      ts.map (Prod.map id fun d : Diagram Unit =>
        (Γ d.ends d.vertices.length d.caps d.chords.length).put d) =
        ts.map (Prod.map id (Γ d.ends d.vertices.length d.caps d.chords.length).put) :=
    fun d ts h => List.map_congr_left fun t ht => by
      obtain ⟨h1, h2, h3, h4⟩ := h t ht
      show (t.1, (Γ t.2.ends t.2.vertices.length t.2.caps t.2.chords.length).put t.2) = _
      rw [h1, h2, h3, h4]
      rfl
  have hlen : ∀ (d : Diagram Unit) (c : ℕ), c < d.chords.length →
      c + (Γ d.ends d.vertices.length d.caps d.chords.length).chordsL.length <
        ((Γ d.ends d.vertices.length d.caps d.chords.length).put d).chords.length :=
    fun d c hc => by
      rw [Context.chords_put, List.length_append, List.length_append]
      omega
  unfold ArrowRel at hr
  rcases hr with (((((hr | hr) | hr) | hr) | hr) | hr) | hr
  · obtain ⟨d, d', hd, hd', h, rfl⟩ := hr
    have hG := hΓ d.ends d.vertices.length d.caps d.chords.length
    have hsize : d'.ends = d.ends ∧ d'.vertices.length = d.vertices.length ∧ d'.caps = d.caps ∧
        d'.chords.length = d.chords.length := by
      rcases h with h | ⟨τ, rfl⟩
      · exact ⟨h.1, by rw [h.2.1], h.2.2.1, by rw [h.2.2.2.1]⟩
      · exact ⟨rfl, rfl, rfl, rfl⟩
    have e' : (Γ d'.ends d'.vertices.length d'.caps d'.chords.length).put d' =
        (Γ d.ends d.vertices.length d.caps d.chords.length).put d' := by
      rw [hsize.1, hsize.2.1, hsize.2.2.1, hsize.2.2.2]
    have hX := hG.valid d hd rfl rfl rfl rfl
    have hY := hG.valid d' hd' hsize.1 hsize.2.1 hsize.2.2.1 hsize.2.2.2
    rw [map_sub, Finsupp.lmapDomain_apply, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single,
      Finsupp.mapDomain_single, e']
    rcases h with h | ⟨τ, rfl⟩
    · exact single_sub_single_mem_span_of_same K o hX hY (Context.same_put _ h)
    · rw [hG.put_mapMarks_map hd τ] at hY ⊢
      exact single_sub_single_mem_span_of_rename K o hX _ hY
  · obtain ⟨d, a, b, hd, ha, hb, hab, h⟩ := hr
    have hG := hΓ d.ends d.vertices.length d.caps d.chords.length
    have hX := hG.valid d hd rfl rfl rfl rfl
    have ha' := Finset.mem_range.1 ha
    have hb' := Finset.mem_range.1 hb
    rcases h with rfl | rfl
    · rw [Finsupp.lmapDomain_apply, mapDomain_formalSum, key d _ (fun t ht => by
        unfold ArrowRel.tcTerms at ht
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl <;> exact ⟨rfl, rfl, rfl, rfl⟩), hG.map_tcTerms ha' hb']
      exact formalSum_tcTerms_mem_span K o hX (hlen d a ha') (hlen d b hb')
        fun e => hab (Nat.add_right_cancel e)
    · rw [Finsupp.lmapDomain_apply, mapDomain_formalSum, key d _ (fun t ht => by
        unfold ArrowRel.fourTTerms at ht
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl, rfl, rfl⟩),
        hG.map_fourTTerms ha' hb']
      exact formalSum_fourTTerms_mem_span K o hX (hlen d a ha') (hlen d b hb')
        fun e => hab (Nat.add_right_cancel e)
  · obtain ⟨hri, d, a, hd, ha, rfl⟩ := hr
    have hG := hΓ d.ends d.vertices.length d.caps d.chords.length
    have ha' := Finset.mem_range.1 ha
    rw [Finsupp.lmapDomain_apply, mapDomain_formalSum, key d _ (fun t ht => by
      unfold ArrowRel.riTerms at ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl <;> exact ⟨rfl, rfl, rfl, rfl⟩), hG.map_riTerms ha']
    exact Submodule.subset_span (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
      ⟨hri, _, _, hG.valid d hd rfl rfl rfl rfl, Finset.mem_range.2 (hlen d a ha'), rfl⟩)))))
  · obtain ⟨d, v, m, hd, hv, hm, hw, rfl⟩ := hr
    have hG := hΓ d.ends d.vertices.length d.caps d.chords.length
    have hv' := Finset.mem_range.1 hv
    rw [Finsupp.lmapDomain_apply, mapDomain_formalSum, key d _ (fun t ht => by
      unfold ArrowRel.viTerms at ht
      obtain ⟨l, -, rfl⟩ := List.mem_map.1 ht
      exact ⟨rfl, rfl, rfl, rfl⟩), hG.map_viTerms hd hv' hm hw]
    refine formalSum_viTerms_mem_span K o (hG.valid d hd rfl rfl rfl rfl) ?_
      (Context.mem_marks_put _ hm) (Context.mapMark_ne_wen _ hw)
    rw [Context.vertices_put, List.length_append, List.length_append]
    omega
  · obtain ⟨d, k, a, hd, hk, ha, rfl⟩ := hr
    have hG := hΓ d.ends d.vertices.length d.caps d.chords.length
    have hk' := Finset.mem_range.1 hk
    have ha' := Finset.mem_range.1 ha
    rw [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
    have e : (Γ (ArrowRel.cpTerm d k a).ends (ArrowRel.cpTerm d k a).vertices.length
        (ArrowRel.cpTerm d k a).caps (ArrowRel.cpTerm d k a).chords.length).put
          (ArrowRel.cpTerm d k a) =
        ArrowRel.cpTerm ((Γ d.ends d.vertices.length d.caps d.chords.length).put d)
          (k + (Γ d.ends d.vertices.length d.caps d.chords.length).capsL)
          (a + (Γ d.ends d.vertices.length d.caps d.chords.length).chordsL.length) :=
      hG.put_cpTerm hk' ha'
    rw [e]
    refine single_cpTerm_mem_span K o (hG.valid d hd rfl rfl rfl rfl) ?_ (hlen d a ha')
    rw [Context.caps_put]
    omega
  · obtain ⟨ho, d, d', hd, hd', hmem, rfl⟩ := hr
    subst ho
    have hG := hΓ d.ends d.vertices.length d.caps d.chords.length
    have hsize := Context.size_eq_of_mem_wenMoves hmem
    have e' : (Γ d'.ends d'.vertices.length d'.caps d'.chords.length).put d' =
        (Γ d.ends d.vertices.length d.caps d.chords.length).put d' := by
      rw [hsize.1, hsize.2.1, hsize.2.2.1, hsize.2.2.2]
    have hX := hG.valid d hd rfl rfl rfl rfl
    have hY := hG.valid d' hd' hsize.1 hsize.2.1 hsize.2.2.1 hsize.2.2.2
    rw [map_sub, Finsupp.lmapDomain_apply, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single,
      Finsupp.mapDomain_single, e']
    rcases hG.mem_wenMoves hmem with rfl | h
    · refine single_sub_single_mem_span_of_cancelWens_eq K hX hY
        (Context.mapWords_put_mapWords _ d fun w _ => ?_).symm
      rw [← dropWens_map (Context.mapMark_injective _) (Context.mapMark_wen _)]
      exact Mark.cancelWens_dropWens _
    · exact single_sub_single_mem_span_of_mem_wenMoves K hX hY h
  · obtain ⟨ho, d, d', hd, hmem, rfl⟩ := hr
    subst ho
    have hG := hΓ d.ends d.vertices.length d.caps d.chords.length
    have hsize := Context.size_eq_of_mem_wenTailMoves hmem
    have e' : (Γ d'.ends d'.vertices.length d'.caps d'.chords.length).put d' =
        (Γ d.ends d.vertices.length d.caps d.chords.length).put d' := by
      rw [hsize.1, hsize.2.1, hsize.2.2.1, hsize.2.2.2]
    rw [map_add, Finsupp.lmapDomain_apply, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single,
      Finsupp.mapDomain_single, e']
    exact single_add_single_mem_span_of_mem_wenTailMoves K (hG.valid d hd rfl rfl rfl rfl)
      (hG.mem_wenTailMoves hmem)

/-- A combination of relations of arrow diagrams is a combination of valid diagrams. -/
theorem span_arrowRel_le_validSpan :
    Submodule.span K (ArrowRel K o) ≤ ArrowFlow.validSpan K :=
  Submodule.span_le.2 (ArrowFlow.rel_subset_validSpan K o)

/-- On combinations of valid diagrams, the disjoint union with a valid diagram on the left is
the disjoint union of diagrams, term by term. -/
theorem juxtLin_single_eq_lmapDomain {a : Diagram Unit} (ha : a.Valid) {x : Diagram Unit →₀ K}
    (hx : x ∈ ArrowFlow.validSpan K) :
    juxtLin K (Finsupp.single a 1) x = Finsupp.lmapDomain K K (Diagram.juxt a) x := by
  refine LinearMap.eqOn_span (s := (fun d => Finsupp.single d (1 : K)) '' {d | d.Valid}) ?_
    (by rwa [← Finsupp.supported_eq_span_single])
  rintro _ ⟨d, hd, rfl⟩
  rw [juxtLin_single_single_of_valid K ha hd, mul_one, Finsupp.lmapDomain_apply,
    Finsupp.mapDomain_single]

/-- On combinations of valid diagrams, the disjoint union with a valid diagram on the right is
the disjoint union of diagrams, term by term. -/
theorem juxtLin_eq_lmapDomain_single {a : Diagram Unit} (ha : a.Valid) {x : Diagram Unit →₀ K}
    (hx : x ∈ ArrowFlow.validSpan K) :
    juxtLin K x (Finsupp.single a 1) = Finsupp.lmapDomain K K (fun d => Diagram.juxt d a) x := by
  refine LinearMap.eqOn_span (f := (juxtLin K).flip (Finsupp.single a 1))
    (s := (fun d => Finsupp.single d (1 : K)) '' {d | d.Valid}) ?_
    (by rwa [← Finsupp.supported_eq_span_single])
  rintro _ ⟨d, hd, rfl⟩
  rw [LinearMap.flip_apply, juxtLin_single_single_of_valid K hd ha, mul_one,
    Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

/-- The disjoint union of diagrams with a valid diagram on the left, term by term, carries the
combinations of relations of arrow diagrams to combinations of relations. -/
theorem lmapDomain_juxt_left_mem_span {a : Diagram Unit} (ha : a.Valid) {x : Diagram Unit →₀ K}
    (hx : x ∈ Submodule.span K (ArrowRel K o)) :
    Finsupp.lmapDomain K K (Diagram.juxt a) x ∈ Submodule.span K (ArrowRel K o) := by
  have e : Diagram.juxt a = fun d : Diagram Unit =>
      ((fun _ _ _ _ => Context.ofLeft a) d.ends d.vertices.length d.caps d.chords.length).put d :=
    funext fun d => (Context.put_ofLeft a d).symm
  rw [e]
  exact map_mem_span_arrowRel K o (fun r hr => lmapDomain_put_mem_span K o _
    (fun ne nv nc nch => Context.isClean_ofLeft ha ne nv nc nch) hr) hx

/-- The disjoint union of diagrams with a valid diagram on the right, term by term, carries the
combinations of relations of arrow diagrams to combinations of relations. -/
theorem lmapDomain_juxt_right_mem_span {a : Diagram Unit} (ha : a.Valid)
    {x : Diagram Unit →₀ K} (hx : x ∈ Submodule.span K (ArrowRel K o)) :
    Finsupp.lmapDomain K K (fun d => Diagram.juxt d a) x ∈ Submodule.span K (ArrowRel K o) := by
  have e : (fun d => Diagram.juxt d a) = fun d : Diagram Unit =>
      (Context.ofRight a d.ends d.vertices.length d.caps d.chords.length).put d :=
    funext fun d => (Context.put_ofRight a d).symm
  rw [e]
  exact map_mem_span_arrowRel K o (fun r hr => lmapDomain_put_mem_span K o _
    (Context.isClean_ofRight ha) hr) hx

/-- **The relations under disjoint union on the left.**  The disjoint union with a diagram on
the left carries the combinations of relations of arrow diagrams to combinations of
relations. -/
theorem juxtLin_single_mem_span_arrowRel (a : Diagram Unit) {x : Diagram Unit →₀ K}
    (hx : x ∈ Submodule.span K (ArrowRel K o)) :
    juxtLin K (Finsupp.single a 1) x ∈ Submodule.span K (ArrowRel K o) := by
  by_cases ha : a.Valid
  · rw [juxtLin_single_eq_lmapDomain K ha (span_arrowRel_le_validSpan K o hx)]
    exact lmapDomain_juxt_left_mem_span K o ha hx
  · rw [juxtLin_single_of_not_valid_left K ha]
    exact Submodule.zero_mem _

/-- **The relations under disjoint union on the right.**  The disjoint union with a diagram on
the right carries the combinations of relations of arrow diagrams to combinations of
relations. -/
theorem juxtLin_mem_span_arrowRel_single (a : Diagram Unit) {x : Diagram Unit →₀ K}
    (hx : x ∈ Submodule.span K (ArrowRel K o)) :
    juxtLin K x (Finsupp.single a 1) ∈ Submodule.span K (ArrowRel K o) := by
  by_cases ha : a.Valid
  · rw [juxtLin_eq_lmapDomain_single K ha (span_arrowRel_le_validSpan K o hx)]
    exact lmapDomain_juxt_right_mem_span K o ha hx
  · rw [juxtLin_single_of_not_valid_right K ha]
    exact Submodule.zero_mem _

end ArrowSpace

end WFoamB
