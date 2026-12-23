import Canon.Lemmas.WFoam.Valid
import Mathlib.Tactic

/-!
# Renumbering the vertices and the caps of a foam diagram

An injective renaming of the ends of the edges (`WFoamB.Diagram.mapEnds`) commutes with the
operations on marks and chords, with the moves of w-tangled foams that do not look at the
vertices, and with the reversal of an edge. Renumbering the vertices and the caps of a diagram
by involutions of their numbers (`WFoamB.Diagram.renumber`) therefore carries the relations of
orientable w-tangled foams and of w-tangled foams to relations (`WFoamB.ORel.renumber`,
`WFoamB.WRel.renumber`), and the reversal of the edge at an end to the reversal at the renamed
end (`WFoamB.switch_renumber`). It also commutes with the action of every wiring diagram
(`WFoamB.rewire_renumber`), with the deletion of a long strand (`WFoamB.delete_renumber`), with
wenjugation (`WFoamB.wenjugate_renumber`) and with disjoint unions (`WFoamB.juxt_renumber_left`,
`WFoamB.juxt_renumber_right`); and the disjoint union of two diagrams in the other order is the
disjoint union with its numbers exchanged blockwise (`WFoamB.Diagram.juxt_comm`). The relations
themselves never rename an end (`WFoamB.WRel.ends_perm`).
-/

namespace WFoamB

open Diagram

namespace Diagram

variable {σ : Type} (f : End → End)

@[simp] theorem chords_mapEnds (d : Diagram σ) : (d.mapEnds f).chords = d.chords := rfl

theorem strands_mapEnds (d : Diagram σ) :
    (d.mapEnds f).strands = d.strands.map fun s => (f s.1, s.2.1, f s.2.2) := rfl

@[simp] theorem words_mapEnds (d : Diagram σ) : (d.mapEnds f).words = d.words := by
  change List.map _ (List.map _ d.strands) ++ d.loops = _
  rw [List.map_map]
  rfl

theorem mapMarks_mapEnds (g : Mark → Mark) (d : Diagram σ) :
    (d.mapEnds f).mapMarks g = (d.mapMarks g).mapEnds f := by
  simp only [mapMarks, mapEnds, setStrands, setLoops, mk, strands, loops, ends, vertices, caps,
    chords, List.map_map, Function.comp_def]
  rfl

theorem bindMarks_mapEnds (g : Mark → List Mark) (d : Diagram σ) :
    (d.mapEnds f).bindMarks g = (d.bindMarks g).mapEnds f := by
  simp only [bindMarks, mapEnds, setStrands, setLoops, mk, strands, loops, ends, vertices, caps,
    chords, List.map_map, Function.comp_def]
  rfl

theorem mapWords_mapEnds (g : List Mark → List Mark) (d : Diagram σ) :
    (d.mapEnds f).mapWords g = (d.mapWords g).mapEnds f := by
  simp only [mapWords, mapEnds, setStrands, setLoops, mk, strands, loops, ends, vertices, caps,
    chords, List.map_map, Function.comp_def]
  rfl

theorem swapMarks_mapEnds (x y : Mark) (d : Diagram σ) :
    (d.mapEnds f).swapMarks x y = (d.swapMarks x y).mapEnds f :=
  mapMarks_mapEnds f _ d

theorem compact_mapEnds (d : Diagram σ) : compact (d.mapEnds f) = (compact d).mapEnds f := by
  have hm : (d.mapEnds f).marks = d.marks := congrArg List.flatten (words_mapEnds f d)
  unfold compact
  simp only [hm, chords_mapEnds, mapMarks_mapEnds]
  rfl

theorem removeChords_mapEnds (cs : List ℕ) (d : Diagram σ) :
    removeChords cs (d.mapEnds f) = (removeChords cs d).mapEnds f := by
  unfold removeChords
  rw [← compact_mapEnds]
  congr 1
  simp only [mapEnds, setStrands, setLoops, mk, strands, loops, ends, vertices, caps,
    chords, List.map_map, Function.comp_def]
  rfl

theorem swapChords_mapEnds (a b : ℕ) (d : Diagram σ) :
    (d.mapEnds f).swapChords a b = (d.swapChords a b).mapEnds f := by
  unfold swapChords
  rw [mapMarks_mapEnds]
  rfl

theorem before_mapEnds (x y : Mark) (d : Diagram σ) :
    Before x y (d.mapEnds f) ↔ Before x y d := by
  unfold Before
  rw [words_mapEnds]

theorem adjacent_mapEnds (x y : Mark) (d : Diagram σ) :
    Adjacent x y (d.mapEnds f) ↔ Adjacent x y d := by
  unfold Adjacent
  rw [before_mapEnds, before_mapEnds]

variable {f}

theorem nextTo_mapEnds (hf : Function.Injective f) (x : Mark) (ε : End) (d : Diagram σ) :
    NextTo x (f ε) (d.mapEnds f) ↔ NextTo x ε d := by
  unfold NextTo
  rw [strands_mapEnds]
  constructor
  · rintro ⟨s, hs, h⟩
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hs
    exact ⟨t, ht, by simpa [hf.eq_iff] using h⟩
  · rintro ⟨t, ht, h⟩
    exact ⟨_, List.mem_map_of_mem ht, by simpa [hf.eq_iff] using h⟩

theorem strandFrom_mapEnds (hf : Function.Injective f) (ε : End) (d : Diagram σ) :
    (d.mapEnds f).strandFrom (f ε) =
      (d.strandFrom ε).map fun s => (f s.1, s.2.1, f s.2.2) := by
  unfold strandFrom
  rw [strands_mapEnds, List.find?_map]
  congr 1
  refine congrArg (fun p => List.find? p d.strands) (funext fun s => ?_)
  simp [hf.eq_iff]

theorem insertAt_mapEnds (hf : Function.Injective f) (ε : End) (x : Mark) (d : Diagram σ) :
    insertAt (f ε) x (d.mapEnds f) = (insertAt ε x d).mapEnds f := by
  simp only [insertAt, mapEnds, setStrands, mk, strands, loops, ends, vertices, caps,
    chords, List.map_map, Function.comp_def]
  congr 4
  refine List.map_congr_left fun s _ => ?_
  simp only [hf.eq_iff]
  split_ifs <;> rfl

theorem dropAt_mapEnds (hf : Function.Injective f) (ε : End) (d : Diagram σ) :
    dropAt (f ε) (d.mapEnds f) = (dropAt ε d).mapEnds f := by
  simp only [dropAt, mapEnds, setStrands, mk, strands, loops, ends, vertices, caps,
    chords, List.map_map, Function.comp_def]
  congr 4
  refine List.map_congr_left fun s _ => ?_
  simp only [hf.eq_iff]
  split_ifs <;> rfl

theorem Valid.mapEnds {d : Diagram σ} (h : d.Valid)
    (hskel : (d.skeletonEnds.map f).Perm d.skeletonEnds) : (d.mapEnds f).Valid := by
  have he : (d.mapEnds f).strandEnds = d.strandEnds.map f := by
    unfold strandEnds
    rw [strands_mapEnds, List.flatMap_map, List.map_flatMap]
    rfl
  refine ⟨?_, ?_⟩
  · rw [he]
    exact (h.1.map f).trans hskel
  · rw [show (d.mapEnds f).marks = d.marks from congrArg List.flatten (words_mapEnds f d)]
    exact h.2

theorem Same.mapEnds (f : End → End) {d d' : Diagram σ} (h : Same d d') :
    Same (d.mapEnds f) (d'.mapEnds f) :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1.map _, h.2.2.2.2.2⟩

theorem strandAt_mapEnds (hf : Function.Injective f) (ε : End) (d : Diagram σ) :
    (d.mapEnds f).strandAt (f ε) = (d.strandAt ε).map fun s => (f s.1, s.2.1, f s.2.2) := by
  unfold strandAt
  rw [strands_mapEnds, List.find?_map]
  congr 1
  refine congrArg (fun p => List.find? p d.strands) (funext fun s => ?_)
  simp [hf.eq_iff]

/-- Reversing an edge commutes with an injective renaming of the ends. -/
theorem switch_mapEnds (hf : Function.Injective f) (flip : σ → σ) (ε : End) (d : Diagram σ) :
    switch flip (f ε) (d.mapEnds f) = (switch flip ε d).mapEnds f := by
  unfold switch
  rw [strandAt_mapEnds hf]
  cases hs : d.strandAt ε with
  | none => rfl
  | some s =>
    simp only [Option.map_some, mapEnds, setStrands, setChords, mk, strands, loops, ends,
      vertices, caps, chords, List.map_map, Function.comp_def]
    congr 4
    refine List.map_congr_left fun t _ => ?_
    have ht : ((f t.1, t.2.1, f t.2.2) = (f s.1, s.2.1, f s.2.2)) ↔ t = s := by
      constructor
      · intro h
        have h1 := hf (congrArg Prod.fst h)
        have h2 := congrArg (fun x => x.2.1) h
        have h3 := hf (congrArg (fun x => x.2.2) h)
        exact Prod.ext h1 (Prod.ext h2 h3)
      · rintro rfl
        rfl
    simp only [ht]
    split_ifs <;> rfl

end Diagram

variable {f : End → End} {d d' : Diagram Bool}

theorem Renumber.mapEnds (f : End → End) (h : Renumber d d') :
    Renumber (d.mapEnds f) (d'.mapEnds f) := by
  obtain ⟨a, ha, b, hb, rfl⟩ := h
  exact ⟨a, ha, b, hb, (swapChords_mapEnds f a b d).symm⟩

theorem MoveR1s.mapEnds (f : End → End) (h : MoveR1s d d') :
    MoveR1s (d.mapEnds f) (d'.mapEnds f) := by
  obtain ⟨c, hc, hadj, rfl⟩ := h
  exact ⟨c, hc, (adjacent_mapEnds f _ _ d).2 hadj, (swapMarks_mapEnds f _ _ d).symm⟩

theorem MoveR2.mapEnds (f : End → End) (h : MoveR2 d d') :
    MoveR2 (d.mapEnds f) (d'.mapEnds f) := by
  obtain ⟨a, ha, b, hb, hs, h1, h2, rfl⟩ := h
  exact ⟨a, ha, b, hb, hs, (adjacent_mapEnds f _ _ d).2 h1, (adjacent_mapEnds f _ _ d).2 h2,
    (removeChords_mapEnds f _ d).symm⟩

theorem MoveR3.mapEnds (f : End → End) (h : MoveR3 d d') :
    MoveR3 (d.mapEnds f) (d'.mapEnds f) := by
  obtain ⟨a, ha, b, hb, c, hc, hac, h1, h2, h3, h4, h5, rfl⟩ := h
  refine ⟨a, ha, b, hb, c, hc, hac, (adjacent_mapEnds f _ _ d).2 h1,
    (adjacent_mapEnds f _ _ d).2 h2, (adjacent_mapEnds f _ _ d).2 h3, ?_, ?_, ?_⟩
  · rw [before_mapEnds, before_mapEnds]
    exact h4
  · rw [before_mapEnds, before_mapEnds]
    exact h5
  · rw [swapMarks_mapEnds, swapMarks_mapEnds, swapMarks_mapEnds]

theorem MoveOC.mapEnds (f : End → End) (h : MoveOC d d') :
    MoveOC (d.mapEnds f) (d'.mapEnds f) := by
  obtain ⟨a, ha, b, hb, h1, rfl⟩ := h
  exact ⟨a, ha, b, hb, (adjacent_mapEnds f _ _ d).2 h1, (swapMarks_mapEnds f _ _ d).symm⟩

theorem MoveCP.mapEnds (hf : Function.Injective f)
    (hcap : ∀ k < d.caps, ∃ k' < d.caps, f (End.cap k) = End.cap k') (h : MoveCP d d') :
    MoveCP (d.mapEnds f) (d'.mapEnds f) := by
  obtain ⟨c, hc, k, hk, h1, rfl⟩ := h
  obtain ⟨k', hk', hfk⟩ := hcap k (List.mem_range.1 hk)
  refine ⟨c, hc, k', List.mem_range.2 hk', ?_, (removeChords_mapEnds f _ d).symm⟩
  rw [← hfk]
  exact (nextTo_mapEnds hf _ _ d).2 h1

theorem MoveFR.mapEnds (f : End → End) (h : MoveFR d d') :
    MoveFR (d.mapEnds f) (d'.mapEnds f) := by
  obtain ⟨c, hc, rfl | ⟨h1, rfl⟩⟩ := h
  · exact ⟨c, hc, Or.inl (mapWords_mapEnds f _ d).symm⟩
  · refine ⟨c, hc, Or.inr ⟨(before_mapEnds f _ _ d).2 h1, ?_⟩⟩
    rw [mapWords_mapEnds]
    rfl

theorem MoveW2.mapEnds (f : End → End) (h : MoveW2 d d') :
    MoveW2 (d.mapEnds f) (d'.mapEnds f) := by
  obtain rfl := h
  exact (mapWords_mapEnds f _ d).symm

theorem MoveCW.mapEnds (hf : Function.Injective f)
    (hcap : ∀ k < d.caps, ∃ k' < d.caps, f (End.cap k) = End.cap k') (h : MoveCW d d') :
    MoveCW (d.mapEnds f) (d'.mapEnds f) := by
  obtain ⟨k, hk, h1, rfl⟩ := h
  obtain ⟨k', hk', hfk⟩ := hcap k (List.mem_range.1 hk)
  refine ⟨k', List.mem_range.2 hk', ?_, ?_⟩
  · rw [← hfk]
    exact (nextTo_mapEnds hf _ _ d).2 h1
  · rw [← hfk, dropAt_mapEnds hf]

theorem ORel.counts_eq (h : ORel d d') :
    d'.ends = d.ends ∧ d'.vertices.length = d.vertices.length ∧ d'.caps = d.caps := by
  obtain ⟨-, -, h | h | h | h | h | h | h | h⟩ := h
  · exact ⟨h.1, congrArg List.length h.2.1, h.2.2.1⟩
  · obtain ⟨a, -, b, -, rfl⟩ := h
    exact ⟨rfl, rfl, rfl⟩
  · obtain ⟨c, -, -, rfl⟩ := h
    exact ⟨rfl, rfl, rfl⟩
  · obtain ⟨a, -, b, -, -, -, -, rfl⟩ := h
    exact ⟨rfl, rfl, rfl⟩
  · obtain ⟨a, -, b, -, c, -, -, -, -, -, -, -, rfl⟩ := h
    exact ⟨rfl, rfl, rfl⟩
  · obtain ⟨up, v, -, c, -, -, rfl⟩ := h
    exact ⟨rfl, rfl, rfl⟩
  · obtain ⟨a, -, b, -, -, rfl⟩ := h
    exact ⟨rfl, rfl, rfl⟩
  · obtain ⟨c, -, k, -, -, rfl⟩ := h
    exact ⟨rfl, rfl, rfl⟩

theorem WRel.counts_eq (h : WRel d d') :
    d'.ends = d.ends ∧ d'.vertices.length = d.vertices.length ∧ d'.caps = d.caps := by
  obtain h | ⟨-, -, h | h | h | h⟩ := h
  · exact h.counts_eq
  · obtain ⟨c, -, rfl | ⟨-, rfl⟩⟩ := h <;> exact ⟨rfl, rfl, rfl⟩
  · obtain rfl := h
    exact ⟨rfl, rfl, rfl⟩
  · obtain ⟨k, -, -, rfl⟩ := h
    exact ⟨rfl, rfl, rfl⟩
  · obtain ⟨v, -, -, -, -, rfl⟩ := h
    exact ⟨rfl, List.length_modify .., rfl⟩

theorem range_map_perm {n : ℕ} {τ : ℕ → ℕ} (hτ : ∀ k, τ (τ k) = k)
    (hlt : ∀ k < n, τ k < n) :
    ((List.range n).map τ).Perm (List.range n) := by
  have hinj : Function.Injective τ := fun a b hab => by rw [← hτ a, hab, hτ]
  refine (List.perm_ext_iff_of_nodup (List.nodup_range.map hinj) List.nodup_range).2 fun x => ?_
  simp only [List.mem_map, List.mem_range]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact hlt y hy
  · intro hx
    exact ⟨τ x, hlt x hx, hτ x⟩

/-! ### Renumbering the vertices and the caps -/

/-- The types of the vertices when the vertices are renumbered by the involution `g`. -/
def renumberTypes (g : ℕ → ℕ) (vs : List Bool) : List Bool :=
  (List.range vs.length).map fun i => vs.getD (g i) true

/-- The diagram with its vertices renumbered by `g` and its caps by `h`. -/
def Diagram.renumber {σ : Type} (g h : ℕ → ℕ) (d : Diagram σ) : Diagram σ :=
  (d.mapEnds (End.map id g h)).setVertices (renumberTypes g d.vertices)

theorem length_renumberTypes (g : ℕ → ℕ) (vs : List Bool) :
    (renumberTypes g vs).length = vs.length := by
  simp [renumberTypes]

theorem getD_renumberTypes {g : ℕ → ℕ} {vs : List Bool} (hg : ∀ k, g (g k) = k)
    (hlt : ∀ k < vs.length, g k < vs.length) (v : ℕ) :
    (renumberTypes g vs).getD (g v) true = vs.getD v true := by
  by_cases hv : v < vs.length
  · simp [renumberTypes, List.getD_eq_getElem?_getD, hlt v hv, hg v]
  · have hgv : ¬ g v < vs.length := fun h => hv (by simpa [hg v] using hlt (g v) h)
    simp [renumberTypes, List.getD_eq_getElem?_getD, hgv, hv]

theorem renumberTypes_modify {g : ℕ → ℕ} {vs : List Bool} (hg : ∀ k, g (g k) = k) {v : ℕ}
    (hv : v < vs.length) :
    (renumberTypes g vs).modify (g v) not = renumberTypes g (vs.modify v not) := by
  have hiff : ∀ i, g v = i ↔ v = g i := fun i =>
    ⟨fun h => by rw [← h, hg], fun h => by rw [h, hg]⟩
  refine List.ext_getElem (by simp [renumberTypes]) fun i h1 h2 => ?_
  simp only [renumberTypes, List.getElem_modify, List.getElem_map, List.getElem_range,
    List.length_modify, List.getD_eq_getElem?_getD, List.getElem?_modify, hiff]
  split_ifs with h
  · have hgi : g i < vs.length := h ▸ hv
    simp [hgi]
  · simp

theorem Diagram.Same.setVertices {σ : Type} (vs : List Bool) {e e' : Diagram σ} (h : Same e e') :
    Same (e.setVertices vs) (e'.setVertices vs) :=
  ⟨h.1, rfl, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩

section SetVertices

variable (vs : List Bool) {e e' : Diagram Bool}

theorem Renumber.setVertices (h : Renumber e e') :
    Renumber (e.setVertices vs) (e'.setVertices vs) := by
  obtain ⟨a, ha, b, hb, rfl⟩ := h
  exact ⟨a, ha, b, hb, rfl⟩

theorem MoveR1s.setVertices (h : MoveR1s e e') :
    MoveR1s (e.setVertices vs) (e'.setVertices vs) := by
  obtain ⟨c, hc, hadj, rfl⟩ := h
  exact ⟨c, hc, hadj, rfl⟩

theorem MoveR2.setVertices (h : MoveR2 e e') :
    MoveR2 (e.setVertices vs) (e'.setVertices vs) := by
  obtain ⟨a, ha, b, hb, hs, h1, h2, rfl⟩ := h
  exact ⟨a, ha, b, hb, hs, h1, h2, rfl⟩

theorem MoveR3.setVertices (h : MoveR3 e e') :
    MoveR3 (e.setVertices vs) (e'.setVertices vs) := by
  obtain ⟨a, ha, b, hb, c, hc, hac, h1, h2, h3, h4, h5, rfl⟩ := h
  exact ⟨a, ha, b, hb, c, hc, hac, h1, h2, h3, h4, h5, rfl⟩

theorem MoveOC.setVertices (h : MoveOC e e') :
    MoveOC (e.setVertices vs) (e'.setVertices vs) := by
  obtain ⟨a, ha, b, hb, h1, rfl⟩ := h
  exact ⟨a, ha, b, hb, h1, rfl⟩

theorem MoveCP.setVertices (h : MoveCP e e') :
    MoveCP (e.setVertices vs) (e'.setVertices vs) := by
  obtain ⟨c, hc, k, hk, h1, rfl⟩ := h
  exact ⟨c, hc, k, hk, h1, rfl⟩

theorem MoveFR.setVertices (h : MoveFR e e') :
    MoveFR (e.setVertices vs) (e'.setVertices vs) := by
  obtain ⟨c, hc, rfl | ⟨h1, rfl⟩⟩ := h
  · exact ⟨c, hc, Or.inl rfl⟩
  · exact ⟨c, hc, Or.inr ⟨h1, rfl⟩⟩

theorem MoveW2.setVertices (h : MoveW2 e e') :
    MoveW2 (e.setVertices vs) (e'.setVertices vs) := by
  obtain rfl := h
  exact (rfl : _ = _)

theorem MoveCW.setVertices (h : MoveCW e e') :
    MoveCW (e.setVertices vs) (e'.setVertices vs) := by
  obtain ⟨k, hk, h1, rfl⟩ := h
  exact ⟨k, hk, h1, rfl⟩

end SetVertices

section Renumber

variable {g h : ℕ → ℕ} {d d' : Diagram Bool}

theorem moveR4_renumber (hf : Function.Injective (End.map id g h)) (hg : ∀ k, g (g k) = k)
    (hlt : ∀ k < d.vertices.length, g k < d.vertices.length) (up : Bool) (v c : ℕ) :
    moveR4 up (g v) c (d.renumber g h) = (moveR4 up v c d).renumber g h := by
  have hA : ∀ l, ((d.mapEnds (End.map id g h)).strandFrom (End.leg (g v) l)).isSome =
      (d.strandFrom (End.leg v l)).isSome := fun l =>
    (congrArg Option.isSome (strandFrom_mapEnds hf (End.leg v l) d)).trans (Option.isSome_map ..)
  have hI : ∀ (l : Leg) (x : Mark) (y : Diagram Bool),
      insertAt (End.leg (g v) l) x (y.mapEnds (End.map id g h)) =
        (insertAt (End.leg v l) x y).mapEnds (End.map id g h) := fun l x y =>
    insertAt_mapEnds hf (End.leg v l) x y
  have hP := getD_renumberTypes hg hlt v
  have hS : ∀ (ε : End), ((d.mapEnds (End.map id g h)).setVertices
      (renumberTypes g d.vertices)).strandFrom ε = (d.mapEnds (End.map id g h)).strandFrom ε :=
    fun _ => rfl
  have hB : ∀ (φ : Mark → List Mark), ((d.mapEnds (End.map id g h)).setVertices
      (renumberTypes g d.vertices)).bindMarks φ = ((d.bindMarks φ).mapEnds
        (End.map id g h)).setVertices (renumberTypes g d.vertices) := fun φ =>
    congrArg (fun y => y.setVertices (renumberTypes g d.vertices)) (bindMarks_mapEnds _ φ d)
  have hI' : ∀ (ε : End) (x : Mark) (y : Diagram Bool) (vs : List Bool),
      insertAt ε x (y.setVertices vs) = (insertAt ε x y).setVertices vs := fun _ _ _ _ => rfl
  have hV : ((d.mapEnds (End.map id g h)).setVertices (renumberTypes g d.vertices)).vertices =
      renumberTypes g d.vertices := rfl
  unfold moveR4 Diagram.renumber
  simp only [hS, hA, hV, hP, hB, hI', hI]
  rfl

theorem MoveR4.renumber (hf : Function.Injective (End.map id g h)) (hg : ∀ k, g (g k) = k)
    (hlt : ∀ k < d.vertices.length, g k < d.vertices.length) (hm : MoveR4 d d') :
    MoveR4 (d.renumber g h) (d'.renumber g h) := by
  obtain ⟨up, v, hv, c, hc, h1, rfl⟩ := hm
  refine ⟨up, g v, List.mem_range.2 ?_, c, hc, (nextTo_mapEnds hf _ (End.leg v 0) d).2 h1,
    (moveR4_renumber hf hg hlt up v c).symm⟩
  exact (length_renumberTypes g d.vertices).symm ▸ hlt v (List.mem_range.1 hv)

theorem MoveTV.renumber (hf : Function.Injective (End.map id g h)) (hg : ∀ k, g (g k) = k)
    (hlt : ∀ k < d.vertices.length, g k < d.vertices.length) (hm : MoveTV d d') :
    MoveTV (d.renumber g h) (d'.renumber g h) := by
  obtain ⟨v, hv, h0, h1, h2, rfl⟩ := hm
  have hv' := List.mem_range.1 hv
  have e1 := dropAt_mapEnds hf (End.leg v 0) d
  have e2 := dropAt_mapEnds hf (End.leg v 1) (dropAt (End.leg v 0) d)
  have e3 := dropAt_mapEnds hf (End.leg v 2) (dropAt (End.leg v 1) (dropAt (End.leg v 0) d))
  refine ⟨g v, List.mem_range.2 ((length_renumberTypes g d.vertices).symm ▸ hlt v hv'),
    (nextTo_mapEnds hf _ (End.leg v 0) d).2 h0, ?_, ?_, ?_⟩
  · change NextTo Mark.wen (End.map id g h (End.leg v 1))
      (dropAt (End.map id g h (End.leg v 0)) (d.mapEnds (End.map id g h)))
    rw [e1]
    exact (nextTo_mapEnds hf _ (End.leg v 1) _).2 h1
  · change NextTo Mark.wen (End.map id g h (End.leg v 2))
      (dropAt (End.map id g h (End.leg v 1))
        (dropAt (End.map id g h (End.leg v 0)) (d.mapEnds (End.map id g h))))
    rw [e1, e2]
    exact (nextTo_mapEnds hf _ (End.leg v 2) _).2 h2
  · change ((dropAt (End.leg v 2) (dropAt (End.leg v 1) (dropAt (End.leg v 0) d))).mapEnds
        (End.map id g h)).setVertices (renumberTypes g (d.vertices.modify v not)) =
      (dropAt (End.map id g h (End.leg v 2)) (dropAt (End.map id g h (End.leg v 1))
        (dropAt (End.map id g h (End.leg v 0)) (d.mapEnds (End.map id g h))))).setVertices
        ((renumberTypes g d.vertices).modify (g v) not)
    rw [e1, e2, e3, renumberTypes_modify hg hv']

theorem ORel.vertices_eq (hr : ORel d d') : d'.vertices = d.vertices := by
  obtain ⟨-, -, h | h | h | h | h | h | h | h⟩ := hr
  · exact h.2.1
  · obtain ⟨a, -, b, -, rfl⟩ := h
    rfl
  · obtain ⟨c, -, -, rfl⟩ := h
    rfl
  · obtain ⟨a, -, b, -, -, -, -, rfl⟩ := h
    rfl
  · obtain ⟨a, -, b, -, c, -, -, -, -, -, -, -, rfl⟩ := h
    rfl
  · obtain ⟨up, v, -, c, -, -, rfl⟩ := h
    rfl
  · obtain ⟨a, -, b, -, -, rfl⟩ := h
    rfl
  · obtain ⟨c, -, k, -, -, rfl⟩ := h
    rfl

theorem skeletonEnds_map_renumber {σ : Type} (d : Diagram σ) (hg : ∀ k, g (g k) = k)
    (hlt : ∀ k < d.vertices.length, g k < d.vertices.length) (hh : ∀ k, h (h k) = k)
    (hlt' : ∀ k < d.caps, h k < d.caps) :
    (d.skeletonEnds.map (End.map id g h)).Perm d.skeletonEnds := by
  unfold skeletonEnds
  rw [List.map_append, List.map_append, List.map_map, List.map_flatMap, List.map_map]
  refine List.Perm.append (List.Perm.append (List.Perm.of_eq rfl) ?_) ?_
  · have e : (List.range d.vertices.length).flatMap (fun v =>
        List.map (End.map id g h) [End.leg v 0, End.leg v 1, End.leg v 2]) =
        ((List.range d.vertices.length).map g).flatMap
          (fun v => [End.leg v 0, End.leg v 1, End.leg v 2]) := by
      rw [List.flatMap_map]
      rfl
    rw [e]
    exact (range_map_perm hg hlt).flatMap_right _
  · have e : List.map (End.map id g h ∘ End.cap) (List.range d.caps) =
        ((List.range d.caps).map h).map End.cap := by
      rw [List.map_map]
      rfl
    rw [e]
    exact (range_map_perm hh hlt').map End.cap

theorem Diagram.Valid.renumber {σ : Type} {d : Diagram σ} (hv : d.Valid)
    (hg : ∀ k, g (g k) = k) (hlt : ∀ k < d.vertices.length, g k < d.vertices.length)
    (hh : ∀ k, h (h k) = k) (hlt' : ∀ k < d.caps, h k < d.caps) : (d.renumber g h).Valid := by
  have h1 := hv.mapEnds (skeletonEnds_map_renumber d hg hlt hh hlt')
  refine ⟨?_, h1.2⟩
  have e : (d.renumber g h).skeletonEnds = (d.mapEnds (End.map id g h)).skeletonEnds := by
    unfold skeletonEnds
    change _ ++ (List.range (renumberTypes g d.vertices).length).flatMap _ ++ _ = _
    rw [length_renumberTypes]
    rfl
  rw [e]
  exact h1.1

/-- Renumbering the vertices by an involution `g` of their numbers and the caps by an involution
`h` of theirs carries the relations of orientable w-tangled foams to relations. -/
theorem ORel.renumber (hg : ∀ k, g (g k) = k)
    (hlt : ∀ k < d.vertices.length, g k < d.vertices.length) (hh : ∀ k, h (h k) = k)
    (hlt' : ∀ k < d.caps, h k < d.caps) (hr : ORel d d') :
    ORel (d.renumber g h) (d'.renumber g h) := by
  have hf : Function.Injective (End.map id g h) :=
    End.map_injective Function.injective_id (fun a b hab => by rw [← hg a, hab, hg])
      (fun a b hab => by rw [← hh a, hab, hh])
  have hc := hr.counts_eq
  have hvert := hr.vertices_eq
  have hZ : d'.renumber g h =
      (d'.mapEnds (End.map id g h)).setVertices (renumberTypes g d.vertices) := by
    unfold Diagram.renumber
    rw [hvert]
  have hcap : ∀ k < d.caps, ∃ k' < d.caps, End.map id g h (End.cap k) = End.cap k' :=
    fun k hk => ⟨h k, hlt' k hk, rfl⟩
  obtain ⟨hv, hv', hm⟩ := hr
  refine ⟨hv.renumber hg hlt hh hlt', hv'.renumber hg (by rw [hc.2.1]; exact hlt) hh
    (by rw [hc.2.2]; exact hlt'), ?_⟩
  rcases hm with hm | hm | hm | hm | hm | hm | hm | hm
  · rw [hZ]
    exact Or.inl ((hm.mapEnds _).setVertices _)
  · rw [hZ]
    exact Or.inr (Or.inl ((hm.mapEnds _).setVertices _))
  · rw [hZ]
    exact Or.inr (Or.inr (Or.inl ((hm.mapEnds _).setVertices _)))
  · rw [hZ]
    exact Or.inr (Or.inr (Or.inr (Or.inl ((hm.mapEnds _).setVertices _))))
  · rw [hZ]
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ((hm.mapEnds _).setVertices _)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hm.renumber hf hg hlt))))))
  · rw [hZ]
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ((hm.mapEnds _).setVertices _)))))))
  · rw [hZ]
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ((hm.mapEnds hf hcap).setVertices _)))))))

/-- Renumbering the vertices by an involution `g` of their numbers and the caps by an involution
`h` of theirs carries the relations of w-tangled foams to relations. -/
theorem WRel.renumber (hg : ∀ k, g (g k) = k)
    (hlt : ∀ k < d.vertices.length, g k < d.vertices.length) (hh : ∀ k, h (h k) = k)
    (hlt' : ∀ k < d.caps, h k < d.caps) (hr : WRel d d') :
    WRel (d.renumber g h) (d'.renumber g h) := by
  have hf : Function.Injective (End.map id g h) :=
    End.map_injective Function.injective_id (fun a b hab => by rw [← hg a, hab, hg])
      (fun a b hab => by rw [← hh a, hab, hh])
  have hc := hr.counts_eq
  have hcap : ∀ k < d.caps, ∃ k' < d.caps, End.map id g h (End.cap k) = End.cap k' :=
    fun k hk => ⟨h k, hlt' k hk, rfl⟩
  rcases hr with hr | ⟨hv, hv', hm⟩
  · exact Or.inl (hr.renumber hg hlt hh hlt')
  · refine Or.inr ⟨hv.renumber hg hlt hh hlt', hv'.renumber hg (by rw [hc.2.1]; exact hlt) hh
      (by rw [hc.2.2]; exact hlt'), ?_⟩
    rcases hm with hm | hm | hm | hm
    · obtain ⟨c, hc', rfl | ⟨h1, rfl⟩⟩ := hm
      · exact Or.inl ((MoveFR.mapEnds _ ⟨c, hc', Or.inl rfl⟩).setVertices _)
      · exact Or.inl ((MoveFR.mapEnds _ ⟨c, hc', Or.inr ⟨h1, rfl⟩⟩).setVertices _)
    · obtain rfl := hm
      exact Or.inr (Or.inl ((MoveW2.mapEnds _ (rfl : MoveW2 d _)).setVertices _))
    · obtain ⟨k, hk, h1, rfl⟩ := hm
      exact Or.inr (Or.inr (Or.inl ((MoveCW.mapEnds hf hcap ⟨k, hk, h1, rfl⟩).setVertices _)))
    · exact Or.inr (Or.inr (Or.inr (hm.renumber hf hg hlt)))

/-- With the numbers of the vertices kept, the renumbering only renames the caps. -/
theorem renumber_id_left {σ : Type} (h : ℕ → ℕ) (d : Diagram σ) :
    d.renumber id h = d.mapEnds (End.map id id h) := by
  have e : renumberTypes id d.vertices = d.vertices := by
    refine List.ext_getElem (by simp [renumberTypes]) fun i h1 h2 => ?_
    simp [renumberTypes, List.getD_eq_getElem?_getD, h2]
  unfold Diagram.renumber
  rw [e]
  rfl

/-- Reversing an edge commutes with the renumbering of the vertices and the caps: the edge at
the renamed end of the renumbered diagram is reversed. -/
theorem switch_renumber {σ : Type} (hf : Function.Injective (End.map id g h)) (flip : σ → σ)
    (ε : End) (d : Diagram σ) :
    switch flip (End.map id g h ε) (d.renumber g h) = (switch flip ε d).renumber g h := by
  have hv : (switch flip ε d).vertices = d.vertices := by
    unfold switch
    cases d.strandAt ε <;> rfl
  have hs : ∀ (e : Diagram σ) (vs : List Bool) (ε' : End),
      switch flip ε' (e.setVertices vs) = (switch flip ε' e).setVertices vs := by
    intro e vs ε'
    unfold switch
    change (match e.strandAt ε' with
      | none => _
      | some s => _) = _
    cases e.strandAt ε' <;> rfl
  unfold Diagram.renumber
  rw [hs, switch_mapEnds hf, hv]

end Renumber

/-- The exchange of two numbers below `n` keeps the numbers below `n`. -/
theorem swap_lt {a b n : ℕ} (ha : a < n) (hb : b < n) {k : ℕ} (hk : k < n) :
    Equiv.swap a b k < n := by
  rw [Equiv.swap_apply_def]
  split_ifs <;> assumption

/-! ### The numbering is a labelling: disjoint unions, wiring diagrams, deletion -/

namespace Diagram

variable {σ : Type}

/-- The numbers in an end of the skeleton of a diagram are numbers of a tangle end, of a vertex
or of a cap of the diagram. -/
theorem mem_skeletonEnds_cases {d : Diagram σ} {ε : End} (h : ε ∈ d.skeletonEnds) :
    (∃ k < d.ends, ε = End.tangle k) ∨ (∃ v < d.vertices.length, ∃ l, ε = End.leg v l) ∨
      ∃ c < d.caps, ε = End.cap c := by
  simp only [skeletonEnds, List.mem_append, List.mem_map, List.mem_range, List.mem_flatMap,
    List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with (⟨k, hk, rfl⟩ | ⟨v, hv, rfl | rfl | rfl⟩) | ⟨c, hc, rfl⟩
  · exact Or.inl ⟨k, hk, rfl⟩
  · exact Or.inr (Or.inl ⟨v, hv, 0, rfl⟩)
  · exact Or.inr (Or.inl ⟨v, hv, 1, rfl⟩)
  · exact Or.inr (Or.inl ⟨v, hv, 2, rfl⟩)
  · exact Or.inr (Or.inr ⟨c, hc, rfl⟩)

/-- The ends of the edges of a valid diagram are ends of its skeleton. -/
theorem Valid.ends_mem {d : Diagram σ} (h : d.Valid) {s : Strand} (hs : s ∈ d.strands) :
    s.1 ∈ d.skeletonEnds ∧ s.2.2 ∈ d.skeletonEnds :=
  ⟨h.1.mem_iff.1 (List.mem_flatMap.2 ⟨s, hs, by simp⟩),
    h.1.mem_iff.1 (List.mem_flatMap.2 ⟨s, hs, by simp⟩)⟩

/-- A mark of a valid diagram is a wen or a passage of one of its chords. -/
theorem Valid.mark_lt {d : Diagram σ} (h : d.Valid) {x : Mark} (hx : x ∈ d.marks) :
    x = Mark.wen ∨ ∃ c < d.chords.length, x = Mark.over c ∨ x = Mark.under c := by
  by_cases hw : x = Mark.wen
  · exact Or.inl hw
  · have := h.2.mem_iff.1 (List.mem_filter.2 ⟨hx, by simpa using hw⟩)
    simp only [List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false]
      at this
    exact Or.inr this

end Diagram

/-- Diagrams that are equal on a skeleton have the same marks, up to their order. -/
theorem Diagram.Same.marks_perm {σ : Type} {d d' : Diagram σ} (h : Same d d') :
    d'.marks.Perm d.marks := by
  obtain ⟨-, -, -, -, h5, h6⟩ := h
  have hl : d'.loops.flatten.Perm d.loops.flatten := by
    refine List.perm_iff_count.2 fun x => ?_
    have e : ∀ L : List (List Mark), L.flatten.count x =
        ((L.map fun w => (w : Cycle Mark)).map fun c => c.toMultiset.count x).sum := by
      intro L
      induction L with
      | nil => rfl
      | cons w L ih =>
        rw [List.flatten_cons, List.count_append, ih]
        change _ = Multiset.count x (w : Cycle Mark).toMultiset + _
        rw [Cycle.coe_toMultiset, Multiset.coe_count]
        rfl
    rw [e, e]
    exact (h6.map _).sum_eq
  unfold marks words
  rw [List.flatten_append, List.flatten_append]
  exact ((h5.map _).flatten).append hl

/-- A diagram equal, as a diagram on a skeleton, to a valid diagram is valid. -/
theorem Diagram.Same.valid {σ : Type} {d d' : Diagram σ} (h : Same d d') (hd : d.Valid) :
    d'.Valid := by
  refine ⟨?_, ?_⟩
  · have e : d'.skeletonEnds = d.skeletonEnds := by
      unfold skeletonEnds
      rw [h.1, h.2.1, h.2.2.1]
    rw [e]
    exact (List.Perm.flatMap_right _ h.2.2.2.2.1).trans hd.1
  · rw [h.2.2.2.1]
    exact (h.marks_perm.filter _).trans hd.2

/-- The disjoint union is commutative up to the numbering: the disjoint union of a valid diagram
`d₁` and a diagram `d₂` in the other order is, as a diagram on a skeleton, their disjoint union
with its tangle ends, vertices, caps and chords renumbered so that the numbers of `d₁` come
after those of `d₂`. -/
theorem Diagram.juxt_comm {σ : Type} {d₁ : Diagram σ} (h₁ : d₁.Valid) (d₂ : Diagram σ)
    {t g h c : ℕ → ℕ} (ht : ∀ k < d₁.ends, t k = k + d₂.ends) (ht' : ∀ k, t (k + d₁.ends) = k)
    (hg : ∀ k < d₁.vertices.length, g k = k + d₂.vertices.length)
    (hg' : ∀ k, g (k + d₁.vertices.length) = k)
    (hh : ∀ k < d₁.caps, h k = k + d₂.caps) (hh' : ∀ k, h (k + d₁.caps) = k)
    (hc : ∀ k < d₁.chords.length, c k = k + d₂.chords.length)
    (hc' : ∀ k, c (k + d₁.chords.length) = k) :
    Same (juxt d₂ d₁)
      (((((juxt d₁ d₂).mapEnds (End.map t g h)).mapMarks (Mark.map c)).setVertices
        (d₂.vertices ++ d₁.vertices)).setChords (d₂.chords ++ d₁.chords)) := by
  have hE₁ : ∀ ε ∈ d₁.skeletonEnds, End.map t g h ε =
      End.map (· + d₂.ends) (· + d₂.vertices.length) (· + d₂.caps) ε := by
    intro ε hε
    rcases mem_skeletonEnds_cases hε with ⟨k, hk, rfl⟩ | ⟨v, hv, l, rfl⟩ | ⟨k, hk, rfl⟩
    · exact congrArg End.tangle (ht k hk)
    · exact congrArg (fun v => End.leg v l) (hg v hv)
    · exact congrArg End.cap (hh k hk)
  have hE₂ : ∀ ε : End, End.map t g h
      (End.map (· + d₁.ends) (· + d₁.vertices.length) (· + d₁.caps) ε) = ε := by
    rintro (k | ⟨v, l⟩ | k)
    · exact congrArg End.tangle (ht' k)
    · exact congrArg (fun v => End.leg v l) (hg' v)
    · exact congrArg End.cap (hh' k)
  have hM₁ : ∀ x ∈ d₁.marks, Mark.map c x = Mark.map (· + d₂.chords.length) x := by
    intro x hx
    rcases h₁.mark_lt hx with rfl | ⟨k, hk, rfl | rfl⟩
    · rfl
    · exact congrArg Mark.over (hc k hk)
    · exact congrArg Mark.under (hc k hk)
  have hM₂ : ∀ x : Mark, Mark.map c (Mark.map (· + d₁.chords.length) x) = x := by
    rintro ((k | k) | _)
    · exact congrArg Mark.over (hc' k)
    · exact congrArg Mark.under (hc' k)
    · rfl
  have hw₁ : ∀ w ∈ d₁.words, w.map (Mark.map c) = w.map (Mark.map (· + d₂.chords.length)) :=
    fun w hw => List.map_congr_left fun x hx => hM₁ x (List.mem_flatten.2 ⟨w, hw, hx⟩)
  have hw₂ : ∀ w : List Mark,
      (w.map (Mark.map (· + d₁.chords.length))).map (Mark.map c) = w := fun w => by
    rw [List.map_map]
    conv_rhs => rw [← List.map_id w]
    exact List.map_congr_left fun x _ => hM₂ x
  refine ⟨Nat.add_comm .., rfl, Nat.add_comm .., rfl, ?_, ?_⟩
  · change (((d₁.strands ++ d₂.strands.map _).map _).map _).Perm (d₂.strands ++ d₁.strands.map _)
    rw [List.map_append, List.map_append, List.map_map, List.map_map, List.map_map]
    have e₁ : d₁.strands.map ((fun s : Strand => (s.1, s.2.1.map (Mark.map c), s.2.2)) ∘
        fun s : Strand => (End.map t g h s.1, s.2.1, End.map t g h s.2.2)) =
        d₁.strands.map fun s => (End.map (· + d₂.ends) (· + d₂.vertices.length) (· + d₂.caps) s.1,
          s.2.1.map (Mark.map (· + d₂.chords.length)),
          End.map (· + d₂.ends) (· + d₂.vertices.length) (· + d₂.caps) s.2.2) := by
      refine List.map_congr_left fun s hs => ?_
      have hm := h₁.ends_mem hs
      dsimp only [Function.comp_def]
      rw [hE₁ _ hm.1, hE₁ _ hm.2, hw₁ _ (List.mem_append_left _ (List.mem_map_of_mem hs))]
    have e₂ : d₂.strands.map (((fun s : Strand => (s.1, s.2.1.map (Mark.map c), s.2.2)) ∘
        fun s : Strand => (End.map t g h s.1, s.2.1, End.map t g h s.2.2)) ∘
        fun s : Strand => (End.map (· + d₁.ends) (· + d₁.vertices.length) (· + d₁.caps) s.1,
          s.2.1.map (Mark.map (· + d₁.chords.length)),
          End.map (· + d₁.ends) (· + d₁.vertices.length) (· + d₁.caps) s.2.2)) = d₂.strands := by
      conv_rhs => rw [← List.map_id d₂.strands]
      refine List.map_congr_left fun s _ => ?_
      dsimp only [Function.comp_def]
      rw [hE₂, hE₂, hw₂]
      rfl
    rw [e₁, e₂]
    exact List.perm_append_comm
  · have hl : ((d₁.loops ++ d₂.loops.map fun w => w.map (Mark.map (· + d₁.chords.length))).map
        fun w => w.map (Mark.map c)).Perm
        (d₂.loops ++ d₁.loops.map fun w => w.map (Mark.map (· + d₂.chords.length))) := by
      rw [List.map_append, List.map_map]
      have e₁ : d₁.loops.map (fun w => w.map (Mark.map c)) =
          d₁.loops.map fun w => w.map (Mark.map (· + d₂.chords.length)) :=
        List.map_congr_left fun w hw => hw₁ w (List.mem_append_right _ hw)
      have e₂ : d₂.loops.map ((fun w : List Mark => w.map (Mark.map c)) ∘
          fun w : List Mark => w.map (Mark.map (· + d₁.chords.length))) = d₂.loops := by
        conv_rhs => rw [← List.map_id d₂.loops]
        exact List.map_congr_left fun w _ => hw₂ w
      rw [e₁, e₂]
      exact List.perm_append_comm
    exact (List.Perm.flatMap_right (fun a : List Mark => [(a : Cycle Mark)]) hl).map _

namespace Diagram

variable {σ : Type} {f : End → End}

/-- An injective renaming of the ends is injective on the edges. -/
theorem strandMap_injective (hf : Function.Injective f) :
    Function.Injective fun s : Strand => (f s.1, s.2.1, f s.2.2) := by
  intro s t h
  exact Prod.ext (hf (congrArg Prod.fst h))
    (Prod.ext (congrArg (fun x => x.2.1) h) (hf (congrArg (fun x => x.2.2) h)))

/-- The edge that stops at a renamed end, for an injective renaming of the ends. -/
theorem strandInto_mapEnds (hf : Function.Injective f) (ε : End) (d : Diagram σ) :
    (d.mapEnds f).strandInto (f ε) =
      (d.strandInto ε).map fun s => (f s.1, s.2.1, f s.2.2) := by
  unfold strandInto
  rw [strands_mapEnds, List.find?_map]
  congr 1
  refine congrArg (fun p => List.find? p d.strands) (funext fun s => ?_)
  simp [hf.eq_iff]

/-- An injective renaming of the ends keeps the direction of every end. -/
theorem isOut_mapEnds (hf : Function.Injective f) (ε : End) (d : Diagram σ) :
    (d.mapEnds f).isOut (f ε) = d.isOut ε := by
  unfold isOut
  rw [strandInto_mapEnds hf, Option.isSome_map]

/-- Two renamings of the ends compose. -/
theorem mapEnds_mapEnds (f g : End → End) (d : Diagram σ) :
    (d.mapEnds f).mapEnds g = d.mapEnds (g ∘ f) := by
  simp only [mapEnds, setStrands, mk, strands, loops, ends, vertices, caps, chords,
    List.map_map, Function.comp_def]
  rfl

/-- Joining two edges at an end commutes with an injective renaming of the ends. -/
theorem fuse_mapEnds (hf : Function.Injective f) (ε : End) (d : Diagram σ) :
    fuse (f ε) (d.mapEnds f) = (fuse ε d).mapEnds f := by
  unfold fuse
  rw [strandInto_mapEnds hf, strandFrom_mapEnds hf]
  cases hx : d.strandInto ε with
  | none => rfl
  | some x =>
    cases hy : d.strandFrom ε with
    | none => rfl
    | some y =>
      simp only [Option.map_some, (strandMap_injective hf).eq_iff]
      split_ifs with hxy
      · simp only [mapEnds, setStrands, setLoops, mk, strands, loops, ends, vertices, caps,
          chords]
        rw [List.map_erase (strandMap_injective hf)]
      · simp only [mapEnds, setStrands, mk, strands, loops, ends, vertices, caps,
          chords, List.map_cons]
        rw [List.map_erase (strandMap_injective hf), List.map_erase (strandMap_injective hf)]

/-- A renaming of the vertices and the caps, which keeps the tangle ends, commutes with the
gluing of two tangle ends. -/
theorem contract_mapEnds {g h : ℕ → ℕ} (hf : Function.Injective (End.map id g h)) (i j : ℕ)
    (d : Diagram σ) :
    contract i j (d.mapEnds (End.map id g h)) = (contract i j d).mapEnds (End.map id g h) := by
  have hO : ∀ k, (d.mapEnds (End.map id g h)).isOut (End.tangle k) = d.isOut (End.tangle k) :=
    fun k => isOut_mapEnds hf (End.tangle k) d
  have hc : ∀ t : ℕ → ℕ, End.map t id id ∘ End.map id g h = End.map id g h ∘ End.map t id id := by
    intro t
    funext ε
    rcases ε with k | ⟨v, l⟩ | c <;> rfl
  unfold contract
  rw [hO, hO]
  change (if i < d.ends ∧ j < d.ends ∧ i ≠ j ∧ d.isOut (End.tangle i) ≠ d.isOut (End.tangle j)
    then _ else _) = _
  split_ifs with hcond
  · dsimp only
    rw [mapEnds_mapEnds, hc, ← mapEnds_mapEnds]
    change ((fuse (End.map id g h (End.tangle i)) _).mapEnds _).setEnds _ = _
    rw [fuse_mapEnds hf, mapEnds_mapEnds, hc, ← mapEnds_mapEnds]
    rfl
  · rfl

/-- A renaming of the vertices and the caps commutes with the gluing of a list of pairs of
tangle ends. -/
theorem contractLast_mapEnds {g h : ℕ → ℕ} (hf : Function.Injective (End.map id g h)) (n : ℕ) :
    ∀ (m : ℕ) (d : Diagram σ), contractLast n m (d.mapEnds (End.map id g h)) =
      (contractLast n m d).mapEnds (End.map id g h)
  | 0, _ => rfl
  | m + 1, d => by
    change contractLast n m (contract _ _ _) = (contractLast n m (contract _ _ _)).mapEnds _
    rw [contract_mapEnds hf, contractLast_mapEnds hf n m]

/-- A renaming of the vertices and the caps keeps the directions of the tangle ends. -/
theorem boundary_mapEnds {g h : ℕ → ℕ} (hf : Function.Injective (End.map id g h))
    (d : Diagram σ) : (d.mapEnds (End.map id g h)).boundary = d.boundary := by
  unfold boundary
  exact List.map_congr_left fun k _ => isOut_mapEnds hf (End.tangle k) d

/-- A renaming of the vertices and the caps commutes with the action of a wiring diagram. -/
theorem rewire_mapEnds {g h : ℕ → ℕ} (hf : Function.Injective (End.map id g h))
    {ins : List (List Bool)} {out : List Bool} (D : WiringDiagram ins out) (d : Diagram σ) :
    rewire D (d.mapEnds (End.map id g h)) = (rewire D d).mapEnds (End.map id g h) := by
  unfold rewire
  rw [boundary_mapEnds hf]
  split_ifs with hb
  · have e : juxt (ofWiring D) (d.mapEnds (End.map id g h)) =
        (juxt (ofWiring D) d).mapEnds (End.map id g h) := by
      simp only [juxt, mapEnds, setStrands, mk, strands, loops, ends, vertices, caps, chords,
        List.map_append, List.map_map, Function.comp_def, ofWiring]
      refine congrArg (fun x => (_, _, _, x, _, _)) (congrArg₂ (· ++ ·) ?_ ?_)
      · rfl
      · refine List.map_congr_left fun s _ => ?_
        rcases s with ⟨a, w, b⟩
        rcases a with k | ⟨v, l⟩ | c <;> rcases b with k' | ⟨v', l'⟩ | c' <;> rfl
    rw [e, contractLast_mapEnds hf]
  · rfl

/-- A renaming of the vertices and the caps commutes with the deletion of a long strand. -/
theorem delete_mapEnds {g h : ℕ → ℕ} (hf : Function.Injective (End.map id g h)) (ε : End)
    (d : Diagram σ) :
    Diagram.delete (End.map id g h ε) (d.mapEnds (End.map id g h)) =
      (Diagram.delete ε d).mapEnds (End.map id g h) := by
  have hc : ∀ t : ℕ → ℕ, End.map t id id ∘ End.map id g h = End.map id g h ∘ End.map t id id := by
    intro t
    funext ε
    rcases ε with k | ⟨v, l⟩ | c <;> rfl
  unfold Diagram.delete
  rw [strandAt_mapEnds hf]
  cases hs : d.strandAt ε with
  | none => rfl
  | some s =>
    rcases s with ⟨a, w, b⟩
    rcases a with i | ⟨v, l⟩ | c
    · rcases b with j | ⟨v', l'⟩ | c'
      · change (if i < d.ends ∧ j < d.ends ∧ i ≠ j then _ else _) =
          mapEnds _ (if i < d.ends ∧ j < d.ends ∧ i ≠ j then _ else _)
        split_ifs with hcond
        · dsimp only
          have e : (d.mapEnds (End.map id g h)).setStrands
              ((d.mapEnds (End.map id g h)).strands.erase (End.tangle i, w, End.tangle j)) =
              (d.setStrands (d.strands.erase (End.tangle i, w, End.tangle j))).mapEnds
                (End.map id g h) := by
            have := List.map_erase (strandMap_injective hf)
              (a := (End.tangle i, w, End.tangle j)) d.strands
            change Diagram.mk d.ends d.vertices d.caps ((d.strands.map fun s =>
              (End.map id g h s.1, s.2.1, End.map id g h s.2.2)).erase
                (End.tangle i, w, End.tangle j)) d.loops d.chords =
              Diagram.mk d.ends d.vertices d.caps ((d.strands.erase
                (End.tangle i, w, End.tangle j)).map fun s =>
                  (End.map id g h s.1, s.2.1, End.map id g h s.2.2)) d.loops d.chords
            rw [this]
            rfl
          change (mapEnds (End.map (shiftDown [i, j]) id id) (removeChords _
            ((d.mapEnds (End.map id g h)).setStrands ((d.mapEnds (End.map id g h)).strands.erase
              (End.tangle i, w, End.tangle j))))).setEnds _ = _
          have hset : ∀ (Z : Diagram σ) (G : End → End) (m : ℕ),
              (Z.mapEnds G).setEnds m = (Z.setEnds m).mapEnds G :=
            fun _ _ _ => rfl
          have hends : (d.mapEnds (End.map id g h)).ends = d.ends := rfl
          rw [e, removeChords_mapEnds, mapEnds_mapEnds, hc, ← mapEnds_mapEnds, hset, hends]
        · rfl
      · rfl
      · rfl
    · rfl
    · rfl

/-- Joining two edges at an end does not look at the types of the vertices. -/
theorem fuse_setVertices (ε : End) (vs : List Bool) (d : Diagram σ) :
    fuse ε (d.setVertices vs) = (fuse ε d).setVertices vs := by
  unfold fuse
  change (match d.strandInto ε, d.strandFrom ε with
    | some x, some y => _
    | some _, none => _
    | none, _ => _) = _
  cases d.strandInto ε with
  | none => rfl
  | some x =>
    cases d.strandFrom ε with
    | none => rfl
    | some y =>
      dsimp only
      split_ifs <;> rfl

/-- The gluing of two tangle ends does not look at the types of the vertices. -/
theorem contract_setVertices (i j : ℕ) (vs : List Bool) (d : Diagram σ) :
    contract i j (d.setVertices vs) = (contract i j d).setVertices vs := by
  unfold contract
  change (if i < d.ends ∧ j < d.ends ∧ i ≠ j ∧ d.isOut (End.tangle i) ≠ d.isOut (End.tangle j)
    then _ else _) = _
  split_ifs with hcond
  · dsimp only
    change ((fuse (End.tangle i) ((d.mapEnds _).setVertices vs)).mapEnds _).setEnds _ = _
    rw [fuse_setVertices]
    rfl
  · rfl

/-- The gluing of a list of pairs of tangle ends does not look at the types of the vertices. -/
theorem contractLast_setVertices (n : ℕ) (vs : List Bool) :
    ∀ (m : ℕ) (d : Diagram σ),
      contractLast n m (d.setVertices vs) = (contractLast n m d).setVertices vs
  | 0, _ => rfl
  | m + 1, d => by
    change contractLast n m (contract _ _ _) = (contractLast n m (contract _ _ _)).setVertices _
    rw [contract_setVertices, contractLast_setVertices n vs m]

/-- The action of a wiring diagram does not look at the types of the vertices. -/
theorem rewire_setVertices {ins : List (List Bool)} {out : List Bool} (D : WiringDiagram ins out)
    (vs : List Bool) (d : Diagram σ) :
    rewire D (d.setVertices vs) = (rewire D d).setVertices vs := by
  unfold rewire
  change (if d.boundary = ins.flatten then _ else _) = _
  split_ifs with hb
  · change contractLast _ _ ((juxt (ofWiring D) d).setVertices vs) = _
    rw [contractLast_setVertices]
  · rfl

/-- The deletion of a long strand does not look at the types of the vertices. -/
theorem delete_setVertices (ε : End) (vs : List Bool) (d : Diagram σ) :
    Diagram.delete ε (d.setVertices vs) = (Diagram.delete ε d).setVertices vs := by
  unfold Diagram.delete
  change (match d.strandAt ε with
    | some (End.tangle i, w, End.tangle j) => _
    | some (End.tangle _, _, Sum.inr _) => _
    | some (Sum.inr _, _, _) => _
    | none => _) = _
  cases d.strandAt ε with
  | none => rfl
  | some s =>
    rcases s with ⟨a, w, b⟩
    rcases a with i | ⟨v, l⟩ | c
    · rcases b with j | ⟨v', l'⟩ | c'
      · change (if i < d.ends ∧ j < d.ends ∧ i ≠ j then _ else _) =
          setVertices (if i < d.ends ∧ j < d.ends ∧ i ≠ j then _ else _) vs
        split_ifs <;> rfl
      · rfl
      · rfl
    · rfl
    · rfl

/-- The action of a wiring diagram keeps the types of the vertices. -/
theorem vertices_rewire {ins : List (List Bool)} {out : List Bool} (D : WiringDiagram ins out)
    (d : Diagram σ) : (rewire D d).vertices = d.vertices := by
  have h : rewire D d = (rewire D d).setVertices d.vertices := rewire_setVertices D d.vertices d
  exact (congrArg vertices h).trans rfl

/-- The deletion of a long strand keeps the types of the vertices. -/
theorem vertices_delete (ε : End) (d : Diagram σ) :
    (Diagram.delete ε d).vertices = d.vertices := by
  have h : Diagram.delete ε d = (Diagram.delete ε d).setVertices d.vertices :=
    delete_setVertices ε d.vertices d
  exact (congrArg vertices h).trans rfl

end Diagram

section Renumber

variable {σ : Type} {g h : ℕ → ℕ}

/-- Renumbering the vertices and the caps commutes with the action of a wiring diagram. -/
theorem rewire_renumber (hf : Function.Injective (End.map id g h))
    {ins : List (List Bool)} {out : List Bool} (D : WiringDiagram ins out) (d : Diagram σ) :
    rewire D (d.renumber g h) = (rewire D d).renumber g h := by
  unfold Diagram.renumber
  rw [rewire_setVertices, rewire_mapEnds hf, vertices_rewire]

/-- Renumbering the vertices and the caps commutes with the deletion of a long strand. -/
theorem delete_renumber (hf : Function.Injective (End.map id g h)) (ε : End) (d : Diagram σ) :
    Diagram.delete (End.map id g h ε) (d.renumber g h) = (Diagram.delete ε d).renumber g h := by
  unfold Diagram.renumber
  rw [delete_setVertices, delete_mapEnds hf, vertices_delete]

/-- Renumbering the vertices and the caps commutes with wenjugation. -/
theorem wenjugate_renumber {d : Diagram Bool}
    (hlt : ∀ k < d.vertices.length, g k < d.vertices.length) :
    wenjugate (d.renumber g h) = (wenjugate d).renumber g h := by
  have e : (renumberTypes g d.vertices).map not = renumberTypes g (d.vertices.map not) := by
    refine List.ext_getElem (by simp [renumberTypes]) fun i h1 h2 => ?_
    have hi : i < d.vertices.length := by simpa [renumberTypes] using h1
    simp [renumberTypes, List.getD_eq_getElem?_getD, hlt i hi]
  change (((d.mapEnds (End.map id g h)).setChords (d.chords.map not)).setVertices
    ((renumberTypes g d.vertices).map not)) = _
  rw [e]
  rfl

/-- The types of the vertices of a disjoint union, when only the vertices of the left diagram
are renumbered. -/
theorem renumberTypes_append_left {vs : List Bool} (ws : List Bool)
    (hg : ∀ k, vs.length ≤ k → g k = k) (hlt : ∀ k < vs.length, g k < vs.length) :
    renumberTypes g (vs ++ ws) = renumberTypes g vs ++ ws := by
  refine List.ext_getElem (by simp [renumberTypes]) fun i h1 h2 => ?_
  by_cases hi : i < vs.length
  · have := hlt i hi
    simp [renumberTypes, List.getD_eq_getElem?_getD, hi, this, List.getElem?_append_left]
  · have hi' : vs.length ≤ i := Nat.le_of_not_lt hi
    have h3 : i < vs.length + ws.length := by simpa [renumberTypes] using h1
    have h4 : i - vs.length < ws.length := by omega
    rw [List.getElem_append_right (by simpa [renumberTypes] using hi')]
    simp [renumberTypes, List.getD_eq_getElem?_getD, hg i hi', List.getElem?_append_right hi', h4]

/-- The disjoint union with a diagram on the right commutes with a renumbering of the vertices
and the caps of the left diagram. -/
theorem juxt_renumber_left {d : Diagram σ} (hg : ∀ k, d.vertices.length ≤ k → g k = k)
    (hlt : ∀ k < d.vertices.length, g k < d.vertices.length) (hh : ∀ k, d.caps ≤ k → h k = k)
    (e : Diagram σ) : juxt (d.renumber g h) e = (juxt d e).renumber g h := by
  have hF : ∀ ε : End, End.map id g h
      (End.map (· + d.ends) (· + d.vertices.length) (· + d.caps) ε) =
      End.map (· + d.ends) (· + d.vertices.length) (· + d.caps) ε := by
    rintro (k | ⟨v, l⟩ | c)
    · rfl
    · exact congrArg (fun v => End.leg v l) (hg _ (Nat.le_add_left ..))
    · exact congrArg End.cap (hh _ (Nat.le_add_left ..))
  change Diagram.mk (d.ends + e.ends) (renumberTypes g d.vertices ++ e.vertices) (d.caps + e.caps)
    ((d.strands.map fun s => (End.map id g h s.1, s.2.1, End.map id g h s.2.2)) ++
      e.strands.map fun s => (End.map (· + d.ends) (· + (renumberTypes g d.vertices).length)
        (· + d.caps) s.1, s.2.1.map (Mark.map (· + d.chords.length)),
        End.map (· + d.ends) (· + (renumberTypes g d.vertices).length) (· + d.caps) s.2.2))
    (d.loops ++ e.loops.map fun w => w.map (Mark.map (· + d.chords.length)))
    (d.chords ++ e.chords) =
    Diagram.mk (d.ends + e.ends) (renumberTypes g (d.vertices ++ e.vertices)) (d.caps + e.caps)
      ((d.strands ++ e.strands.map fun s => (End.map (· + d.ends) (· + d.vertices.length)
        (· + d.caps) s.1, s.2.1.map (Mark.map (· + d.chords.length)),
        End.map (· + d.ends) (· + d.vertices.length) (· + d.caps) s.2.2)).map
        fun s => (End.map id g h s.1, s.2.1, End.map id g h s.2.2))
      (d.loops ++ e.loops.map fun w => w.map (Mark.map (· + d.chords.length)))
      (d.chords ++ e.chords)
  rw [renumberTypes_append_left _ hg hlt, length_renumberTypes, List.map_append, List.map_map]
  congr 5
  funext s
  dsimp only [Function.comp_def]
  rw [hF, hF]

/-- The types of the vertices of a disjoint union, when only the vertices of the right diagram
are renumbered, by the renumbering shifted by the number of vertices on the left. -/
theorem renumberTypes_append_right {g' : ℕ → ℕ} (ws vs : List Bool)
    (hg1 : ∀ k < ws.length, g' k = k) (hg2 : ∀ k, g' (k + ws.length) = g k + ws.length) :
    renumberTypes g' (ws ++ vs) = ws ++ renumberTypes g vs := by
  refine List.ext_getElem (by simp [renumberTypes]) fun i h1 h2 => ?_
  by_cases hi : i < ws.length
  · simp [renumberTypes, List.getD_eq_getElem?_getD, hi, hg1 i hi, List.getElem?_append_left,
      List.getElem_append_left]
  · have hi' : ws.length ≤ i := Nat.le_of_not_lt hi
    have e : g' i = g (i - ws.length) + ws.length := by
      rw [← hg2, Nat.sub_add_cancel hi']
    rw [List.getElem_append_right hi']
    simp [renumberTypes, List.getD_eq_getElem?_getD, e, List.getElem?_append_right]

/-- The disjoint union with a valid diagram on the left commutes with a renumbering of the
vertices and the caps of the right diagram: the renumbering is shifted by the numbers of
vertices and caps of the left diagram. -/
theorem juxt_renumber_right {d e : Diagram σ} (he : e.Valid) {g' h' : ℕ → ℕ}
    (hg1 : ∀ k < e.vertices.length, g' k = k)
    (hg2 : ∀ k, g' (k + e.vertices.length) = g k + e.vertices.length)
    (hh1 : ∀ k < e.caps, h' k = k) (hh2 : ∀ k, h' (k + e.caps) = h k + e.caps) :
    juxt e (d.renumber g h) = (juxt e d).renumber g' h' := by
  have hF : ∀ ε : End, End.map id g' h'
      (End.map (· + e.ends) (· + e.vertices.length) (· + e.caps) ε) =
      End.map (· + e.ends) (· + e.vertices.length) (· + e.caps) (End.map id g h ε) := by
    rintro (k | ⟨v, l⟩ | c)
    · rfl
    · exact congrArg (fun v => End.leg v l) (hg2 v)
    · exact congrArg End.cap (hh2 c)
  have hE : ∀ ε ∈ e.skeletonEnds, End.map id g' h' ε = ε := by
    intro ε hε
    rcases mem_skeletonEnds_cases hε with ⟨k, hk, rfl⟩ | ⟨v, hv, l, rfl⟩ | ⟨c, hc, rfl⟩
    · rfl
    · exact congrArg (fun v => End.leg v l) (hg1 v hv)
    · exact congrArg End.cap (hh1 c hc)
  change Diagram.mk (e.ends + d.ends) (e.vertices ++ renumberTypes g d.vertices) (e.caps + d.caps)
    (e.strands ++ (d.strands.map fun s => (End.map id g h s.1, s.2.1, End.map id g h s.2.2)).map
      fun s => (End.map (· + e.ends) (· + e.vertices.length) (· + e.caps) s.1,
        s.2.1.map (Mark.map (· + e.chords.length)),
        End.map (· + e.ends) (· + e.vertices.length) (· + e.caps) s.2.2))
    (e.loops ++ d.loops.map fun w => w.map (Mark.map (· + e.chords.length)))
    (e.chords ++ d.chords) =
    Diagram.mk (e.ends + d.ends) (renumberTypes g' (e.vertices ++ d.vertices)) (e.caps + d.caps)
      ((e.strands ++ d.strands.map fun s => (End.map (· + e.ends) (· + e.vertices.length)
        (· + e.caps) s.1, s.2.1.map (Mark.map (· + e.chords.length)),
        End.map (· + e.ends) (· + e.vertices.length) (· + e.caps) s.2.2)).map
        fun s => (End.map id g' h' s.1, s.2.1, End.map id g' h' s.2.2))
      (e.loops ++ d.loops.map fun w => w.map (Mark.map (· + e.chords.length)))
      (e.chords ++ d.chords)
  rw [renumberTypes_append_right _ _ hg1 hg2, List.map_append, List.map_map, List.map_map]
  have e1 : e.strands.map (fun s => (End.map id g' h' s.1, s.2.1, End.map id g' h' s.2.2)) =
      e.strands := by
    conv_rhs => rw [← List.map_id e.strands]
    refine List.map_congr_left fun s hs => ?_
    have hm := he.ends_mem hs
    rw [hE _ hm.1, hE _ hm.2]
    rfl
  rw [e1]
  refine congrArg (fun x => Diagram.mk (e.ends + d.ends) (e.vertices ++ renumberTypes g d.vertices)
    (e.caps + d.caps) (e.strands ++ x)
    (e.loops ++ d.loops.map fun w => w.map (Mark.map (· + e.chords.length)))
    (e.chords ++ d.chords)) (List.map_congr_left fun s _ => ?_)
  dsimp only [Function.comp_def]
  rw [hF, hF]

end Renumber

/-- The relations of w-tangled foams keep the ends of every edge: the edges of two related
diagrams run between the same pairs of ends, up to the order in which they are listed. -/
theorem WRel.ends_perm {d d' : Diagram Bool} (h : WRel d d') :
    (d'.strands.map fun s => (s.1, s.2.2)).Perm (d.strands.map fun s => (s.1, s.2.2)) := by
  have := h.edgeParities_perm.map fun t : End × Bool × End => (t.1, t.2.2)
  unfold Diagram.edgeParities edgeParitiesOf at this
  rwa [List.map_map, List.map_map] at this

end WFoamB
