import Canon.Lemmas.WFoam.ArrowSplit
import Canon.Lemmas.WFoam.WenCancel

/-!
# Keeping some of the arrows of an arrow diagram

Removing the arrows listed in `cs` from an arrow diagram (`WFoamB.Diagram.removeChords`)
removes their ends from every word and renumbers the arrows that are left. In the space of
arrow diagrams the numbering of the arrows does not matter, so the class of the result is the
class of any valid diagram obtained from the given one by removing these ends and renaming
the other arrows (`WFoamB.ArrowSpace.of_eq_of_restrict`). This file also shows that the
operations on diagrams that only cut, join and reverse the words of the edges commute with
any map of words that respects concatenation.
-/

namespace WFoamB

open Diagram

/-- The mark `x` survives the removal of the chords listed in `cs`: it is a wen or an end of a
chord that is not listed. -/
def Mark.survives (cs : List ℕ) (x : Mark) : Bool :=
  decide (∀ c ∈ cs, x.chord ≠ some c)

/-- A wen survives the removal of any chords. -/
@[simp] theorem Mark.survives_wen (cs : List ℕ) : Mark.survives cs Mark.wen = true :=
  decide_eq_true fun _ _ h => by cases h

/-- The tail of the chord `c` survives the removal of the chords listed in `cs` exactly when `c` is
not listed. -/
@[simp] theorem Mark.survives_over (cs : List ℕ) (c : ℕ) :
    Mark.survives cs (Mark.over c) = decide (c ∉ cs) := by
  unfold Mark.survives
  refine decide_eq_decide.2 ⟨fun h hc => h c hc rfl, fun h a ha e => ?_⟩
  cases e
  exact h ha

/-- The head of the chord `c` survives the removal of the chords listed in `cs` exactly when `c` is
not listed. -/
@[simp] theorem Mark.survives_under (cs : List ℕ) (c : ℕ) :
    Mark.survives cs (Mark.under c) = decide (c ∉ cs) := by
  unfold Mark.survives
  refine decide_eq_decide.2 ⟨fun h hc => h c hc rfl, fun h a ha e => ?_⟩
  cases e
  exact h ha

/-- The word left of `w` when the ends of the chords listed in `cs` are removed and the other
chords are renamed by `f`. -/
def Mark.restrict (cs : List ℕ) (f : ℕ → ℕ) (w : List Mark) : List Mark :=
  (w.filter (Mark.survives cs)).map (Mark.map f)

/-- The restriction of the empty word is empty. -/
theorem Mark.restrict_nil (cs : List ℕ) (f : ℕ → ℕ) : Mark.restrict cs f [] = [] := rfl

/-- The restriction of a concatenation of two words is the concatenation of their restrictions. -/
theorem Mark.restrict_append (cs : List ℕ) (f : ℕ → ℕ) (u v : List Mark) :
    Mark.restrict cs f (u ++ v) = Mark.restrict cs f u ++ Mark.restrict cs f v := by
  unfold Mark.restrict
  rw [List.filter_append, List.map_append]

/-- The restriction of a reversed word is the restriction of the word, reversed. -/
theorem Mark.restrict_reverse (cs : List ℕ) (f : ℕ → ℕ) (u : List Mark) :
    Mark.restrict cs f u.reverse = (Mark.restrict cs f u).reverse := by
  unfold Mark.restrict
  rw [List.filter_reverse, List.map_reverse]

/-- Restriction keeps the number of wens of a word. -/
theorem Mark.wenCount_restrict (cs : List ℕ) (f : ℕ → ℕ) (u : List Mark) :
    wenCount (Mark.restrict cs f u) = wenCount u := by
  unfold Mark.restrict
  rw [ArrowFlow.wenCount_map, wenCount_filter _ (Mark.survives_wen cs)]

namespace Diagram

variable {σ : Type}

/-- Removing the chords listed in `cs` removes their ends from every word and renames the other
chords. -/
theorem removeChords_eq (cs : List ℕ) (d : Diagram σ) : ∃ f : ℕ → ℕ,
    removeChords cs d =
      (d.mapWords (Mark.restrict cs f)).setChords (removeChords cs d).chords := by
  refine ⟨shiftDown ((List.range d.chords.length).filter
    (fun c => decide (Mark.over c ∉ ((d.setStrands (d.strands.map fun s =>
      (s.1, s.2.1.filter fun x => decide (∀ c ∈ cs, x.chord ≠ some c), s.2.2))).setLoops
      (d.loops.map fun w => w.filter fun x => decide (∀ c ∈ cs, x.chord ≠ some c))).marks ∧
      Mark.under c ∉ ((d.setStrands (d.strands.map fun s =>
      (s.1, s.2.1.filter fun x => decide (∀ c ∈ cs, x.chord ≠ some c), s.2.2))).setLoops
      (d.loops.map fun w => w.filter fun x => decide (∀ c ∈ cs, x.chord ≠ some c))).marks))), ?_⟩
  unfold removeChords compact mapWords mapMarks setChords setStrands setLoops Mark.restrict
  simp only [mk, strands, loops, ends, vertices, caps, chords, List.map_map]
  rfl

/-- The marks of a diagram from whose words the ends of the chords listed in `cs` are removed,
the other chords being renamed by `f`. -/
theorem marks_mapWords_restrict (cs : List ℕ) (f : ℕ → ℕ) (d : Diagram σ) :
    (d.mapWords (Mark.restrict cs f)).marks =
      (d.marks.filter (Mark.survives cs)).map (Mark.map f) := by
  rw [marks_mapWords]
  unfold marks Mark.restrict
  rw [List.filter_flatten, List.map_flatten, List.map_map]
  rfl

/-- In a diagram that has its chords, the number of marks that are not wens is twice the
number of chords. -/
theorem HasChords.length_filter {d : Diagram σ} (hd : d.HasChords) :
    (d.marks.filter fun x => x ≠ Mark.wen).length = 2 * d.chords.length := by
  have h := List.Perm.length_eq hd
  rw [h]
  clear h hd
  induction d.chords.length with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append, ih]
    simp
    omega

/-- Every word of a diagram consists of marks of the diagram. -/
theorem mem_marks_of_mem_words {d : Diagram σ} {w : List Mark} (hw : w ∈ d.words) {x : Mark}
    (hx : x ∈ w) : x ∈ d.marks :=
  List.mem_flatten.2 ⟨w, hw, hx⟩

/-- Changing the words by `φ` and then every mark by `f` changes the words by the composite. -/
theorem mapMarks_mapWords (f : Mark → Mark) (φ : List Mark → List Mark) (d : Diagram σ) :
    (d.mapWords φ).mapMarks f = d.mapWords fun w => (φ w).map f := by
  simp [mapWords, mapMarks, Function.comp_def]

/-- Changing the marks commutes with replacing the attributes of the chords. -/
theorem mapMarks_setChords {τ : Type} (f : Mark → Mark) (d : Diagram σ) (cs : List τ) :
    (d.setChords cs).mapMarks f = (d.mapMarks f).setChords cs := rfl

/-- Two maps of words that agree on the words of a diagram change it in the same way. -/
theorem mapWords_congr {φ ψ : List Mark → List Mark} {d : Diagram σ}
    (h : ∀ w ∈ d.words, φ w = ψ w) : d.mapWords φ = d.mapWords ψ := by
  unfold mapWords
  have hs : (d.strands.map fun s => (s.1, φ s.2.1, s.2.2)) =
      d.strands.map fun s => (s.1, ψ s.2.1, s.2.2) :=
    List.map_congr_left fun s hs => by
      rw [h s.2.1 (List.mem_append_left _ (List.mem_map.2 ⟨s, hs, rfl⟩))]
  have hl : d.loops.map φ = d.loops.map ψ :=
    List.map_congr_left fun w hw => h w (List.mem_append_right _ hw)
  rw [hs, hl]

/-- Two lists of the same length over a type with one element are equal. -/
theorem eq_of_length_eq_unit {l l' : List Unit} (h : l.length = l'.length) : l = l' :=
  List.ext_getElem h fun _ _ _ => rfl

/-! ### Changing the words of a diagram -/

/-- The diagram `d` with every word changed by `φ` and with the chords `cs`. -/
def reword {τ : Type} (φ : List Mark → List Mark) (cs : List τ) (d : Diagram σ) : Diagram τ :=
  mk d.ends d.vertices d.caps (d.strands.map fun s => (s.1, φ s.2.1, s.2.2)) (d.loops.map φ) cs

variable {τ : Type} (φ : List Mark → List Mark) (cs : List τ)

/-- Changing the words by `φ` and taking the chords `cs` is `mapWords φ` followed by the replacement
of the chords by `cs`. -/
theorem reword_eq (d : Diagram σ) : d.reword φ cs = (d.mapWords φ).setChords cs := rfl

/-- Changing the words keeps the number of tangle ends. -/
@[simp] theorem ends_reword (d : Diagram σ) : (d.reword φ cs).ends = d.ends := rfl

/-- Changing the words keeps the vertices. -/
@[simp] theorem vertices_reword (d : Diagram σ) : (d.reword φ cs).vertices = d.vertices := rfl

/-- Changing the words keeps the number of caps. -/
@[simp] theorem caps_reword (d : Diagram σ) : (d.reword φ cs).caps = d.caps := rfl

/-- The strands of a diagram with its words changed by `φ` have the same ends, and their words are
changed by `φ`. -/
@[simp] theorem strands_reword (d : Diagram σ) :
    (d.reword φ cs).strands = d.strands.map fun s => (s.1, φ s.2.1, s.2.2) := rfl

/-- The words of the closed components of a diagram with its words changed by `φ` are changed by
`φ`. -/
@[simp] theorem loops_reword (d : Diagram σ) : (d.reword φ cs).loops = d.loops.map φ := rfl

/-- The chords of `d.reword φ cs` are `cs`. -/
@[simp] theorem chords_reword (d : Diagram σ) : (d.reword φ cs).chords = cs := rfl

/-- The strand that stops at an end, after the words are changed. -/
theorem strandInto_reword (d : Diagram σ) (ε : End) :
    (d.reword φ cs).strandInto ε = (d.strandInto ε).map fun s => (s.1, φ s.2.1, s.2.2) := by
  unfold strandInto
  rw [strands_reword, List.find?_map]
  rfl

/-- The strand that starts at an end, after the words are changed. -/
theorem strandFrom_reword (d : Diagram σ) (ε : End) :
    (d.reword φ cs).strandFrom ε = (d.strandFrom ε).map fun s => (s.1, φ s.2.1, s.2.2) := by
  unfold strandFrom
  rw [strands_reword, List.find?_map]
  rfl

/-- The strand at an end, after the words are changed. -/
theorem strandAt_reword (d : Diagram σ) (ε : End) :
    (d.reword φ cs).strandAt ε = (d.strandAt ε).map fun s => (s.1, φ s.2.1, s.2.2) := by
  unfold strandAt
  rw [strands_reword, List.find?_map]
  rfl

/-- Changing the words does not change the directions of the ends. -/
theorem isOut_reword (d : Diagram σ) (ε : End) : (d.reword φ cs).isOut ε = d.isOut ε := by
  unfold isOut
  rw [strandInto_reword, Option.isSome_map]

/-- Changing the words does not change the directions of the tangle ends. -/
theorem boundary_reword (d : Diagram σ) : (d.reword φ cs).boundary = d.boundary := by
  unfold boundary
  rw [ends_reword]
  exact List.map_congr_left fun i _ => isOut_reword φ cs d _

/-- Changing the words commutes with renaming the ends. -/
theorem mapEnds_reword (g : End → End) (d : Diagram σ) :
    (d.reword φ cs).mapEnds g = (d.mapEnds g).reword φ cs := by
  simp [mapEnds, reword, Function.comp_def]

/-- Changing the words commutes with replacing the number of tangle ends. -/
theorem setEnds_reword (n : ℕ) (d : Diagram σ) :
    (d.reword φ cs).setEnds n = (d.setEnds n).reword φ cs := rfl

/-- Changing the words commutes with replacing the types of the vertices. -/
theorem setVertices_reword (vs : List Bool) (d : Diagram σ) :
    (d.reword φ cs).setVertices vs = (d.setVertices vs).reword φ cs := rfl

/-- The first element of a list that satisfies a property of its image under `g` is erased from
the list as its image is erased from the list of the images. -/
theorem map_erase_of_find? {α β : Type} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β] (g : α → β)
    (P : β → Bool) : ∀ (l : List α) (a : α), l.find? (fun b => P (g b)) = some a →
      (l.erase a).map g = (l.map g).erase (g a)
  | [], a, h => by simp at h
  | b :: t, a, h => by
    by_cases hb : P (g b) = true
    · rw [List.find?_cons_of_pos (p := fun b => P (g b)) hb] at h
      cases h
      rw [List.erase_cons_head, List.map_cons, List.erase_cons_head]
    · rw [List.find?_cons_of_neg (p := fun b => P (g b)) hb] at h
      have ha : P (g a) = true := List.find?_some (p := fun b => P (g b)) h
      have hne : b ≠ a := fun e => hb (e ▸ ha)
      have hne' : g b ≠ g a := fun e => hb (e ▸ ha)
      rw [List.erase_cons_tail (by simpa using hne), List.map_cons, List.map_cons,
        List.erase_cons_tail (by simpa using hne'), map_erase_of_find? g P t a h]

/-- The first element with a property stays the first one when another element is erased. -/
theorem find?_erase_of_ne {α : Type} [BEq α] [LawfulBEq α] (P : α → Bool) :
    ∀ (l : List α) (a b : α), l.find? P = some a → b ≠ a → (l.erase b).find? P = some a
  | [], a, b, h, _ => by simp at h
  | c :: t, a, b, h, hne => by
    by_cases hc : P c = true
    · rw [List.find?_cons_of_pos hc] at h
      cases h
      rw [List.erase_cons_tail (by simpa using hne.symm), List.find?_cons_of_pos hc]
    · rw [List.find?_cons_of_neg hc] at h
      by_cases hcb : c = b
      · subst hcb
        rw [List.erase_cons_head]
        exact h
      · rw [List.erase_cons_tail (by simpa using hcb), List.find?_cons_of_neg hc]
        exact find?_erase_of_ne P t a b h hne

/-- If the first element with the property `P` also has the property `Q`, and the first element
with `Q` also has `P`, the two are the same element. -/
theorem find?_eq_of_cross {α : Type} (P Q : α → Bool) :
    ∀ (l : List α) (a b : α), l.find? P = some a → l.find? Q = some b → Q a = true →
      P b = true → a = b
  | [], a, b, h, _, _, _ => by simp at h
  | c :: t, a, b, h, h', ha, hb => by
    by_cases hc : P c = true
    · rw [List.find?_cons_of_pos hc] at h
      cases h
      rw [List.find?_cons_of_pos ha] at h'
      cases h'
      rfl
    · rw [List.find?_cons_of_neg hc] at h
      by_cases hc' : Q c = true
      · rw [List.find?_cons_of_pos hc'] at h'
        cases h'
        exact absurd hb hc
      · rw [List.find?_cons_of_neg hc'] at h'
        exact find?_eq_of_cross P Q t a b h h' ha hb

/-- Joining two strands at an end commutes with a change of the words that respects
concatenation. -/
theorem fuse_reword (happ : ∀ u v, φ (u ++ v) = φ u ++ φ v) (ε : End) (d : Diagram σ) :
    fuse ε (d.reword φ cs) = (fuse ε d).reword φ cs := by
  cases hx : d.strandInto ε with
  | none =>
    rw [fuse_of_strandInto_eq_none hx,
      fuse_of_strandInto_eq_none (by rw [strandInto_reword, hx]; rfl)]
  | some x =>
    cases hy : d.strandFrom ε with
    | none =>
      rw [fuse_of_strandFrom_eq_none hy,
        fuse_of_strandFrom_eq_none (by rw [strandFrom_reword, hy]; rfl)]
    | some y =>
      have hx' : (d.reword φ cs).strandInto ε = some (x.1, φ x.2.1, x.2.2) := by
        rw [strandInto_reword, hx]
        rfl
      have hy' : (d.reword φ cs).strandFrom ε = some (y.1, φ y.2.1, y.2.2) := by
        rw [strandFrom_reword, hy]
        rfl
      have ex : ((d.strands.erase x).map fun s : Strand => (s.1, φ s.2.1, s.2.2)) =
          (d.strands.map fun s : Strand => (s.1, φ s.2.1, s.2.2)).erase (x.1, φ x.2.1, x.2.2) :=
        map_erase_of_find? (fun s : Strand => (s.1, φ s.2.1, s.2.2))
          (fun s : Strand => decide (s.2.2 = ε)) d.strands x hx
      by_cases hxy : x = y
      · subst hxy
        rw [fuse_of_eq hx hy, fuse_of_eq hx' hy']
        simp only [setStrands, setLoops, reword, strands_mk, loops_mk, ends_mk, vertices_mk,
          caps_mk, chords_mk, List.map_cons]
        rw [ex]
      · have hne : ((x.1, φ x.2.1, x.2.2) : Strand) ≠ (y.1, φ y.2.1, y.2.2) := by
          intro e
          have e1 : x.1 = y.1 := (Prod.mk.inj e).1
          have e2 : x.2.2 = y.2.2 := (Prod.mk.inj (Prod.mk.inj e).2).2
          have hy1 : y.1 = ε := by simpa using List.find?_some hy
          have hx2 : x.2.2 = ε := by simpa using List.find?_some hx
          exact hxy (find?_eq_of_cross (fun s : Strand => decide (s.2.2 = ε))
            (fun s : Strand => decide (s.1 = ε)) d.strands x y hx hy
            (decide_eq_true (e1.trans hy1)) (decide_eq_true (e2 ▸ hx2)))
        have ey : (((d.strands.erase x).erase y).map fun s : Strand => (s.1, φ s.2.1, s.2.2)) =
            ((d.strands.erase x).map fun s : Strand => (s.1, φ s.2.1, s.2.2)).erase
              (y.1, φ y.2.1, y.2.2) :=
          map_erase_of_find? (fun s : Strand => (s.1, φ s.2.1, s.2.2))
            (fun s : Strand => decide (s.1 = ε)) (d.strands.erase x) y
            (find?_erase_of_ne _ d.strands y x hy hxy)
        rw [fuse_of_ne hx hy hxy, fuse_of_ne hx' hy' hne]
        simp only [setStrands, reword, strands_mk, loops_mk, ends_mk, vertices_mk,
          caps_mk, chords_mk, List.map_cons]
        rw [ey, ex, happ]

/-- Gluing two tangle ends commutes with a change of the words that respects concatenation. -/
theorem contract_reword (happ : ∀ u v, φ (u ++ v) = φ u ++ φ v) (i j : ℕ) (d : Diagram σ) :
    contract i j (d.reword φ cs) = (contract i j d).reword φ cs := by
  unfold contract
  rw [ends_reword, isOut_reword, isOut_reword]
  split_ifs with h
  · simp only []
    rw [mapEnds_reword, fuse_reword φ cs happ, mapEnds_reword, setEnds_reword]
  · rfl

/-- Gluing several pairs of tangle ends commutes with a change of the words that respects
concatenation. -/
theorem contractLast_reword (happ : ∀ u v, φ (u ++ v) = φ u ++ φ v) (n : ℕ) :
    ∀ (m : ℕ) (d : Diagram σ),
      contractLast n m (d.reword φ cs) = (contractLast n m d).reword φ cs
  | 0, _ => rfl
  | m + 1, d => by
    unfold contractLast
    rw [contract_reword φ cs happ, contractLast_reword happ n m]

/-- Gluing two tangle ends keeps the chords. -/
theorem chords_contract (i j : ℕ) (d : Diagram σ) : (contract i j d).chords = d.chords := by
  unfold contract
  split_ifs
  · exact chords_fuse _ _
  · rfl

/-- Gluing several pairs of tangle ends keeps the chords. -/
theorem chords_contractLast (n : ℕ) : ∀ (m : ℕ) (d : Diagram σ),
    (contractLast n m d).chords = d.chords
  | 0, _ => rfl
  | m + 1, d => by
    unfold contractLast
    rw [chords_contractLast n m, chords_contract]

/-- The action of a wiring diagram keeps the chords. -/
theorem chords_rewire {ins : List (List Bool)} {out : List Bool} (D : WiringDiagram ins out)
    (d : Diagram σ) : (rewire D d).chords = d.chords := by
  unfold rewire
  split_ifs
  · rw [chords_contractLast]
    rfl
  · rfl

/-- Adding `0` to the numbers of the chords changes no mark. -/
theorem _root_.WFoamB.Mark.map_add_zero (x : Mark) : Mark.map (· + 0) x = x := by
  rcases x with (c | c) | u <;> rfl

/-- Adding `0` to the numbers of the chords changes no word. -/
theorem _root_.WFoamB.Mark.map_map_add_zero (w : List Mark) : w.map (Mark.map (· + 0)) = w := by
  conv_rhs => rw [← List.map_id w]
  exact List.map_congr_left fun x _ => Mark.map_add_zero x

/-- The disjoint union of a wiring diagram, as a diagram without marks, with a diagram commutes
with a change of the words that sends the empty word to itself. -/
theorem juxt_ofWiring_reword (hnil : φ [] = []) {ins : List (List Bool)} {out : List Bool}
    (D : WiringDiagram ins out) (d : Diagram σ) :
    juxt (ofWiring D) (d.reword φ cs) = (juxt (ofWiring D) d).reword φ cs := by
  have h1 : ∀ w : List Mark, w.map (Mark.map fun x => x + 0) = w := Mark.map_map_add_zero
  unfold juxt ofWiring reword
  simp only [ends_mk, vertices_mk, caps_mk, strands_mk, loops_mk, chords_mk, List.length_nil,
    List.map_append, List.map_map, List.nil_append, List.map_replicate, hnil, Function.comp_def,
    h1]

/-- The action of a wiring diagram commutes with a change of the words that respects
concatenation. -/
theorem rewire_reword (hnil : φ [] = []) (happ : ∀ u v, φ (u ++ v) = φ u ++ φ v)
    {ins : List (List Bool)} {out : List Bool} (D : WiringDiagram ins out) (d : Diagram σ) :
    rewire D (d.reword φ cs) = (rewire D d).reword φ cs := by
  unfold rewire
  rw [boundary_reword]
  split_ifs with h
  · rw [juxt_ofWiring_reword φ cs hnil, contractLast_reword φ cs happ]
  · rfl

end Diagram

namespace ArrowSpace

variable {K : Type*} [Field K] (o : Bool)

/-- Two valid diagrams that differ by a renaming of the arrows have the same class in the space
of arrow diagrams. -/
theorem of_eq_of_rename {d e : Diagram Unit} (hd : d.Valid) (he : e.Valid) (τ : ℕ → ℕ)
    (h : e = d.mapMarks (Mark.map τ)) : of K o d = of K o e :=
  (Submodule.Quotient.eq _).2 (subset_ideal K o
    (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨d, e, hd, he, Or.inr ⟨τ, h⟩, rfl⟩)))))))

/-- A valid diagram obtained from a valid diagram `d` by removing the ends of the arrows listed
in `cs` from every word and renaming the other arrows has the class of the diagram
`removeChords cs d`. -/
theorem of_eq_of_restrict {d e : Diagram Unit} (hd : d.Valid) (he : e.Valid) (cs : List ℕ)
    (g : ℕ → ℕ) (h : e = (d.mapWords (Mark.restrict cs g)).setChords e.chords) :
    of K o e = of K o (removeChords cs d) := by
  obtain ⟨f, hf⟩ := removeChords_eq cs d
  have hr : (removeChords cs d).Valid := ArrowFlow.valid_removeChords hd cs
  have hrm : (removeChords cs d).marks = (d.marks.filter (Mark.survives cs)).map (Mark.map f) := by
    rw [hf]
    exact marks_mapWords_restrict cs f d
  have hem : e.marks = (d.marks.filter (Mark.survives cs)).map (Mark.map g) := by
    rw [h]
    exact marks_mapWords_restrict cs g d
  have hnd : (((d.marks.filter (Mark.survives cs)).filter fun x => x ≠ Mark.wen).map
      (Mark.map f)).Nodup := by
    rw [← filter_ne_wen_map, ← hrm]
    exact hr.2.nodup_iff.2 (nodup_flatMap_passages List.nodup_range)
  have hinj : ∀ c, c < d.chords.length → c ∉ cs → ∀ c', c' < d.chords.length → c' ∉ cs →
      f c = f c' → c = c' := by
    intro c hc hcs c' hc' hcs' hff
    have h1 : Mark.over c ∈ (d.marks.filter (Mark.survives cs)).filter fun x => x ≠ Mark.wen :=
      List.mem_filter.2 ⟨List.mem_filter.2 ⟨ArrowFlow.over_mem_marks hd hc, by simpa using hcs⟩,
        decide_eq_true fun e => by cases e⟩
    have h2 : Mark.over c' ∈ (d.marks.filter (Mark.survives cs)).filter fun x => x ≠ Mark.wen :=
      List.mem_filter.2 ⟨List.mem_filter.2 ⟨ArrowFlow.over_mem_marks hd hc', by simpa using hcs'⟩,
        decide_eq_true fun e => by cases e⟩
    have h3 := List.inj_on_of_nodup_map hnd h1 h2 (congrArg Mark.over hff)
    cases h3
    rfl
  have hτ : ∀ c, c < d.chords.length → c ∉ cs →
      g ((((List.range d.chords.length).filter fun c => decide (c ∉ cs)).find?
        (fun c' => f c' = f c)).getD 0) = g c := by
    intro c hc hcs
    have hmem : c ∈ (List.range d.chords.length).filter fun c => decide (c ∉ cs) :=
      List.mem_filter.2 ⟨List.mem_range.2 hc, decide_eq_true hcs⟩
    cases hfind : ((List.range d.chords.length).filter fun c => decide (c ∉ cs)).find?
        (fun c' => f c' = f c) with
    | none =>
      have := List.find?_eq_none.1 hfind c hmem
      simp at this
    | some c'' =>
      have h1 := List.find?_some hfind
      have h2 := List.mem_filter.1 (List.mem_of_find?_eq_some hfind)
      rw [Option.getD_some, hinj c'' (List.mem_range.1 h2.1) (by simpa using h2.2) c hc hcs
        (by simpa using h1)]
  have hlen : e.chords = (removeChords cs d).chords := by
    refine eq_of_length_eq_unit ?_
    have h1 := HasChords.length_filter he.2
    have h2 := HasChords.length_filter hr.2
    rw [hem, filter_ne_wen_map, List.length_map] at h1
    rw [hrm, filter_ne_wen_map, List.length_map] at h2
    omega
  refine (of_eq_of_rename o hr he (fun k => g ((((List.range d.chords.length).filter
    fun c => decide (c ∉ cs)).find? (fun c' => f c' = k)).getD 0)) ?_).symm
  have key : ∀ w ∈ d.words, (Mark.restrict cs f w).map (Mark.map (fun k =>
      g ((((List.range d.chords.length).filter fun c => decide (c ∉ cs)).find?
        (fun c' => f c' = k)).getD 0))) = Mark.restrict cs g w := by
    intro w hw
    unfold Mark.restrict
    rw [List.map_map]
    refine List.map_congr_left fun x hx => ?_
    have hx' := List.mem_filter.1 hx
    have hxm := mem_marks_of_mem_words hw hx'.1
    rcases ArrowFlow.mark_cases x with ⟨c, rfl⟩ | ⟨c, rfl⟩ | rfl
    · have hc := hd.chord_lt hxm (c := c) rfl
      have hcs : c ∉ cs := by simpa using hx'.2
      exact congrArg Mark.over (hτ c hc hcs)
    · have hc := hd.chord_lt hxm (c := c) rfl
      have hcs : c ∉ cs := by simpa using hx'.2
      exact congrArg Mark.under (hτ c hc hcs)
    · rfl
  rw [h, hlen]
  conv_rhs => rw [hf]
  rw [mapMarks_setChords, mapMarks_mapWords]
  exact congrArg (fun x => Diagram.setChords x _) (mapWords_congr fun w hw => (key w hw).symm)

/-- A valid diagram obtained from a valid diagram `d` by removing the ends of the arrows listed
in `cs` from every word and renaming the other arrows has the class of the diagram
`removeChords cs d`. -/
theorem of_reword_restrict {d : Diagram Unit} (hd : d.Valid) (cs : List ℕ) (g : ℕ → ℕ)
    (cs' : List Unit) (he : (d.reword (Mark.restrict cs g) cs').Valid) :
    of K o (d.reword (Mark.restrict cs g) cs') = of K o (removeChords cs d) :=
  of_eq_of_restrict o hd he cs g rfl

/-- Removing arrows commutes, in the space of arrow diagrams, with the action of a wiring
diagram. -/
theorem of_rewire_removeChords {ins : List (List Bool)} {out : List Bool}
    (W : WiringDiagram ins out) {d : Diagram Unit} (hd : d.Valid) (cs : List ℕ) :
    of K o (Diagram.rewire W (removeChords cs d)) =
      of K o (removeChords cs (Diagram.rewire W d)) := by
  obtain ⟨f, hf⟩ := removeChords_eq cs d
  have hv := (ArrowFlow.valid_removeChords hd cs).rewire W
  rw [hf, ← reword_eq, rewire_reword _ _ (Mark.restrict_nil cs f) (Mark.restrict_append cs f)]
    at hv ⊢
  exact of_reword_restrict o (hd.rewire W) cs f _ hv

end ArrowSpace

end WFoamB
