import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.GroupTheory.Perm.Basic

/-!
# Arrow words on a long line

An arrow word lists, in the order of the line, the end points of finitely many arrows; each end
point carries the name of its arrow and says whether it is the tail or the head.
-/

namespace Canon.FiniteType.WKnot

/-- The two ends of an arrow.
-/
inductive ArrowEnd
  /-- Where the arrow starts. -/
  | tail
  /-- Where the arrow points. -/
  | head
deriving DecidableEq

/-- An end point: the name of its arrow and which end of the arrow it is. -/
abbrev EndPoint (ι : Type*) := ι × ArrowEnd

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]

/-- The names of the arrows of a word, in the order in which their tails occur. -/
def tails (w : List (EndPoint ι)) : List ι :=
  (w.filter fun e => decide (e.2 = ArrowEnd.tail)).map Prod.fst

/-- An arrow word, the oriented chords of an arrow diagram along a long line: no end point occurs
twice, and an arrow has a tail in the word if and only if it has a head there.

-/
structure IsArrowWord (w : List (EndPoint ι)) : Prop where
  nodup : w.Nodup
  tail_mem_iff : ∀ a, (a, ArrowEnd.tail) ∈ w ↔ (a, ArrowEnd.head) ∈ w

/-- Renames the arrows of a word. -/
def rename (f : ι → κ) (w : List (EndPoint ι)) : List (EndPoint κ) :=
  w.map fun e => (f e.1, e.2)

/-- Numbers the arrows of a word by the order of their tails. -/
def renumber (w : List (EndPoint ι)) : List (EndPoint ℕ) :=
  rename (fun a => (tails w).idxOf a) w

/-- Fills three marked places of a line: `outer` gives the four segments around the places and
`order` says which site goes to the first, second and third place. -/
def insertAt (outer : Fin 4 → List (EndPoint ι)) (order : Equiv.Perm (Fin 3))
    (site : Fin 3 → List (EndPoint ι)) : List (EndPoint ι) :=
  outer 0 ++ site (order 0) ++ outer 1 ++ site (order 1) ++ outer 2 ++ site (order 2) ++ outer 3

omit [DecidableEq ι] in
theorem IsArrowWord.filter {w : List (EndPoint ι)} (h : IsArrowWord w) (p : ι → Bool) :
    IsArrowWord (w.filter fun e => p e.1) := by
  refine ⟨h.nodup.filter _, fun a => ?_⟩
  simp only [List.mem_filter, h.tail_mem_iff a]

omit [DecidableEq ι] in
theorem mem_tails {w : List (EndPoint ι)} {a : ι} :
    a ∈ tails w ↔ (a, ArrowEnd.tail) ∈ w := by
  simp [tails]

omit [DecidableEq ι] in
theorem IsArrowWord.nodup_tails {w : List (EndPoint ι)} (h : IsArrowWord w) :
    (tails w).Nodup := by
  refine (h.nodup.filter _).map_on ?_
  intro e he e' he' heq
  simp only [List.mem_filter, decide_eq_true_eq] at he he'
  exact Prod.ext heq (he.2.trans he'.2.symm)

omit [DecidableEq ι] in
theorem IsArrowWord.mem_tails_fst {w : List (EndPoint ι)} (h : IsArrowWord w) {e : EndPoint ι}
    (he : e ∈ w) : e.1 ∈ tails w := by
  rw [mem_tails]
  rcases e with ⟨a, _ | _⟩
  · exact he
  · exact (h.tail_mem_iff a).2 he

omit [DecidableEq ι] in
theorem tails_filter (w : List (EndPoint ι)) (p : ι → Bool) :
    tails (w.filter fun e => p e.1) = (tails w).filter p := by
  induction w with
  | nil => rfl
  | cons e w ih =>
    rcases e with ⟨a, _ | _⟩ <;> cases hp : p a <;> simp_all [tails]

omit [DecidableEq ι] [DecidableEq κ] in
theorem tails_rename (f : ι → κ) (w : List (EndPoint ι)) :
    tails (rename f w) = (tails w).map f := by
  induction w with
  | nil => rfl
  | cons e w ih => rcases e with ⟨a, _ | _⟩ <;> simp_all [tails, rename]

omit [DecidableEq ι] [DecidableEq κ] in
theorem IsArrowWord.rename {f : ι → κ} {w : List (EndPoint ι)} (h : IsArrowWord w)
    (hf : Set.InjOn f {a | a ∈ tails w}) : IsArrowWord (rename f w) := by
  refine ⟨h.nodup.map_on ?_, fun b => ?_⟩
  · intro e he e' he' heq
    simp only [Prod.mk.injEq] at heq
    exact Prod.ext (hf (h.mem_tails_fst he) (h.mem_tails_fst he') heq.1) heq.2
  · simp only [WKnot.rename, List.mem_map, Prod.mk.injEq, Prod.exists, exists_eq_right_right]
    exact ⟨fun ⟨a, ha, e⟩ => ⟨a, (h.tail_mem_iff a).1 ha, e⟩,
      fun ⟨a, ha, e⟩ => ⟨a, (h.tail_mem_iff a).2 ha, e⟩⟩

theorem IsArrowWord.renumber {w : List (EndPoint ι)} (h : IsArrowWord w) :
    IsArrowWord (renumber w) :=
  h.rename fun _ ha _ _ e => (List.idxOf_inj ha).1 e

theorem IsArrowWord.tails_renumber {w : List (EndPoint ι)} (h : IsArrowWord w) :
    tails (WKnot.renumber w) = List.range (tails w).length := by
  rw [WKnot.renumber, tails_rename]
  refine List.ext_getElem (by simp) fun i hi hi' => ?_
  simp [h.nodup_tails.idxOf_getElem]

end Canon.FiniteType.WKnot
