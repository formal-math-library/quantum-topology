import Canon.DefectTQFT.Gray.Diagram
import Canon.Lemmas.Braid.WordProblem

/-!
# Rewriting steps of words and steps between stacks of surfaces

`ListRewrite.Step R` replaces one block of a word, the left-hand side of a rule of the finite list
`R`, by the right-hand side. The official `DefectTQFT.Step G` replaces one block of a word of
oriented surface labels by another one through a generator of the family `G`; there the regions
between the letters carry labels as well, and the generator is part of the step.

When `G` has one generator for each rule of `R`, there is a step between two words in the official
sense exactly when there is one in the old sense: the labels of the regions fit automatically.
Conversely every rewriting step over any alphabet is a step in the official sense, for defect data
with a single bulk label and the letters as surface labels.

## Main results

* `SharedLemmas.RewritingStep.nonempty_step_iff`: the two agree on words of surface labels.
* `SharedLemmas.RewritingStep.step_iff_nonempty_step`: every rewriting step is an official one.
-/

universe u

namespace SharedLemmas.RewritingStep

open DefectTQFT

section Surfaces

variable {D : DefectData₃.{u}} {a b c d : D.D3}

/-- A chain can be cut at every place. -/
theorem isChainFrom_append_iff {l m : List (D.D2 × ℤˣ)} :
    IsChainFrom D a (l ++ m) b ↔ ∃ c, IsChainFrom D a l c ∧ IsChainFrom D c m b := by
  induction l generalizing a with
  | nil => exact ⟨fun h => ⟨a, rfl, h⟩, fun ⟨_, h, h'⟩ => h ▸ h'⟩
  | cons x l ih =>
    rw [List.cons_append, IsChainFrom, ih]
    exact ⟨fun ⟨h, c, hc, hc'⟩ => ⟨c, ⟨h, hc⟩, hc'⟩, fun ⟨c, ⟨h, hc⟩, hc'⟩ => ⟨h, c, hc, hc'⟩⟩

/-- A chain and the bulk label before it determine the bulk label after it. -/
theorem eq_of_isChainFrom_left {l : List (D.D2 × ℤˣ)} (h : IsChainFrom D a l b)
    (h' : IsChainFrom D a l c) : b = c := by
  induction l generalizing a with
  | nil => exact h.symm.trans h'
  | cons x l ih => exact ih h.2 h'.2

/-- A chain and the bulk label after it determine the bulk label before it. -/
theorem eq_of_isChainFrom_right {l : List (D.D2 × ℤˣ)} (h : IsChainFrom D a l c)
    (h' : IsChainFrom D b l c) : a = b := by
  cases l with
  | nil => exact h.trans h'.symm
  | cons x l => exact h.1.symm.trans h'.1

/-- The family with one generator for each rule of a list. -/
def ruleFamily (R : List (List (D.D2 × ℤˣ) × List (D.D2 × ℤˣ))) {c d : D.D3}
    (src tgt : SurfaceWord D c d) : Type u :=
  ULift (PLift ((src.letters, tgt.letters) ∈ R))

/-- **The two notions agree.** Between two words of surface labels with the same ends there is a
step of the family of the rules `R` exactly when `R` rewrites one into the other in one step. -/
theorem nonempty_step_iff (R : List (List (D.D2 × ℤˣ) × List (D.D2 × ℤˣ)))
    (f g : SurfaceWord D a b) :
    Nonempty (Step (ruleFamily R) f g) ↔ ListRewrite.Step R f.letters g.letters := by
  constructor
  · rintro ⟨s⟩
    exact ⟨_, s.gen.down.down, s.left.letters, s.right.letters,
      (congrArg SurfaceWord.letters s.src_eq).trans (List.append_assoc _ _ _).symm,
      (congrArg SurfaceWord.letters s.tgt_eq).trans (List.append_assoc _ _ _).symm⟩
  · rintro ⟨⟨l, m⟩, hR, x, y, hf, hg⟩
    have hf' := f.isChain
    have hg' := g.isChain
    rw [hf, List.append_assoc, isChainFrom_append_iff] at hf'
    rw [hg, List.append_assoc, isChainFrom_append_iff] at hg'
    obtain ⟨c, hx, h⟩ := hf'
    obtain ⟨c', hx', h'⟩ := hg'
    obtain rfl := eq_of_isChainFrom_left hx hx'
    obtain ⟨d, hl, hy⟩ := isChainFrom_append_iff.1 h
    obtain ⟨d', hm, hy'⟩ := isChainFrom_append_iff.1 h'
    obtain rfl := eq_of_isChainFrom_right hy hy'
    exact ⟨{ start := c, finish := d, left := ⟨x, hx⟩, src := ⟨l, hl⟩, tgt := ⟨m, hm⟩,
             right := ⟨y, hy⟩, gen := ⟨⟨hR⟩⟩
             src_eq := SurfaceWord.ext' (hf.trans (List.append_assoc _ _ _))
             tgt_eq := SurfaceWord.ext' (hg.trans (List.append_assoc _ _ _)) }⟩

end Surfaces

section Alphabet

variable (α : Type u)

/-- Defect data with a single bulk label, the letters of an alphabet as surface labels and no line
labels. -/
abbrev alphabetData : DefectData₃.{u} where
  D3 := PUnit
  D2 := α
  D1 := PEmpty
  source _ := ⟨⟩
  target _ := ⟨⟩
  fold := PEmpty.elim
  fold_chain x := x.elim

variable {α}

/-- Every list of oriented letters is a chain, since there is only one bulk label. -/
theorem isChainFrom_alphabetData (l : List (α × ℤˣ)) :
    ∀ a b : PUnit, IsChainFrom (alphabetData α) a l b := by
  induction l with
  | nil => exact fun _ _ => rfl
  | cons x l ih => exact fun _ _ => ⟨rfl, ih _ _⟩

/-- A word over an alphabet as a stack of surfaces with positive orientation. -/
def stack (w : List α) : SurfaceWord (alphabetData α) ⟨⟩ ⟨⟩ :=
  ⟨w.map fun x => (x, 1), isChainFrom_alphabetData _ _ _⟩

/-- **Rewriting over any alphabet.** A list of rules rewrites one word into another in one step
exactly when there is a step of the family of these rules between the two stacks of surfaces. -/
theorem step_iff_nonempty_step (R : List (List α × List α)) (w v : List α) :
    ListRewrite.Step R w v ↔ Nonempty (Step (ruleFamily (D := alphabetData α)
      (R.map fun p => ((stack p.1).letters, (stack p.2).letters))) (stack w) (stack v)) := by
  refine Iff.trans ?_ (nonempty_step_iff _ _ _).symm
  constructor
  · rintro ⟨p, hp, x, y, rfl, rfl⟩
    exact ⟨_, List.mem_map_of_mem hp, (stack x).letters, (stack y).letters, by simp [stack],
      by simp [stack]⟩
  · rintro ⟨_, hp, x, y, hw, hv⟩
    obtain ⟨p, hR, rfl⟩ := List.mem_map.1 hp
    have h : ∀ z : List α, (stack z).letters.map Prod.fst = z := fun z => by
      simp [stack, Function.comp_def]
    refine ⟨p, hR, x.map Prod.fst, y.map Prod.fst, ?_, ?_⟩
    · rw [← h w, hw, List.map_append, List.map_append, h]
    · rw [← h v, hv, List.map_append, List.map_append, h]

end Alphabet

end SharedLemmas.RewritingStep
