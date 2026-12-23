/-
Elementary changes of the triangles of a surface that keep a set of vertices untouched.
-/
import Mathlib.Data.Finset.Image
import Mathlib.Logic.Relation

/-!
# Elementary steps between triangulations

A triangulated surface is recorded by the set of its triangles.  The elementary steps exchange
the diagonal of a quadrilateral, put a new vertex into a triangle, or remove a vertex of valency
three.  They never remove or make an edge between two vertices of a given set `P`, never remove
a vertex of `P`, and never make an edge or a triangle twice.

## Main definitions

* `ShortProofs.TuraevViroExtended.DiscMoves.Step`: one step.
* `ShortProofs.TuraevViroExtended.DiscMoves.Reach`: a finite sequence of steps.

## Main results

* `Step.symm`, `Reach.symm`: steps can be undone.
-/

namespace ShortProofs.TuraevViroExtended.DiscMoves

variable {V : Type*} [DecidableEq V]

/-- One elementary change of a set of triangles, relative to the vertices in `P`: a flip of the
edge `a b` of two triangles to the edge `c d`, a new vertex `x` in a triangle, or the converse. -/
inductive Step (P : Set V) : Finset (Finset V) → Finset (Finset V) → Prop
  | flip {a b c d : V} {R : Finset (Finset V)} (hnodup : [a, b, c, d].Nodup)
      (hold : ∀ t ∈ R, a ∈ t → b ∉ t) (hnew : ∀ t ∈ R, c ∈ t → d ∉ t)
      (hab : a ∉ P ∨ b ∉ P) (hcd : c ∉ P ∨ d ∉ P) :
      Step P (insert {a, b, c} (insert {a, b, d} R)) (insert {a, c, d} (insert {b, c, d} R))
  | split {a b c x : V} {R : Finset (Finset V)} (hnodup : [a, b, c, x].Nodup)
      (habc : {a, b, c} ∉ R) (hx : ∀ t ∈ R, x ∉ t) (hxP : x ∉ P) :
      Step P (insert {a, b, c} R) (insert {x, b, c} (insert {a, x, c} (insert {a, b, x} R)))
  | merge {a b c x : V} {R : Finset (Finset V)} (hnodup : [a, b, c, x].Nodup)
      (habc : {a, b, c} ∉ R) (hx : ∀ t ∈ R, x ∉ t) (hxP : x ∉ P) :
      Step P (insert {x, b, c} (insert {a, x, c} (insert {a, b, x} R))) (insert {a, b, c} R)

/-- A finite sequence of elementary steps. -/
abbrev Reach (P : Set V) : Finset (Finset V) → Finset (Finset V) → Prop :=
  Relation.ReflTransGen (Step P)

/-- Steps can be undone. -/
theorem Step.symm {P : Set V} {K L : Finset (Finset V)} (h : Step P K L) : Step P L K := by
  cases h with
  | @flip a b c d R hnodup hold hnew hab hcd =>
    have h' : [c, d, a, b].Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnodup ⊢
      grind
    have := Step.flip (P := P) h' hnew hold hcd hab
    have e1 : ({c, d, a} : Finset V) = {a, c, d} := by ext; simp; tauto
    have e2 : ({c, d, b} : Finset V) = {b, c, d} := by ext; simp; tauto
    have e3 : ({c, a, b} : Finset V) = {a, b, c} := by ext; simp; tauto
    have e4 : ({d, a, b} : Finset V) = {a, b, d} := by ext; simp; tauto
    rwa [e1, e2, e3, e4] at this
  | split hnodup habc hx hxP => exact .merge hnodup habc hx hxP
  | merge hnodup habc hx hxP => exact .split hnodup habc hx hxP

/-- Sequences of steps can be undone. -/
theorem Reach.symm {P : Set V} {K L : Finset (Finset V)} (h : Reach P K L) : Reach P L K := by
  induction h with
  | refl => exact .refl
  | tail _ hs ih => exact ih.head hs.symm

end ShortProofs.TuraevViroExtended.DiscMoves
