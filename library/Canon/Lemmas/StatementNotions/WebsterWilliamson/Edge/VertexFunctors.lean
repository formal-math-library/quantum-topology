import Canon.Lemmas.StatementNotions.WebsterWilliamson.Edge.Coordinates
import Mathlib.CategoryTheory.Category.Preorder

/-!
# The letters that a vertex removes

At a vertex of the cube of a braid word, sections have support on the triangular matrices of some of
the positive letters, and are restricted to those of some of the negative letters.

## Main definitions

* `WebsterWilliamson.supportFunctor`: the positive letters.
* `WebsterWilliamson.restrictionFunctor`: the negative letters.
-/

open CategoryTheory StatementNotions.WebsterWilliamson.Edge

namespace WebsterWilliamson

variable {n : ℕ} (w : List (Fin (n - 1) × Bool))

/-- The positive letters that do not belong to a vertex. -/
def supportFunctor : Finset (Fin w.length) ⥤ (Finset (Fin w.length))ᵒᵖ where
  obj T := .op (Finset.univ.filter fun a ↦ (w.get a).2 ∧ a ∉ T)
  map {T T'} f := (homOfLE fun a ↦ by
    have := leOfHom f
    simp only [Finset.mem_filter]
    exact fun h ↦ ⟨h.1, h.2.1, fun h' ↦ h.2.2 (this h')⟩).op

/-- The negative letters that belong to a vertex. -/
def restrictionFunctor : Finset (Fin w.length) ⥤ Finset (Fin w.length) :=
  Monotone.functor (f := restriction) fun T T' h a ↦ by
    simp only [mem_restriction]
    exact fun h' ↦ ⟨h'.1, h h'.2⟩

end WebsterWilliamson
