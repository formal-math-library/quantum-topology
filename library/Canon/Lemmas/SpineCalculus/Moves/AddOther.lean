/-
The other marks of a linked triangulation with an added free vertex.
-/
import Canon.Lemmas.SpineCalculus.Moves.MarkedMoves

/-!
# The other marks after an addition

An addition puts one more free vertex into a linked triangulation and marks it. Every other free
vertex of the result is an old one, so a mark of the result is the added vertex or comes from a
mark of the triangulation before.

## Main definitions

* `SpineCalculus.LinkedTriangulation.IsAddition A`: what is asked of additions.
* `SpineCalculus.LinkedTriangulation.AddOther A`: an old mark before and after an addition.

## Main results

* `SpineCalculus.LinkedTriangulation.IsAddition.eq_or_exists_addOther`: the marks after an
  addition.
-/

noncomputable section

namespace SpineCalculus.LinkedTriangulation

variable {M : Type*} [TopologicalSpace M]

/-- An addition has as free vertices the old ones and one new one, which is marked. -/
structure IsAddition (A : LinkedTriangulation M → Marked M → Prop) : Prop where
  /-- The free vertices are the old ones and the mark. -/
  isFree_iff : ∀ {X P}, A X P → ∀ p, P.base.IsFree p ↔ X.IsFree p ∨ p = P.mark
  /-- The mark is new. -/
  not_isFree : ∀ {X P}, A X P → ¬ X.IsFree P.mark

/-- An old mark before and after the addition of another free vertex. -/
def AddOther (A : LinkedTriangulation M → Marked M → Prop) (Q P : Marked M) : Prop :=
  ∃ P₀, A Q.base P₀ ∧ P.base = P₀.base ∧ P.mark = Q.mark

variable {A : LinkedTriangulation M → Marked M → Prop}

/-- An addition raises the level by one. -/
theorem IsAddition.level_eq (hA : IsAddition A) {X : LinkedTriangulation M} {P : Marked M}
    (h : A X P) : P.base.level = X.level + 1 := by
  have hs : {p | P.base.IsFree p} = insert P.mark {p | X.IsFree p} := by
    ext p
    simp only [Set.mem_insert_iff, Set.mem_ofPred_eq, hA.isFree_iff h p, or_comm]
  rw [level, level, hs, Set.ncard_insert_of_notMem (s := {p | X.IsFree p}) (hA.not_isFree h)
    X.finite_setOf_isFree]

/-- A mark after an addition is the added vertex or an old mark. -/
theorem IsAddition.eq_or_exists_addOther (hA : IsAddition A) {X : LinkedTriangulation M}
    {P P' : Marked M} (h : A X P) (hb : P'.base = P.base) :
    P' = P ∨ ∃ Q : Marked M, Q.base = X ∧ AddOther A Q P' := by
  obtain ⟨b, m, hm⟩ := P'
  dsimp only at hb
  subst hb
  obtain hX | rfl := (hA.isFree_iff h m).1 hm
  · exact .inr ⟨⟨X, m, hX⟩, rfl, P, h, rfl, rfl⟩
  · exact .inl rfl

end SpineCalculus.LinkedTriangulation

end
