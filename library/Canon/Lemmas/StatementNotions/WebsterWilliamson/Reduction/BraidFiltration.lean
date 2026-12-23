import Canon.Lemmas.StatementNotions.WebsterWilliamson.IntegralBraidSheaf
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.Filtration

/-!
# The graded pieces of the Weil complex of a braid word

## Main definitions

* `WebsterWilliamson.wordEdges`: the letters of a braid word, as edges of a cube.
* `WebsterWilliamson.wordComplex`: the complex of graded pieces, before the last shift.

## Main results

* `WebsterWilliamson.exists_isGradedComplex_wordComplex`: the filtration of the Weil complex.
-/

open CategoryTheory StatementNotions.WebsterWilliamson.Edge

noncomputable section

namespace WebsterWilliamson

open Charts QuotientStack

variable {n : ℕ} (w : List (Fin (n - 1) × Bool))

/-- The letters of a braid word, the innermost extension first. -/
def letterOrder : List (Fin w.length) :=
  ((List.finRange w.length).filter (fun a ↦ (w.get a).2) ++
    (List.finRange w.length).filter (fun a ↦ !(w.get a).2)).reverse

/-- The letters of a braid word with their signs. -/
def wordLetters (k : Type) [Field k] : List (SemiInvariant (braidStack w k) × Bool) :=
  (letterOrder w).map fun a ↦ (braidStack.letter w k a, (w.get a).2)

variable {k : Type} [Field k] [Fintype k] (F : Type) [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] (ℓ : ℕ) [Fact ℓ.Prime]

/-- The edges of the cube of a braid word. -/
def wordEdges : List (Letter (WeilComplex (braidStack w k) F ℓ)) :=
  (wordLetters w k).map fun x ↦ extensionLetter F ℤ_[ℓ] x.1 x.2

/-- The letters of a braid word shift the positions by the number of the generators. -/
theorem length_add_sum_shift :
    ((wordEdges (k := k) w F ℓ).length : ℤ) + ((wordEdges (k := k) w F ℓ).map Letter.shift).sum =
      w.countP (·.2) := by
  have h (L : List (SemiInvariant (braidStack w k) × Bool)) :
      (L.length : ℤ) + (L.map fun x ↦ (extensionLetter F ℤ_[ℓ] x.1 x.2).shift).sum =
        L.countP (·.2) := by
    induction L with
    | nil => rfl
    | cons x L ih =>
      have hx : 1 + (extensionLetter F ℤ_[ℓ] x.1 x.2).shift = if x.2 then 1 else 0 := by
        obtain ⟨c, _ | _⟩ := x <;> rfl
      rw [List.map_cons, List.sum_cons, List.length_cons, List.countP_cons, Nat.cast_add,
        Nat.cast_add, ← ih, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, ← hx]
      ring
  have h' : w.countP (·.2) = (List.finRange w.length).countP fun a ↦ (w.get a).2 := by
    conv_lhs => rw [← List.map_get_finRange w, List.countP_map]
    rfl
  rw [wordEdges, List.length_map, List.map_map]
  refine (h _).trans ?_
  rw [wordLetters, List.countP_map, h', letterOrder]
  simp [List.countP_filter, Function.comp_def]

variable [NeZero (ℓ : k)]

/-- The constant sheaf. -/
abbrev constantComplex : WeilComplex (braidStack w k) F ℓ :=
  (DerivedCategory.Plus.singleFunctor _ 0).obj (constantSheaf F ℓ ∅ 0)

/-- The graded pieces of the Weil complex of a braid word, before the last shift. -/
def wordComplex : CochainComplex (WeilComplex (braidStack w k) F ℓ) ℤ :=
  (iteratedCone (wordEdges w F ℓ)).obj (constantComplex w F ℓ)

theorem exists_isGradedComplex_wordComplex : ∃ E : WeilComplex (braidStack w k) F ℓ,
    integralBraidSheaf w F ℓ = E⟦(w.length : ℤ)⟧ ∧ IsGradedComplex E (wordComplex w F ℓ) := by
  refine ⟨_, ?_, isGradedComplex_iteratedCone F ℤ_[ℓ] (wordLetters w k) (constantComplex w F ℓ)⟩
  rw [wordLetters, List.foldl_map, letterOrder, List.foldl_reverse]
  rfl

end WebsterWilliamson
