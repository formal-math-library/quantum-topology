/-
Values of a curve diagram along the relations of the skein algebra.
-/
import Canon.Lemmas.MarkedSurface.StateSum.Basic
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Set.Card

/-!
# Values of a curve diagram

A value of a curve diagram `K` on the marked surface `(S, M)` is an element of the module of
states obtained from `K` by the relations of the skein algebra read as reductions: the class of
an irreducible diagram, the sum of values of the two resolutions at a crossing, `-2` or `2`
times a value of what is left when a loop that bounds a disc with no or with one marked point is
removed, and `0` for a diagram with a monogon.

## Main definitions

* `MarkedSurface.IsStateValue M K v`: the element `v` is a value of the diagram `K`.
* `MarkedSurface.reductionSize M K`: the size of `K` on which the reductions induct.
* `MarkedSurface.stateValue M K`: a value of `K`, and `0` if `K` has none.
-/

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S] {M : Set S}

/-- The element `v` of the module of states is a *value* of the curve diagram `K` along the
relations of the skein algebra: the class of an irreducible diagram; the sum of values of the
two resolutions at a crossing; `-2` times a value of what is left when a loop that bounds a disc
without marked points is removed; `2` times such a value when the disc contains exactly one
marked point; `0` for a diagram with a monogon. -/
inductive IsStateValue (M : Set S) : Set S → StateModule M → Prop
  | irreducible {K : Set S} (h : IsIrreducible M K) : IsStateValue M K (StateModule.of M h)
  | resolution {K K₁ K₂ : Set S} {p : S} {v₁ v₂ : StateModule M} (hK : IsCurveDiagram M K)
      (hK₁ : IsCurveDiagram M K₁) (hK₂ : IsCurveDiagram M K₂) (h : IsResolution M K p K₁ K₂)
      (h₁ : IsStateValue M K₁ v₁) (h₂ : IsStateValue M K₂ v₂) : IsStateValue M K (v₁ + v₂)
  | loop {K K' : Set S} {v : StateModule M} (hK : IsCurveDiagram M K)
      (hK' : IsCurveDiagram M K') (h : IsLoopRemoval M K K' ∅) (h' : IsStateValue M K' v) :
      IsStateValue M K ((-2 : ℤ) • v)
  | puncture {K K' : Set S} {p : S} {v : StateModule M} (hK : IsCurveDiagram M K)
      (hK' : IsCurveDiagram M K') (h : IsLoopRemoval M K K' {p}) (h' : IsStateValue M K' v) :
      IsStateValue M K ((2 : ℤ) • v)
  | monogon {K : Set S} (hK : IsCurveDiagram M K) (h : HasMonogon M K) : IsStateValue M K 0

/-- A set with a value is a curve diagram. -/
theorem IsStateValue.isCurveDiagram {K : Set S} {v : StateModule M} (h : IsStateValue M K v) :
    IsCurveDiagram M K := by
  cases h with
  | irreducible h => exact h.1
  | resolution hK => exact hK
  | loop hK => exact hK
  | puncture hK => exact hK
  | monogon hK => exact hK

/-- The size of a curve diagram on which the reductions induct: the number of its crossings,
then the number of its subsets that are closed with closed complement in it.  A resolution
lowers the first number; the removal of a loop keeps the first and lowers the second. -/
noncomputable def reductionSize (M K : Set S) : ℕ ×ₗ ℕ :=
  toLex ({p : S | IsCrossing M K p}.ncard,
    {A : Set S | A ⊆ K ∧ IsClosed A ∧ IsClosed (K \ A)}.ncard)

open Classical in
/-- A value of the subset `K`, and `0` if it has none. -/
noncomputable def stateValue (M : Set S) (K : Set S) : StateModule M :=
  if h : ∃ v, IsStateValue M K v then h.choose else 0

/-- The chosen value of a subset that has a value is one of its values. -/
theorem isStateValue_stateValue {K : Set S} {v : StateModule M} (h : IsStateValue M K v) :
    IsStateValue M K (stateValue M K) := by
  have hex : ∃ v, IsStateValue M K v := ⟨v, h⟩
  rw [stateValue, dif_pos hex]
  exact hex.choose_spec

end MarkedSurface
