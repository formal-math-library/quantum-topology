/-
The floors of a straight wave beside a part of multiplicity three.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.StraightLine

/-!
# Floors with one step off the unit level

Let the part `r` have multiplicity three and a unit level, the part `q` multiplicity two. A straight
wave can then leave the unit level of `r` in one strip of a period alone, by one, and cross the two
strips of `q` beside it at the unit level of the same sign and the others at the other one.

## Main definitions

* `Manifold3.SeifertIsotopy.IsThreeFloors`

This file contains lemmas and auxiliary definitions only.
-/

namespace Manifold3.SeifertIsotopy

/-- The numbers `n`, periodic over `2 P` sides, step by the level `l` of sign `σ` across the strips
of the part `r`, but for one strip of a period, where they step by `l - σ`; across the two strips
of the part `q` beside it they step by the level of sign `σ`, elsewhere by that of sign `-σ`. -/
def IsThreeFloors (α : Fin 3 → ℤ) (P : ℤ) (q r : Fin 3) (n : ℤ → ℤ) : Prop :=
  ∃ σ l m₀ : ℤ, (σ = 1 ∨ σ = -1) ∧ α r + 3 * l = σ ∧ stripPart m₀ = r ∧
    n (m₀ + 1) = n m₀ + (l - σ) ∧
    (∀ m, stripPart m = r → ¬2 * P ∣ m - m₀ → n (m + 1) = n m + l) ∧
    ∀ m, stripPart m = q → α q + 2 * (n (m + 1) - n m) =
      if 2 * P ∣ m - m₀ - 1 ∨ 2 * P ∣ m - m₀ + 1 then σ else -σ

/-- The numbers of three floors cross the part `q` at its two levels. -/
theorem IsThreeFloors.step_q {α : Fin 3 → ℤ} {P : ℤ} {q r : Fin 3} {n : ℤ → ℤ}
    (h : IsThreeFloors α P q r n) {e : ℤ} (he : α q + 2 * e = -1) {m : ℤ}
    (hm : stripPart m = q) : n (m + 1) = n m + e ∨ n (m + 1) = n m + (e + 1) := by
  obtain ⟨σ, l, m₀, hσ, -, -, -, -, hq⟩ := h
  have := hq m hm
  split_ifs at this <;> omega

end Manifold3.SeifertIsotopy
