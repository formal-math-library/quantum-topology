/-
The forms of the five tetrahedra of a 3-2 move.
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Pi

/-!
# The five tetrahedra of a 3-2 move

The tetrahedra omit one of five ordered points; the face common to those omitting `r` and `s` has
the position `sidePos r s` in the first.  With values `Z r s` of these faces, `fiveForm r` is the
form of the delta factor of the tetrahedron omitting `r`; the alternating sum of the four forms
with `r < 4` vanishes for symmetric values.

## Main results

* `QuantumTeichmuller.sum_fiveForm_eq_zero`
* `QuantumTeichmuller.fiveForm_eq_sum`
-/

open Finset

namespace QuantumTeichmuller

/-- The position of `s` among the points other than `r`. -/
def sidePos (r s : Fin 5) : Fin 4 :=
  if h : (s : ℕ) < r then ⟨s, h.trans_le (Nat.le_of_lt_succ r.isLt)⟩ else
    ⟨(s : ℕ) - 1, by omega⟩

theorem succAbove_sidePos : ∀ {r s : Fin 5}, r ≠ s → r.succAbove (sidePos r s) = s := by decide

theorem sidePos_succAbove : ∀ (r : Fin 5) (k : Fin 4), sidePos r (r.succAbove k) = k := by decide

/-- The coefficient of the face common to the tetrahedra omitting `r`, `s` in the form of the
first. -/
def fiveCoeff (r s : Fin 5) : ℤ :=
  if r = s then 0 else
    if sidePos r s = 0 then 1 else if sidePos r s = 1 then -1 else if sidePos r s = 2 then 1 else 0

/-- The form of the delta factor of the tetrahedron omitting `r`. -/
def fiveForm (r : Fin 5) (Z : Fin 5 → Fin 5 → ℝ) : ℝ :=
  Z r (r.succAbove 0) - Z r (r.succAbove 1) + Z r (r.succAbove 2)

theorem fiveForm_eq_sum (r : Fin 5) (Z : Fin 5 → Fin 5 → ℝ) :
    fiveForm r Z = ∑ s, (fiveCoeff r s : ℝ) * Z r s := by
  rw [Fin.sum_univ_succAbove _ r, Fin.sum_univ_four, fiveForm]
  simp [fiveCoeff, (Fin.succAbove_ne r _).symm, sidePos_succAbove]
  ring

/-- The sign of a form in the vanishing combination. -/
def fiveSign (r : Fin 5) : ℤ :=
  if (r : ℕ) = 4 then 0 else (-1) ^ (r : ℕ)

/-- The combination of the forms which vanishes. -/
theorem sum_fiveForm_eq_zero {Z : Fin 5 → Fin 5 → ℝ} (hZ : ∀ r s, Z r s = Z s r) :
    ∑ r, (fiveSign r : ℝ) * fiveForm r Z = 0 := by
  simp only [Fin.sum_univ_five, fiveForm, show fiveSign 0 = 1 by decide,
    show fiveSign 1 = -1 by decide, show fiveSign 2 = 1 by decide, show fiveSign 3 = -1 by decide,
    show fiveSign 4 = 0 by decide,
    show (0 : Fin 5).succAbove 0 = 1 by decide, show (0 : Fin 5).succAbove 1 = 2 by decide,
    show (0 : Fin 5).succAbove 2 = 3 by decide, show (1 : Fin 5).succAbove 0 = 0 by decide,
    show (1 : Fin 5).succAbove 1 = 2 by decide, show (1 : Fin 5).succAbove 2 = 3 by decide,
    show (2 : Fin 5).succAbove 0 = 0 by decide, show (2 : Fin 5).succAbove 1 = 1 by decide,
    show (2 : Fin 5).succAbove 2 = 3 by decide, show (3 : Fin 5).succAbove 0 = 0 by decide,
    show (3 : Fin 5).succAbove 1 = 1 by decide, show (3 : Fin 5).succAbove 2 = 2 by decide]
  rw [hZ 1 0, hZ 2 0, hZ 2 1, hZ 3 0, hZ 3 1, hZ 3 2]
  push_cast
  ring

/-- The three points other than two given ones, in increasing order. -/
theorem exists_three_of_two : ∀ {p q : Fin 5}, p < q → ∃ a a' a'' : Fin 5, a < a' ∧ a' < a'' ∧
    ∀ r, (r ≠ p ∧ r ≠ q) ↔ (r = a ∨ r = a' ∨ r = a'') := by
  decide

/-- The pivot coefficients of the side of three tetrahedra. -/
theorem fiveCoeff_three : ∀ {a a' a'' : Fin 5}, a < a' → a' < a'' →
    (fiveCoeff a a' = 1 ∨ fiveCoeff a a' = -1) ∧ (fiveCoeff a'' a = 1 ∨ fiveCoeff a'' a = -1) ∧
      fiveSign a' ≠ 0 ∧ (fiveSign a' = 1 ∨ fiveSign a' = -1) := by
  decide

/-- The pivot coefficient of the side of two tetrahedra. -/
theorem fiveCoeff_two : ∀ {p q : Fin 5}, p < q → ¬(p = 3 ∧ q = 4) →
    (fiveCoeff q p = 1 ∨ fiveCoeff q p = -1) ∧ (fiveSign p = 1 ∨ fiveSign p = -1) := by
  decide

end QuantumTeichmuller
