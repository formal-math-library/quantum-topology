import Canon.NumberTheory.RationalReconstruction
import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Algebra.Order.Group.Int

namespace RationalReconstructionSanity

open Int

/-- Characterisation: modulo `11` with `b = 5`, `r* = t* = 2`, the pair `(−1, 2)` is a solution
(`−1 ≡ 5 · 2 = 10`) and `(1, 2)` is not (`1 ≢ 10`), so `−1/2` is the reconstructed fraction.
Catalogue: nt-def-rational-reconstruction. -/
theorem isRationalReconstruction_eleven_five :
    IsRationalReconstruction 11 5 2 2 (-1) 2 ∧ ¬IsRationalReconstruction 11 5 2 2 1 2 := by
  unfold IsRationalReconstruction Int.ModEq
  decide

/-- Characterisation: negative denominators are allowed: `(1, −2)` solves the same instance as
`(−1, 2)` (`1 ≡ 5 · (−2) = −10 (mod 11)`).
Catalogue: nt-def-rational-reconstruction. -/
theorem isRationalReconstruction_neg_denominator :
    IsRationalReconstruction 11 5 2 2 1 (-2) := by
  unfold IsRationalReconstruction Int.ModEq
  decide

/-- Degenerate: the denominator `0` is never a solution, for any `n, b, r*, t*` and numerator,
although `r ≡ b · 0` holds whenever `n ∣ r`.
Catalogue: nt-def-rational-reconstruction. -/
theorem not_isRationalReconstruction_zero (n b rStar tStar r : ℤ) :
    ¬IsRationalReconstruction n b rStar tStar r 0 := by
  rintro ⟨-, -, h, -⟩
  simp at h

/-- Degenerate: the bounds are inclusive, down to `r* = 0`: with `n = 7`, `b = 0`, `r* = 0`,
`t* = 3`, the pair `(0, 3)` attains both bounds and is a solution.
Catalogue: nt-def-rational-reconstruction. -/
theorem isRationalReconstruction_rStar_zero :
    IsRationalReconstruction 7 0 0 3 0 3 := by
  unfold IsRationalReconstruction Int.ModEq
  decide

/-- Characterisation: `n = 11`, `b = 5`, `r* = t* = 2` is an instance of the problem
(`8 < 11`, solution `(−1, 2)`).
Catalogue: nt-def-rational-reconstruction. -/
theorem exists_problem_eleven_five :
    ∃ P : RationalReconstructionProblem, P.n = 11 ∧ P.b = 5 ∧ P.rStar = 2 ∧ P.tStar = 2 :=
  ⟨⟨11, 5, 2, 2, by decide, by decide, by decide,
    ⟨-1, 2, isRationalReconstruction_eleven_five.1⟩⟩, rfl, rfl, rfl, rfl⟩

/-- Non-instance: `n = 11`, `b = 3`, `r* = t* = 2` satisfies the standing inequalities but is not
an instance: no `r ≡ 3 t (mod 11)` has `|r| ≤ 2` and `0 < |t| ≤ 2`, so the promise fails.
Catalogue: nt-def-rational-reconstruction. -/
theorem not_exists_problem_eleven_three :
    ¬∃ P : RationalReconstructionProblem, P.n = 11 ∧ P.b = 3 ∧ P.rStar = 2 ∧ P.tStar = 2 := by
  rintro ⟨P, hn, hb, hr, ht⟩
  obtain ⟨r, t, hc, hr', ht0, ht'⟩ := P.exists_solution
  rw [hn, hb] at hc
  rw [hr] at hr'
  rw [ht] at ht'
  unfold Int.ModEq at hc
  rw [abs_le] at hr' ht'
  have ht0' : t ≠ 0 := abs_pos.mp ht0
  have hts : t = -2 ∨ t = -1 ∨ t = 1 ∨ t = 2 := by omega
  rcases hts with rfl | rfl | rfl | rfl <;> omega

/-- Instance (Shoup, Example 4.5, p. 94): Bob's instance from the seven decimal digits
`7197183` of Alice's `z = 511/710`, namely `n = 10⁷`, `b = 7197183`, `r* = t* = M = 1000`
(`2 · 10⁶ < 10⁷`), with the solution `(70, −710)` (`7197183 · (−710) ≡ 70 (mod 10⁷)`): the
remainder `r = 511 · 10⁷ − 710 · 7197183` of Bob's extended Euclidean run at `s' = 511`,
`t' = −710`.
Catalogue: nt-def-rational-reconstruction. -/
def shoupEx45 : RationalReconstructionProblem where
  n := 10 ^ 7
  b := 7197183
  rStar := 1000
  tStar := 1000
  rStar_nonneg := by decide
  tStar_pos := by decide
  two_mul_mul_lt := by decide
  exists_solution := ⟨70, -710, by unfold IsRationalReconstruction Int.ModEq; decide⟩

/-- Non-instance: no instance has `n = 2 r* t*`; here `n = 8`, `r* = t* = 2` (where uniqueness
would fail in general, e.g. `n = 2`, `b = 1`, `r* = t* = 1` has the ratios `1` and `−1`).
Catalogue: nt-def-rational-reconstruction. -/
theorem not_exists_problem_eight :
    ¬∃ P : RationalReconstructionProblem, P.n = 8 ∧ P.rStar = 2 ∧ P.tStar = 2 := by
  rintro ⟨P, hn, hr, ht⟩
  have h := P.two_mul_mul_lt
  rw [hn, hr, ht] at h
  omega

end RationalReconstructionSanity
