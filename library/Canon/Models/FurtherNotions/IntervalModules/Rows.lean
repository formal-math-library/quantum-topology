import Canon.Lemmas.ComparisonTheorems.IntervalModules.TruthTriples
import Canon.Lemmas.FactorizationHomology.Interval
import Canon.Lemmas.InfinityCat.DeltaCut
import Canon.FurtherNotions.IntervalModules

/-!
# Examples of rows of intervals

The parts of a row are the intervals `[-1, x)`, `(x, y)` and `(x, 1]` of `[-1, 1]` and the empty
set, according to the step.  A single interval is a row.

## Main definitions and results

* `ComparisonTheorems.IntervalModules.IntervalRow.isPart_zero_one_iff` and the lemmas after it: the parts
  for each of the five steps.
* `ComparisonTheorems.IntervalModules.IntervalRow.one`: the row with one part.
-/

universe u

open CategoryTheory SSet Simplicial Opposite InfinityCat FactorizationHomology Set

namespace ComparisonTheorems.IntervalModules.IntervalRow

/-- The parts for the step from `0` to `1` are the intervals `[-1, x)`. -/
theorem isPart_zero_one_iff {U : Set ℝ} :
    IsPart 0 1 U ↔ ∃ x, -1 < x ∧ x ≤ 1 ∧ U = Ico (-1) x := by
  rw [IsPart, if_neg (by decide), IntervalOp.isBasic_Icc_iff]
  constructor
  · rintro ⟨⟨x, h1, h2, rfl⟩ | ⟨x, y, h1, h2, h3, rfl⟩ | ⟨x, h1, h2, rfl⟩, hl, hr⟩
    · exact ⟨x, h1, h2, rfl⟩
    · exact absurd (hl.2 rfl).1 (not_lt.2 h1)
    · exact absurd (hr.1 ⟨h2, le_rfl⟩) (by decide)
  · rintro ⟨x, h1, h2, rfl⟩
    exact ⟨Or.inl ⟨x, h1, h2, rfl⟩, iff_of_true ⟨le_rfl, h1⟩ rfl,
      iff_of_false (fun h => absurd h.2 (not_lt.2 h2)) (by decide)⟩

/-- The parts for the step inside `1` are the open intervals. -/
theorem isPart_one_one_iff {U : Set ℝ} :
    IsPart 1 1 U ↔ ∃ x y, -1 ≤ x ∧ x < y ∧ y ≤ 1 ∧ U = Ioo x y := by
  rw [IsPart, if_neg (by decide), IntervalOp.isBasic_Icc_iff]
  constructor
  · rintro ⟨⟨x, h1, h2, rfl⟩ | ⟨x, y, h1, h2, h3, rfl⟩ | ⟨x, h1, h2, rfl⟩, hl, hr⟩
    · exact absurd (hl.1 ⟨le_rfl, h1⟩) (by decide)
    · exact ⟨x, y, h1, h2, h3, rfl⟩
    · exact absurd (hr.1 ⟨h2, le_rfl⟩) (by decide)
  · rintro ⟨x, y, h1, h2, h3, rfl⟩
    exact ⟨Or.inr (Or.inl ⟨x, y, h1, h2, h3, rfl⟩),
      iff_of_false (fun h => absurd h.1 (not_lt.2 h1)) (by decide),
      iff_of_false (fun h => absurd h.2 (not_lt.2 h3)) (by decide)⟩

/-- The parts for the step from `1` to `2` are the intervals `(x, 1]`. -/
theorem isPart_one_two_iff {U : Set ℝ} :
    IsPart 1 2 U ↔ ∃ x, -1 ≤ x ∧ x < 1 ∧ U = Ioc x 1 := by
  rw [IsPart, if_neg (by decide), IntervalOp.isBasic_Icc_iff]
  constructor
  · rintro ⟨⟨x, h1, h2, rfl⟩ | ⟨x, y, h1, h2, h3, rfl⟩ | ⟨x, h1, h2, rfl⟩, hl, hr⟩
    · exact absurd (hl.1 ⟨le_rfl, h1⟩) (by decide)
    · exact absurd (hr.2 rfl).2 (not_lt.2 h3)
    · exact ⟨x, h1, h2, rfl⟩
  · rintro ⟨x, h1, h2, rfl⟩
    exact ⟨Or.inr (Or.inr ⟨x, h1, h2, rfl⟩),
      iff_of_false (fun h => absurd h.1 (not_lt.2 h1)) (by decide), iff_of_true ⟨h2, le_rfl⟩ rfl⟩

/-- The part for a step inside `0` is empty. -/
theorem isPart_zero_zero_iff {U : Set ℝ} : IsPart 0 0 U ↔ U = ∅ := by
  rw [IsPart, if_pos (by decide)]

/-- The part for a step inside `2` is empty. -/
theorem isPart_two_two_iff {U : Set ℝ} : IsPart 2 2 U ↔ U = ∅ := by
  rw [IsPart, if_pos (by decide)]

/-- The row with the one part `U`, for the step from `i` to `j`. -/
def one (i j : Fin 3) (h : i ≤ j) (h' : (j : ℕ) ≤ i + 1) (U : Set ℝ) (hU : IsPart i j U) :
    IntervalRow.{u} :=
  ⟨⟨stepCells i j h h', fun _ => U⟩, fun c => by
    obtain rfl : c = fun _ => (0 : Fin 1) := funext fun _ => Subsingleton.elim (α := Fin 1) _ _
    exact hU,
    fun c c' hc => absurd (Subsingleton.elim (α := Fin 1) (c 0) (c' 0)) hc.ne⟩

end ComparisonTheorems.IntervalModules.IntervalRow
