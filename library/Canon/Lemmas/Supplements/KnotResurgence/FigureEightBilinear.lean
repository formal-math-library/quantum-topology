/-
Linear and bilinear forms in the values of the series `G⁰` and `G¹` of the figure-eight knot.
-/
import Canon.Lemmas.KnotResurgence.FigureEightDescendantOne

/-!
# Forms in the values of `G⁰` and `G¹`

The series `G⁰` and `G¹` of the figure-eight knot solve a recursion of second order, and their
Casoratian is not zero.  So a linear form in them that vanishes at two neighbours is zero, and a
bilinear form in their values at two points is zero if it vanishes for all parameters.

## Main results

* `Supplements.FigureEight.eq_zero_of_neighbours`
* `Supplements.FigureEight.eq_zero_of_forall`
-/

namespace Supplements.FigureEight

open FigureEightDescendant (gZero gOne casoratian)

variable {q p x y z w : ℂ}

/-- A combination of `G⁰` and `G¹` that is zero at two neighbours is zero. -/
theorem eq_zero_of_neighbours (hq : q ≠ 0) (hq' : ‖q‖ < 1) {k : ℤ}
    (h : x * gZero q k + y * gOne q k = 0) (h' : x * gZero q (k + 1) + y * gOne q (k + 1) = 0) :
    x = 0 ∧ y = 0 := by
  have hc := casoratian hq hq' k
  constructor
  · linear_combination (-x / 2) * hc + gOne q (k + 1) / 2 * h - gOne q k / 2 * h'
  · linear_combination (-y / 2) * hc - gZero q (k + 1) / 2 * h + gZero q k / 2 * h'

/-- A bilinear form in the values at `q` and at `p` that is zero for all parameters is zero. -/
theorem eq_zero_of_forall (hq : q ≠ 0) (hq' : ‖q‖ < 1) (hp : p ≠ 0) (hp' : ‖p‖ < 1)
    (h : ∀ k k' : ℤ, x * (gZero q k * gZero p k') + y * (gZero q k * gOne p k') +
      z * (gOne q k * gZero p k') + w * (gOne q k * gOne p k') = 0) :
    (x = 0 ∧ y = 0) ∧ z = 0 ∧ w = 0 := by
  have key (k' : ℤ) : x * gZero p k' + y * gOne p k' = 0 ∧ z * gZero p k' + w * gOne p k' = 0 := by
    refine eq_zero_of_neighbours hq hq' (k := 0) ?_ ?_
    · linear_combination h 0 k'
    · linear_combination h (0 + 1) k'
  exact ⟨eq_zero_of_neighbours hp hp' (key 0).1 (key (0 + 1)).1,
    eq_zero_of_neighbours hp hp' (key 0).2 (key (0 + 1)).2⟩

end Supplements.FigureEight
