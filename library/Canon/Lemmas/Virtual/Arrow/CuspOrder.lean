/-
The arrow number of a loop and the order in which its cusps are cancelled.
-/
import Canon.Lemmas.Virtual.Arrow.CuspReduced
import Mathlib.Algebra.Group.Action.Defs

/-!
# The arrow number and the order of the cancellations

The definition of the arrow number always cancels the first possible pair of cusps, read from a
starting point in a direction of travel.  None of these choices matters.

## Main results

* `Virtual.length_eq_two_mul_arrowNumber`: any order of the cancellations.
* `Virtual.arrowNumber_eq_of_isRotated`: any starting point.
* `Virtual.arrowNumber_reverse_map_not`: either direction of travel.
-/

namespace Virtual

open CuspWord Relation

variable {l l' : List Bool}

/-- Twice the arrow number is the absolute value of the alternating sum of the sides. -/
theorem two_mul_arrowNumber (he : Even l.length) : 2 * arrowNumber l = (altSum l).natAbs := by
  obtain ⟨h₁, h₂⟩ := reduceCusps_spec l
  obtain ⟨h₃, h₄⟩ := length_eq_of_reflTransGen h₁ h₂ he
  rw [← h₃, arrowNumber, Nat.two_mul_div_two_of_even h₄]

/-- **However the cusps of a loop are cancelled**, until no two neighbours are on the same side,
twice the arrow number of them are left. -/
theorem length_eq_two_mul_arrowNumber (he : Even l.length) (h : ReflTransGen Cancels l l')
    (hr : IsReduced l') : l'.length = 2 * arrowNumber l := by
  rw [two_mul_arrowNumber he, (length_eq_of_reflTransGen h hr he).1]

/-- **The starting point on the loop does not matter.** -/
theorem arrowNumber_eq_of_isRotated (he : Even l.length) (h : l ~r l') :
    arrowNumber l' = arrowNumber l := by
  have h₁ := two_mul_arrowNumber (h.perm.length_eq ▸ he)
  rw [natAbs_altSum_of_isRotated h he, ← two_mul_arrowNumber he] at h₁
  omega

/-- **The direction of travel does not matter**: the other one reads the cusps in the opposite order
and exchanges left and right. -/
theorem arrowNumber_reverse_map_not (he : Even l.length) :
    arrowNumber (l.map not).reverse = arrowNumber l := by
  have hn : ∀ m : List Bool, altSum (m.map not) = -altSum m := fun m => by
    induction m with
    | nil => rfl
    | cons b m ih => cases b <;> simp [altSum_cons, ih, sideValue] <;> ring
  have h₁ := two_mul_arrowNumber (l := (l.map not).reverse) (by simpa using he)
  rw [altSum, List.map_reverse, List.alternatingSum_reverse, smul_eq_mul, Int.natAbs_mul,
    Int.natAbs_pow, Int.natAbs_neg, Int.natAbs_one, one_pow, one_mul, ← altSum, hn, Int.natAbs_neg,
    ← two_mul_arrowNumber he] at h₁
  omega

end Virtual
