/-
The trivial and the sign braiding of the lines labelled by a group of two elements.
-/
import Canon.Lemmas.TensorCat.PointedSkelBraided
import Mathlib.Algebra.Field.Rat

/-!
# Two braidings of lines

* `TensorCat.PointedSkel.trivialBraided`: every pair of lines braids with scalar `1`.
* `TensorCat.PointedSkel.signBraided`: two odd lines braid with scalar `-1`, as in super vector
  spaces.
-/

namespace TensorCat.PointedSkel

open CategoryTheory

/-- The trivial braiding of the lines labelled by `ℤˣ`. -/
abbrev trivialBraided : BraidedCategory (PointedSkel ℚ ℤˣ) :=
  PointedSkel.braidedOfBichar (fun _ _ => 1) (fun _ _ _ => (mul_one 1).symm)
    (fun _ _ _ => (mul_one 1).symm)

/-- The sign braiding of the lines labelled by `ℤˣ`: `-1` on the pair of two odd lines. -/
abbrev signBraided : BraidedCategory (PointedSkel ℚ ℤˣ) :=
  PointedSkel.braidedOfBichar (fun a b => if a = -1 ∧ b = -1 then -1 else 1)
    (fun a b b' => by rcases Int.units_eq_one_or a with rfl | rfl <;>
      rcases Int.units_eq_one_or b with rfl | rfl <;>
      rcases Int.units_eq_one_or b' with rfl | rfl <;> simp [show (1 : ℤˣ) ≠ -1 by decide])
    (fun a a' b => by rcases Int.units_eq_one_or a with rfl | rfl <;>
      rcases Int.units_eq_one_or a' with rfl | rfl <;>
      rcases Int.units_eq_one_or b with rfl | rfl <;> simp [show (1 : ℤˣ) ≠ -1 by decide])

end TensorCat.PointedSkel
