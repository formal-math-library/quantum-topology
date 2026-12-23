/-
The circle with one virtual crossing and the virtual trefoil compared with the unknot.
-/
import Canon.Lemmas.Virtual.OrientationMatters

/-!
# Virtual diagrams and the unknot

A circle that crosses itself once, at a virtual crossing, is a diagram of the unknot.  The virtual
trefoil is not: at `A = 2` its normalised bracket is `79/1024`, and that of the circle is `1`.

## Main results

* `Virtual.equivalent_kinkVirtual_circle`, `Virtual.not_equivalent_virtualTrefoil_circle`.
-/

open LaurentPolynomial

namespace Virtual

open Witnesses

/-- **A circle with one virtual crossing represents the unknot.** -/
theorem equivalent_kinkVirtual_circle : kinkVirtual.Equivalent (circles 1) :=
  .rel _ _ (.inr (.inr (.inr (.inr (by decide +kernel)))))

/-- The values at `A = 2` of the normalised brackets of the circle and of the virtual trefoil. -/
theorem eval_normalizedBracket_circle_virtualTrefoil :
    eval₂ (Int.castRingHom ℚ) (Units.mk0 (2 : ℚ) two_ne_zero) (circles 1).normalizedBracket = 1 ∧
      eval₂ (Int.castRingHom ℚ) (Units.mk0 (2 : ℚ) two_ne_zero) virtualTrefoil.normalizedBracket =
        79 / 1024 := by
  rw [eval_normalizedBracket, eval_normalizedBracket]
  decide +kernel

/-- **The virtual trefoil does not represent the unknot.** -/
theorem not_equivalent_virtualTrefoil_circle :
    ¬ virtualTrefoil.Equivalent (circles 1) := fun h => by
  have h1 := congrArg (eval₂ (Int.castRingHom ℚ) (Units.mk0 (2 : ℚ) two_ne_zero))
    (normalizedBracket_eq_of_equivalent h (by decide +kernel))
  rw [eval_normalizedBracket_circle_virtualTrefoil.1,
    eval_normalizedBracket_circle_virtualTrefoil.2] at h1
  norm_num at h1

end Virtual
