/-
The quadruple point identity of a quandle 3-cocycle.
-/
import Canon.Skein.Quandle.Basic
import Mathlib.Algebra.Group.Commute.Units
import Mathlib.Algebra.BigOperators.Fin

/-!
# The quadruple point of a family of broken surface diagrams

Four sheets, numbered from the bottom, meet at a quadruple point of the trace of a family of
diagrams.  Near it each of the four triple lines has two rays, according to the side of the omitted
sheet, and each ray lies either before or after the event.  With the colours `p`, `q`, `r`, `s`
of the four sheets on the side from which all normals point away, the triple point on the two rays
that omit the sheets one to four have the weights

* `θ q r s` on both rays, as the bottom sheet does not change the colours above it;
* `θ p r s` and `θ (p ∗ q) r s`;
* `θ p q s` and `θ (p ∗ r) (q ∗ r) s`;
* `θ p q r` and `θ (p ∗ s) (q ∗ s) (r ∗ s)`.

The sign of the triple point that omits the sheet `i` is `(-1) ^ i` times the sign of the time
along the coordinate of that sheet, so whatever these four signs are, the products before and
after the event agree: this is the cocycle identity.

## Main results

* `Quandle.quadruplePoint_prod_eq`: the products of the weights before and after agree.
-/

open Quandles

namespace Quandle

variable {X : Type*} [Quandle X] {G : Type*} [CommGroup G]

/-- The weight on the negative and on the positive ray of the triple line that omits the sheet `i`,
counted from the bottom. -/
def quadrupleWeight (θ : X → X → X → G) (p q r s : X) (i : Fin 4) (positive : Bool) : G :=
  ![θ q r s,
    if positive then θ (p ∗ q) r s else θ p r s,
    if positive then θ (p ∗ r) (q ∗ r) s else θ p q s,
    if positive then θ (p ∗ s) (q ∗ s) (r ∗ s) else θ p q r] i

/-- **Conservation at a quadruple point.**  Let `a i` tell whether the time increases along the
coordinate of the sheet `i`.  The signed product of the weights of the four triple points after
the event, the signs being `(-1) ^ i` times the sign of `a i`, equals that before the event. -/
theorem quadruplePoint_prod_eq {θ : X → X → X → G}
    (h : ∀ p q r s, θ p q r * θ (p ∗ r) (q ∗ r) s * θ p r s =
      θ (p ∗ q) r s * θ p q s * θ (p ∗ s) (q ∗ s) (r ∗ s))
    (p q r s : X) (a : Fin 4 → Bool) :
    ∏ i, quadrupleWeight θ p q r s i (a i) ^
        ((-1 : ℤ) ^ (i : ℕ) * if a i then 1 else -1) =
      ∏ i, quadrupleWeight θ p q r s i (!a i) ^
        ((-1 : ℤ) ^ (i : ℕ) * if a i then 1 else -1) := by
  have key : ∀ i, quadrupleWeight θ p q r s i (a i) ^
        ((-1 : ℤ) ^ (i : ℕ) * if a i then 1 else -1) =
      (quadrupleWeight θ p q r s i true / quadrupleWeight θ p q r s i false) ^ ((-1 : ℤ) ^ (i : ℕ)) *
        quadrupleWeight θ p q r s i (!a i) ^
          ((-1 : ℤ) ^ (i : ℕ) * if a i then 1 else -1) := fun i => by
    cases a i <;> simp [zpow_neg, div_eq_mul_inv, mul_zpow, mul_comm]
  rw [Finset.prod_congr rfl fun i _ => key i, Finset.prod_mul_distrib, mul_eq_right,
    Fin.prod_univ_four]
  simp only [quadrupleWeight, Fin.val_zero, Fin.val_one, Fin.val_two,
    show ((3 : Fin 4) : ℕ) = 3 from rfl]
  simp only [Matrix.cons_val, Bool.false_eq_true, if_true, if_false, div_self', one_mul,
    pow_one, pow_zero, neg_one_sq, zpow_one, show ((-1 : ℤ) ^ 3) = -1 from rfl, zpow_neg,
    inv_div]
  rw [div_mul_div_comm, div_mul_div_comm, div_eq_one]
  have := h p q r s
  simp only [mul_comm, mul_left_comm, mul_assoc] at this ⊢
  exact this

end Quandle
