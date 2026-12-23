/-
The parity-coloured bracket of the unknot with one crossing.
-/
import Canon.Lemmas.LinkPoly.MultiBracket
import Canon.Lemmas.WRT.KinkColour
import Canon.Lemmas.WRT.OddLevelStabilizer
import Canon.WRT.SpinRefinement

/-!
# The parity-coloured bracket of the unknot with one crossing

The diagram of the unknot with one positive crossing and the framing `n` has, coloured by a part
of one parity of the Kirby colour, the value of the circle with framing `n`: the twists of the
colours make up for the writhe.

## Main statements

* `WRT.parityColouredSum_kinkCode_eq`
-/

open Polynomial Diagram

namespace WRT

/-- The bracket of the positive kink with framing `n`, coloured by the part of parity `ε`, is that
of the circle with framing `n`. -/
theorem parityColouredSum_kinkCode_eq (r : ℕ) (A : ℂˣ)
    (o : (Example.kinkCode true).Orientation) (n : ℤ) (ε : ℤˣ) :
    parityColouredSum r A (Example.kinkCode true) o (fun _ => n) (fun _ => ε) =
      colouredStabilizer A
        ((Finset.range (r - 1)).filter fun i : ℕ => (-1 : ℤˣ) ^ i = ε) n := by
  obtain ⟨hU⟩ := Fintype.card_eq_one_iff_nonempty_unique.1 (PD.card_component_kinkCode true)
  unfold parityColouredSum twistedColor
  simp only [PD.linking_kinkCode, if_true]
  rw [LinkPoly.multiBracketAt_sum_of_unique, colouredStabilizer_eq_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [multiBracketAt_kinkCode_chebyshevS, ← mul_assoc,
    show twistFactor A i ^ n = twistFactor A i ^ (n - 1) * twistFactor A i by
      rw [zpow_sub_one, inv_mul_cancel_right], Units.val_mul]
  ring

end WRT
