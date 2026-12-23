/-
The bracket of a single crossing: the coefficients of its two crossingless pairings.
-/
import Canon.Tangle.KauffmanBracket
import Canon.Lemmas.Tangle.SmallCodes
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum.Basic

/-!
# The bracket of one crossing

The code of one crossing has two resolutions.  One of them pairs each bottom end point with the top
end point above it, the other one pairs the two bottom end points and the two top end points, and
neither has a closed curve.  So the bracket of the crossing has the coefficient `1` at the pairing
of its `0`-resolution and `-q⁻¹` at the pairing of its `1`-resolution.

## Main results

* `TangleB.PD.bracket_coeff`: the coefficient of a crossingless pairing in the bracket of a code, as
  a sum over the resolutions with that pairing.
* `TangleB.PD.bracket_crossing_coeff`: the four coefficients of the brackets of the two crossings.
* `TangleB.PD.evalTwo`: the value of a Laurent polynomial at `q = 2`, which tells these
  coefficients apart.
-/

namespace TangleB

namespace PD

open Example LaurentPolynomial

/-- The coefficient of a crossingless pairing `τ` in the bracket of a code: the sum, over the
resolutions whose curves pair the end points as `τ` does, of `(-q⁻¹)` to the number of
`1`-resolutions times `q + q⁻¹` to the number of closed curves. -/
theorem bracket_coeff {a b : ℕ} (D : PD a b) (τ : TemperleyLiebB.Diagram a b) :
    D.bracket τ = ∑ s ∈ Finset.univ.filter (fun s : D.State => D.partner s = τ.1),
      (-T (-1)) ^ (Finset.univ.filter fun c => s c = true).card *
        (T 1 + T (-1)) ^ D.numCircles s := by
  classical
  unfold bracket
  rw [Finsupp.finsetSum_apply, Finset.sum_filter]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases h : TemperleyLiebB.IsDiagram (D.partner s)
  · rw [dif_pos h, Finsupp.single_apply]
    have e : D.pairing s h = τ ↔ D.partner s = τ.1 :=
      ⟨fun e => by rw [← e]; rfl, fun e => Subtype.ext e⟩
    by_cases h' : D.partner s = τ.1
    · rw [if_pos (e.mpr h'), if_pos h']
    · rw [if_neg (fun x => h' (e.mp x)), if_neg h']
  · rw [dif_neg h, Finsupp.zero_apply, if_neg]
    intro e
    exact h (e ▸ τ.2)

/-- The brackets of the two crossings of two strands.  For the crossing with the strand from the
lower left to the upper right in front, the pairing by two vertical arcs has the coefficient `1`
and the pairing of the two bottom points and of the two top points has the coefficient `-q⁻¹`; for
the crossing with the other strand in front it is the other way round. -/
theorem bracket_crossing_coeff
    (v h : TemperleyLiebB.Diagram 2 2) (hv : v.1 = TemperleyLiebB.idPartner 2)
    (hh : h.1 = Sum.map (Equiv.swap 0 1) (Equiv.swap 0 1)) :
    (crossing true).bracket v = 1 ∧ (crossing true).bracket h = -T (-1) ∧
      (crossing false).bracket v = -T (-1) ∧ (crossing false).bracket h = 1 := by
  have hc : ∀ ov s, (crossing ov).numCircles s = 0 := by decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [bracket_coeff, hv, show (Finset.univ.filter fun s : (crossing true).State =>
      (crossing true).partner s = TemperleyLiebB.idPartner 2) = {fun _ => false} from by decide,
      Finset.sum_singleton, hc]
    simp
  · rw [bracket_coeff, hh, show (Finset.univ.filter fun s : (crossing true).State =>
      (crossing true).partner s = Sum.map (Equiv.swap 0 1) (Equiv.swap 0 1)) = {fun _ => true}
      from by decide, Finset.sum_singleton, hc]
    simp
  · rw [bracket_coeff, hv, show (Finset.univ.filter fun s : (crossing false).State =>
      (crossing false).partner s = TemperleyLiebB.idPartner 2) = {fun _ => true} from by decide,
      Finset.sum_singleton, hc]
    simp
  · rw [bracket_coeff, hh, show (Finset.univ.filter fun s : (crossing false).State =>
      (crossing false).partner s = Sum.map (Equiv.swap 0 1) (Equiv.swap 0 1)) = {fun _ => false}
      from by decide, Finset.sum_singleton, hc]
    simp

/-- The value of a Laurent polynomial with integer coefficients at `q = 2`, a rational number. -/
noncomputable def evalTwo : LaurentPolynomial ℤ →+* ℚ :=
  LaurentPolynomial.eval₂ (Int.castRingHom ℚ) (Units.mk0 2 (by norm_num))

/-- The value of `q ^ n` at `q = 2`. -/
theorem evalTwo_T (n : ℤ) : evalTwo (T n) = (2 : ℚ) ^ n := by
  unfold evalTwo
  rw [LaurentPolynomial.eval₂_T]
  simp

end PD

end TangleB
