/-
The bracket and the normalised bracket of the diagram of one crossing, at the pairing by two
vertical arcs.
-/
import Canon.Tangle.KauffmanBracket
import Canon.Lemmas.Tangle.SmallCodes

/-!
# The bracket of one crossing

For the diagram of two strands with one crossing, the strand from the lower left to the upper
right in front, exactly one of the two resolutions pairs the end points by two vertical arcs, the
`0`-resolution, and it has no closed curve.  So the coefficient of this pairing in the bracket is
`1`, and in the normalised bracket, for both strands directed upwards, it is `q⁻¹`.
-/

namespace TangleB

namespace PD

open Example LaurentPolynomial

variable {a b : ℕ}

/-- The coefficient of a crossingless pairing in the bracket is the sum of the weights of the
resolutions whose curves pair the end points in this way. -/
theorem bracket_coeff_eq_sum (D : PD a b) (τ : TemperleyLiebB.Diagram a b) :
    D.bracket τ = ∑ s : D.State, if D.partner s = τ.1 then
      (-T (-1)) ^ (Finset.univ.filter fun c => s c = true).card *
        (T 1 + T (-1)) ^ D.numCircles s else 0 := by
  classical
  unfold bracket
  rw [Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases h : TemperleyLiebB.IsDiagram (D.partner s)
  · rw [dif_pos h, Finsupp.single_apply]
    have e : D.pairing s h = τ ↔ D.partner s = τ.1 :=
      ⟨fun e => by rw [← e]; rfl, fun e => Subtype.ext e⟩
    by_cases h' : D.partner s = τ.1
    · rw [if_pos (e.mpr h'), if_pos h']
    · rw [if_neg fun x => h' (e.mp x), if_neg h']
  · rw [dif_neg h, Finsupp.zero_apply, if_neg]
    exact fun e => h (e ▸ τ.2)

/-- In the bracket of a crossing with the strand from the lower left to the upper right in
front, the pairing by two vertical arcs has the coefficient `1`. -/
theorem bracket_crossing_true_of_idPartner (τ : TemperleyLiebB.Diagram 2 2)
    (hτ : τ.1 = TemperleyLiebB.idPartner 2) : (crossing true).bracket τ = 1 := by
  rw [bracket_coeff_eq_sum, hτ, Finset.sum_eq_single (fun _ => false)]
  · rw [if_pos (by decide), show (crossing true).numCircles (fun _ => false) = 0 from by decide,
      show (Finset.univ.filter fun c : (crossing true).Crossing =>
        (fun _ : (crossing true).Crossing => false) c = true).card = 0 from by decide]
    simp
  · intro s _ hs
    refine if_neg ?_
    revert s
    decide
  · exact fun h => absurd (Finset.mem_univ _) h

/-- The normalised bracket of a positive crossing, both strands directed upwards, is `q⁻¹` times
its bracket. -/
theorem normalizedBracket_crossing_true :
    (crossing true).normalizedBracket (crossingOrient true true) =
      (T (-1) : LaurentPolynomial ℤ) • (crossing true).bracket := by
  unfold normalizedBracket
  rw [show (crossing true).xCount (crossingOrient true true) = 0 from by decide,
    show (crossing true).yCount (crossingOrient true true) = 1 from by decide]
  norm_num

/-- The powers `q⁻¹` and `1` of the variable are different Laurent polynomials, and so are `q`
and `q⁻¹`. -/
theorem T_neg_one_ne :
    (T (-1) : LaurentPolynomial ℤ) ≠ 1 ∧ (T 1 : LaurentPolynomial ℤ) ≠ T (-1) := by
  have hT : ∀ m k : ℤ, (T m : LaurentPolynomial ℤ).coeff k = if m = k then 1 else 0 :=
    fun m k => by rw [T, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  constructor
  · intro h
    have h1 := congrArg (fun p : LaurentPolynomial ℤ => p.coeff (-1)) h
    rw [← T_zero] at h1
    simp only [hT] at h1
    simp at h1
  · intro h
    have h1 := congrArg (fun p : LaurentPolynomial ℤ => p.coeff 1) h
    simp only [hT] at h1
    simp at h1

end PD

end TangleB
