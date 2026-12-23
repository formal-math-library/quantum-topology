/-
One marking of a vertex integral, on any of the three legs.
-/
import Canon.Lemmas.TopologicalVertex.HodgeSide.TwoPoint

/-!
# One marking on three legs

For weights `w` with sum zero the leg `i` has the framing `w (i+1) / w i` and a marking `n` there
has the factor `legWeight w i n`.  A family in one marking that, multiplied by `z = n / w i`, is
that factor times a polynomial in `z`, or a polynomial over `z + z'`, is continued between the legs
`i` and `i + 1` along `w (i+2) / w i`, in the normalisation of the framed amplitude of the vertex.

## Main definitions

* `TopologicalVertex.HodgeSide.legWeight`: the factor of a marking.

## Main results

* `TopologicalVertex.HodgeSide.isContinued_of_polynomial`,
  `TopologicalVertex.HodgeSide.isContinued_of_pole`: the continuation.
-/

noncomputable section

open Homfly.TorusKnot TopologicalVertex.Continuation

namespace TopologicalVertex.HodgeSide

variable {K : Type*} [Field K] [Algebra ℚ K] {w : Fin 3 → K}

/-- The factor `∏_(0<k<n) (n f + k) / (n-1)! / w i`, `f = w (i+1) / w i`, of a marking. -/
def legWeight (w : Fin 3 → K) (i : Fin 3) (n : ℕ) : K :=
  legFactor (w (i + 1) / w i) n / w i

omit [Algebra ℚ K] in
/-- The three weights around a leg. -/
theorem sum_weights_eq_zero (hs : w 0 + w 1 + w 2 = 0) (i : Fin 3) :
    w i + w (i + 1) + w (i + 2) = 0 := by
  fin_cases i <;> simp <;> linear_combination hs

/-- The factor in the framing of the pair of legs `i` and `i + 1`, seen from `i`. -/
theorem neg_one_pow_mul_legWeight (hw : ∀ i, w i ≠ 0) (hs : w 0 + w 1 + w 2 = 0) (i : Fin 3)
    (m : ℕ) : (-1) ^ (m - 1) * legWeight w i m = legFactor (w (i + 2) / w i) m / w i := by
  have h := sum_weights_eq_zero hs i
  have : w (i + 2) / w i = -1 - w (i + 1) / w i := by
    have := hw i
    field_simp
    linear_combination h
  rw [legWeight, this, legFactor_neg_one_sub, mul_div_assoc]

omit [Algebra ℚ K] in
/-- The framing at the next leg. -/
theorem nextFraming_pair (hw : ∀ i, w i ≠ 0) (hs : w 0 + w 1 + w 2 = 0) (i : Fin 3) :
    nextFraming (w (i + 2) / w i) = w (i + 2) / w (i + 1) := by
  have h := sum_weights_eq_zero hs i
  have h0 := hw i
  have h1 := hw (i + 1)
  have hne : 1 + w (i + 2) / w i = -(w (i + 1) / w i) := by
    field_simp; linear_combination h
  rw [nextFraming, hne]
  field_simp

omit [Algebra ℚ K] in
/-- The pair framing is not `-1`. -/
theorem one_add_pair_ne_zero (hw : ∀ i, w i ≠ 0) (hs : w 0 + w 1 + w 2 = 0) (i : Fin 3) :
    1 + w (i + 2) / w i ≠ 0 := by
  have h0 := hw i
  have e : 1 + w (i + 2) / w i = -(w (i + 1) / w i) := by
    field_simp; linear_combination sum_weights_eq_zero hs i
  rw [e]
  exact neg_ne_zero.2 (div_ne_zero (hw _) h0)

variable {X : Fin 3 → ℕ → K}

/-- **A marking with a polynomial dependence is continued.** -/
theorem isContinued_of_polynomial (hw : ∀ i, w i ≠ 0) (hs : w 0 + w 1 + w 2 = 0) (P : Polynomial K)
    (hX : ∀ j (n : ℕ), 0 < n → (n : K) / w j * X j n = P.eval ((n : K) / w j) * legWeight w j n)
    (i : Fin 3) :
    IsContinued (w (i + 2) / w i) (fun m => (-1) ^ (m - 1) * (w (i + 2) / w i * m) * X i m)
      fun l => nextFraming (w (i + 2) / w i) * l * X (i + 1) l := by
  refine ((isContinued_polynomial_leg (hw i) (hw (i + 1)) (hw (i + 2))
    (sum_weights_eq_zero hs i) P).const_mul (w (i + 2))).congr (fun m hm => ?_) fun l hl => ?_
  · rw [← neg_one_pow_mul_legWeight hw hs]
    linear_combination (w (i + 2) * (-1 : K) ^ (m - 1)) * hX i m hm
  · have h := hX (i + 1) l hl
    rw [legWeight, add_assoc, show (1 + 1 : Fin 3) = 2 from rfl] at h
    rw [nextFraming_pair hw hs]
    linear_combination w (i + 2) * h

/-- **A marking with a pole at the ratio of another marking is continued.** -/
theorem isContinued_of_pole (hw : ∀ i, w i ≠ 0) (hs : w 0 + w 1 + w 2 = 0)
    (hirr : ∀ i (r : ℚ), w (i + 2) / w i ≠ r) (P : Polynomial K) (j' : Fin 3) {d : ℕ} (hd : 0 < d)
    (hX : ∀ j (n : ℕ), 0 < n → (n : K) / w j * X j n =
      P.eval ((n : K) / w j) * (legWeight w j n / ((n : K) / w j + (d : K) / w j')))
    (i : Fin 3) :
    IsContinued (w (i + 2) / w i) (fun m => (-1) ^ (m - 1) * (w (i + 2) / w i * m) * X i m)
      fun l => nextFraming (w (i + 2) / w i) * l * X (i + 1) l := by
  have h0 := hw i
  have h1 := hw (i + 1)
  have h2 := hw (i + 2)
  have hx : w j' = w i ∨ w j' = w (i + 1) ∨ w j' = w (i + 2) := by
    fin_cases i <;> fin_cases j' <;> simp
  refine (((isContinued_leg_div_add h0 h1 h2 (sum_weights_eq_zero hs i) (hirr i) hx
    hd).mul_polynomial (one_add_pair_ne_zero hw hs i)
      (P.comp (Polynomial.C (w (i + 2))⁻¹ * Polynomial.X))).const_mul (w (i + 2))).congr
    (fun m hm => ?_) fun l hl => ?_
  · rw [← neg_one_pow_mul_legWeight hw hs, Polynomial.eval_comp, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X,
      show (w (i + 2))⁻¹ * (w (i + 2) / w i * (m : K)) = (m : K) / w i by field_simp]
    linear_combination (w (i + 2) * (-1 : K) ^ (m - 1)) * hX i m hm
  · have h := hX (i + 1) l hl
    rw [legWeight, add_assoc, show (1 + 1 : Fin 3) = 2 from rfl] at h
    rw [nextFraming_pair hw hs, Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X,
      show (w (i + 2))⁻¹ * (w (i + 2) / w (i + 1) * (l : K)) = (l : K) / w (i + 1) by field_simp]
    linear_combination w (i + 2) * h

end TopologicalVertex.HodgeSide
