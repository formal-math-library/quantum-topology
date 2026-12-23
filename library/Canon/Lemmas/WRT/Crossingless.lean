/-
The coloured bracket and the linking matrix of a framed diagram without crossings.
-/
import Canon.WRT.Bracket
import Canon.Lemmas.LinkPoly.CableBracket
import Canon.Lemmas.Inertia.Diagonal

/-!
# Framed diagrams without crossings

A diagram without crossings is a family of disjoint circles; with an integer on each circle it is
a diagram of a framed unlink.  For such a diagram the coloured bracket `WRT.colouredSum` is the
product of the values `WRT.colouredStabilizer` of the colour on the framed unknots, and the
linking matrix is diagonal.

## Main results

* `WRT.colouredSum_of_numCrossings_eq_zero`: the coloured bracket of a framed diagram without
  crossings is the product over its circles `c` of the value of the colour on the unknot with
  framing `f c`.
* `WRT.signature_framedLinkingMatrix_of_numCrossings_eq_zero`: the signature of its linking matrix
  is the sum of the signs of the framings.
-/

namespace WRT

open Polynomial

/-- A product of integer powers of one non-zero element of a field is the power with the sum of
the exponents. -/
theorem prod_zpow_eq_zpow_sum {K : Type*} [Field K] {ι : Type*} {b : K} (hb : b ≠ 0)
    (g : ι → ℤ) (s : Finset ι) : ∏ i ∈ s, b ^ g i = b ^ ∑ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, zpow_add₀ hb]

/-- In a diagram without crossings all the linking numbers vanish. -/
theorem linking_of_numCrossings_eq_zero (D : Diagram.PD) (o : D.Orientation)
    (h : D.numCrossings = 0) (a b : D.Component) : D.linking o a b = 0 := by
  have hE : IsEmpty D.Crossing := ⟨fun c => by have := c.2; omega⟩
  unfold Diagram.PD.linking
  rw [Finset.univ_eq_empty, Finset.filter_empty, Finset.sum_empty]

/-- The coloured bracket of a framed diagram without crossings is the product, over its circles
`c`, of the value of the colour on the unknot with framing `f c`. -/
theorem colouredSum_of_numCrossings_eq_zero {R : Type*} [CommRing R] (A : Rˣ) (s : Finset ℕ)
    (D : Diagram.PD) (o : D.Orientation) (f : D.Component → ℤ) (h : D.numCrossings = 0) :
    colouredSum A s D o f = ∏ c, colouredStabilizer A s (f c) := by
  unfold colouredSum LinkPoly.multiBracketAt
  rw [LinkPoly.sum_piFinset_prod_coeff_mul_bracketAt_cable_of_numCrossings_eq_zero A D h]
  refine Finset.prod_congr rfl fun c _ => ?_
  rw [linking_of_numCrossings_eq_zero D o h, sub_zero]
  unfold colouredStabilizer
  congr 1

/-- The linking matrix of a framed diagram without crossings is the diagonal matrix of the
framings. -/
theorem framedLinkingMatrix_of_numCrossings_eq_zero (D : Diagram.PD) (o : D.Orientation)
    (f : D.Component → ℤ) (h : D.numCrossings = 0) :
    framedLinkingMatrix D o f = Matrix.diagonal f := by
  ext a b
  by_cases hab : a = b
  · subst hab
    simp [framedLinkingMatrix]
  · simp [framedLinkingMatrix, hab, linking_of_numCrossings_eq_zero D o h]

/-- The signature of the linking matrix of a framed diagram without crossings is the sum of the
signs of the framings. -/
theorem signature_framedLinkingMatrix_of_numCrossings_eq_zero (D : Diagram.PD)
    (o : D.Orientation) (f : D.Component → ℤ) (h : D.numCrossings = 0) :
    ((framedLinkingMatrix D o f).map (Int.cast : ℤ → ℝ)).signature = ∑ c, Int.sign (f c) := by
  rw [framedLinkingMatrix_of_numCrossings_eq_zero D o f h]
  have hd : (Matrix.diagonal f).map (Int.cast : ℤ → ℝ) = Matrix.diagonal fun c => (f c : ℝ) := by
    ext a b
    by_cases hab : a = b
    · subst hab
      simp
    · simp [hab]
  rw [hd, Matrix.signature_diagonal]
  refine Finset.sum_congr rfl fun c _ => ?_
  rcases lt_trichotomy (f c) 0 with hc | hc | hc
  · have h' : ((f c : ℤ) : ℝ) < 0 := by exact_mod_cast hc
    rw [sign_neg h', Int.sign_eq_neg_one_of_neg hc]
    rfl
  · rw [hc]
    simp
  · have h' : (0 : ℝ) < ((f c : ℤ) : ℝ) := by exact_mod_cast hc
    rw [sign_pos h', Int.sign_eq_one_of_pos hc]
    rfl

end WRT
