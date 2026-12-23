/-
The coloured bracket of a framed knot diagram as a sum of values of coloured Jones polynomials.
-/
import Canon.Lemmas.WRT.KnotSurgery

/-!
# The coloured bracket of a framed knot diagram

For a framed diagram with one component the bracket with the colour `∑_{i ∈ s} ⟨e_i⟩ e_i` is a
sum of values of the coloured Jones polynomials of the diagram, in which the writhe no longer
appears: the framing enters through the twist factors alone.

## Main results

* `WRT.colouredSum_eq_sum_coloredJonesAt`: the coloured bracket of a framed diagram with one
  component, with the framing `p`, is `∑_{i ∈ s} ⟨e_i⟩ μ_i ^ p (-1) ^ i J_{i+1}`.
-/

open Polynomial

namespace WRT

variable {R : Type*} [CommRing R]

/-- The coloured bracket of a framed diagram with one component, with the framing `p`, as a sum
of values of coloured Jones polynomials: the colour `e_i` contributes `⟨e_i⟩ μ_i ^ p (-1) ^ i`
times the coloured Jones expression of colour `i + 1`. -/
theorem colouredSum_eq_sum_coloredJonesAt (A : Rˣ) (s : Finset ℕ) (D : Diagram.PD)
    (o : D.Orientation) [Unique D.Component] (f : D.Component → ℤ) :
    colouredSum A s D o f = ∑ i ∈ s,
      (Chebyshev.S R i).eval (-((A ^ 2 : Rˣ) : R) - ((A ^ 2)⁻¹ : Rˣ))
        * ((twistFactor A i ^ f default : Rˣ) : R)
        * ((-1) ^ i * LinkPoly.coloredJonesAt A D o (i + 1)) := by
  rw [colouredSum_of_unique]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hz : twistFactor A i ^ (f default - D.writhe o)
      = twistFactor A i ^ f default * twistFactor A i ^ (-D.writhe o) := by
    rw [sub_eq_add_neg, zpow_add]
  rw [coloredJonesAt_succ, Fintype.card_unique, mul_one, hz, Units.val_mul]
  have h1 : (-1 : R) ^ i * (-1) ^ i = 1 := by rw [← mul_pow]; simp
  linear_combination
    (-((Chebyshev.S R i).eval (-((A ^ 2 : Rˣ) : R) - ((A ^ 2)⁻¹ : Rˣ))
      * ((twistFactor A i ^ f default : Rˣ) : R) * ((twistFactor A i ^ (-D.writhe o) : Rˣ) : R)
      * LinkPoly.multiBracketAt A D fun _ => Chebyshev.S R i)) * h1

end WRT
