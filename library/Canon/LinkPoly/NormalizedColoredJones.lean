/-
The normalized coloured Jones polynomials of an oriented link diagram: the coloured Jones
invariant, extended linearly in the colour, on the normalized classes `V_n / [n + 1]`.
-/
import Canon.LinkPoly.ColoredJones
import Canon.LinkPoly.QDegree
import Canon.Lemmas.LinkPoly.ChebyshevBasis
import Mathlib.Algebra.Polynomial.Sequence

/-!
# The normalized coloured Jones polynomial `J_K(V_n')`

The representation ring of `U_h(sl_2)` has the basis `V_k`, `k ≥ 0`, of the classes of the
irreducible representations of dimension `k + 1`.  With scalars in the field `ℚ(A)` of rational
functions it is the polynomial ring `ℚ(A)[X]`: `V_1` is `X` and, by the Clebsch–Gordan rule
`V_1 ⊗ V_k ≅ V_{k+1} ⊕ V_{k-1}`, the class `V_k` is the Chebyshev polynomial `S_k`.  The coloured
Jones polynomial `J_K(V_k)` of a knot, `LinkPoly.coloredJones` of colour `k + 1`, is extended to
this ring by linearity in the colour, and the normalized coloured Jones polynomial is its value
on `V_n' = V_n / [n + 1]`.

## Main definitions

* `LinkPoly.normalizedColoredJones`: the normalized coloured Jones polynomial `J_K(V_n')` of an
  oriented diagram, a rational function of the variable `A` of the Kauffman bracket.
* `LinkPoly.repClassBasis`: the basis `V_0, V_1, …` of the representation ring.
* `LinkPoly.coloredJonesOfClass`: the coloured Jones invariant of a diagram as a linear form on
  the representation ring.
-/

namespace LinkPoly

open Diagram Polynomial

/-- The basis `V_0, V_1, V_2, …` of the representation ring of `U_h(sl_2)` with scalars in the
field `ℚ(A)` of rational functions, in its model as the polynomial ring `ℚ(A)[X]`: the class
`V_k` of the irreducible representation of dimension `k + 1` is the Chebyshev polynomial `S_k`,
with `S_0 = 1`, `S_1 = X` and `S_{k+1} = X * S_k - S_{k-1}`. -/
noncomputable def repClassBasis : Module.Basis ℕ (RatFunc ℚ) (RatFunc ℚ)[X] :=
  Polynomial.Sequence.basis
    ⟨fun k => Chebyshev.S (RatFunc ℚ) (k : ℤ), degree_chebyshevS_map (RatFunc ℚ)⟩
    fun k => (monic_chebyshevS_map (RatFunc ℚ) k).leadingCoeff ▸ isUnit_one

/-- The coloured Jones invariant of an oriented diagram `D`, extended by linearity in the colour
to the representation ring `ℚ(A)[X]`: the `ℚ(A)`-linear form that sends the class `V_k`, the
Chebyshev polynomial `S_k`, to the coloured Jones polynomial `J_D(V_k)` of the colour of
dimension `k + 1`, read as a rational function of `A`. -/
noncomputable def coloredJonesOfClass (D : PD) (o : D.Orientation) :
    (RatFunc ℚ)[X] →ₗ[RatFunc ℚ] RatFunc ℚ :=
  repClassBasis.constr (RatFunc ℚ) fun k => toRatFunc (coloredJones D o (k + 1))

/-- The normalized coloured Jones polynomial `J_K(V_n')` of a knot `K` with framing `0`, given by
an oriented diagram `D`, for `n ≥ 0`.  Here `V_n` is the irreducible representation of
`U_h(sl_2)` of dimension `n + 1`, the coloured Jones polynomial `J_K(V_n)` is extended by
linearity in the colour to the representation ring with scalars in the field of rational
functions, and `V_n' = V_n / [n + 1]` is the class `V_n` divided by the quantum integer
`[n + 1] = (v ^ (n + 1) - v ^ (-n - 1)) / (v - v⁻¹) = v ^ n + v ^ (n - 2) + ⋯ + v ^ (-n)`.  So
`J_K(V_n') = J_K(V_n) / [n + 1]`: the polynomial `J_K(V_n)` divided by its value `[n + 1]` on the
unknot, and the unknot gets the value `1`.

See more: habiro-unified-wrt p.5
See more: costantino-6j-hyperbolic-volume p.14
See more: habiro-unified-wrt p.23
Convention: the value is a rational function of the variable `A` of the Kauffman bracket, with `v = A ^ (-2)`; the representation ring over `ℚ(A)` is the polynomial ring, `V_k` the Chebyshev polynomial `S_k`; `J_K(V_k)` is `LinkPoly.coloredJones` of colour `k + 1`, any writhe; links: one colour. -/
noncomputable def normalizedColoredJones (D : PD) (o : D.Orientation) (n : ℕ) : RatFunc ℚ :=
  coloredJonesOfClass D o
    (C (∑ j ∈ Finset.range (n + 1), (RatFunc.X : RatFunc ℚ) ^ (4 * (j : ℤ) - 2 * n))⁻¹ *
      Chebyshev.S (RatFunc ℚ) (n : ℤ))

end LinkPoly
