/-
Tests of the reduced coloured Jones polynomials.
-/
import Canon.LinkPoly.ColoredJonesRatio
import Canon.LinkPoly.Jones
import Canon.LinkPoly.ColoredJones.Sanity
import Canon.LinkPoly.KauffmanBracket.Sanity
import Canon.LinkPoly.QDegree.Sanity
import Canon.Lemmas.LinkPoly.ChebyshevLoop
import Canon.Lemmas.LinkPoly.ColoredJonesLoop
import Canon.Lemmas.LinkPoly.ColoredJones
import Canon.Lemmas.LinkPoly.ColoredJonesIntegral
import Canon.Lemmas.LinkPoly.ColoredJonesInvariance
import Canon.Lemmas.LinkPoly.MultiBracket
import Canon.Lemmas.Diagram.Cable
import Canon.Lemmas.LinkPoly.Iso
import Canon.Lemmas.LinkPoly.JonesBridge

/-!
# Tests of the reduced coloured Jones polynomials

* The normalisation: the value `1` on the round circle for every colour `n ≥ 1` and either
  orientation; the round circle of the definition is the crossingless unknot of the examples; the
  orientation chosen for it does not matter.
* The colours `1` and `0`: the value `1`, and the value `0` of a quotient by zero.
* Diagrams without crossings: `k + 1` circles have the value `[n] ^ k`; two circles and the
  empty diagram for the colour `2`, the latter with a value that is not a Laurent polynomial.
* The colour `2`: the reduced polynomial is the Jones polynomial, up to the sign
  `(-1) ^ (k - 1)` for `k` components; the values on the two trefoils, on the diagrams of the
  unknot with one crossing and on the Hopf link with both orientations; the highest and lowest
  powers of `q = A ^ (-4)` for the right-handed trefoil and for the Hopf link; the trefoil is
  told from the unknot and from its mirror image.
* The colours `3` and `4` on diagrams with crossings: the values of the literature on the two
  trefoils and on the figure-eight knot, and the value `1` on the diagrams of the unknot with
  one crossing, which tests the correction of the framing beyond the colour `2`; formula (4.2)
  of Chen and Yang for the figure-eight knot and the colours `1` to `4`.
* The formula of the definition for a diagram with `k` components and the formula of the
  sources for a diagram of a knot, in terms of the Kauffman multi-bracket; display (2) of Futer,
  Kalfagianni and Purcell with the quantum integer `[n + 1]` in the denominator, and the failure
  on the round circle of the denominator `A ^ (2 * n) - A ^ (-2 * n)` printed there; the values
  at a unit of a field.
* Knots: for a planar diagram of a knot and a colour `n ≥ 1` the quotient is a Laurent
  polynomial in `q = A ^ (-4)` with integer coefficients.
-/

namespace LinkPoly

namespace ColoredJonesRatioSanity

open Diagram LaurentPolynomial

/-! ### Auxiliary computations in the Laurent polynomials -/

/-- The unit `((-1) ^ m * A⁻¹ ^ j) ^ w` of the Laurent polynomials has the value
`(-1) ^ (m * |w|) * A ^ (-j * w)`. -/
theorem coe_zpow_writheFactor (m j : ℕ) (w : ℤ) :
    ((((-1 : ℤ[T;T⁻¹]ˣ) ^ m * ((isUnit_T (R := ℤ) 1).unit)⁻¹ ^ j) ^ w : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) =
      (-1) ^ (m * w.natAbs) * T (-(j : ℤ) * w) := by
  have hx : ((((-1 : ℤ[T;T⁻¹]ˣ) ^ m * ((isUnit_T (R := ℤ) 1).unit)⁻¹ ^ j : ℤ[T;T⁻¹]ˣ)) : ℤ[T;T⁻¹]) =
      (-1) ^ m * T (-(j : ℤ)) := by
    rw [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, Units.val_neg,
      Units.val_one, KauffmanBracketSanity.inv_unit_T, T_pow]
    congr 2
    ring
  have hy : ((((-1 : ℤ[T;T⁻¹]ˣ) ^ m * ((isUnit_T (R := ℤ) 1).unit)⁻¹ ^ j)⁻¹ : ℤ[T;T⁻¹]ˣ) :
      ℤ[T;T⁻¹]) = (-1) ^ m * T (j : ℤ) := by
    rw [mul_inv, ← inv_pow, ← inv_pow, inv_inv, inv_neg_one, Units.val_mul,
      Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one,
      IsUnit.unit_spec, T_pow]
    congr 2
    ring
  rcases Int.natAbs_eq w with h | h
  · rw [h, zpow_natCast, Units.val_pow_eq_pow_val, hx, mul_pow, ← pow_mul, T_pow,
      Int.natAbs_natCast]
    congr 2
    ring
  · rw [h, zpow_neg, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val, hy, mul_pow, ← pow_mul,
      T_pow, Int.natAbs_neg, Int.natAbs_natCast]
    congr 2
    ring

/-- For the colour `2` the coloured Jones polynomial is the Kauffman bracket with the correction
by the writhe `w` and the sign of the `k` components: `(-A ^ 3) ^ (-w) * (-1) ^ k * ⟨D⟩`. -/
theorem coloredJones_two (D : PD) (o : D.Orientation) :
    coloredJones D o 2 = (-1) ^ (D.writhe o).natAbs * T (-3 * D.writhe o) *
      (-1) ^ Fintype.card D.Component * kauffmanBracket D := by
  have hS : Polynomial.Chebyshev.S ℤ[T;T⁻¹] (((2 : ℕ) : ℤ) - 1) = Polynomial.X := by
    norm_num
  obtain ⟨e, r, h⟩ := (PD.iso_iff _ _).1 D.cable_one_iso
  have hb : multiBracketAt (isUnit_T (R := ℤ) 1).unit D (fun _ => Polynomial.X) =
      kauffmanBracket D := by
    have h1 := multiBracketAt_monomial (isUnit_T (R := ℤ) 1).unit D (fun _ => 1)
    simp only [pow_one] at h1
    rw [h1]
    exact bracketAt_eq_of_isIsoVia _ h
  rw [coloredJones_eq_multiBracket]
  unfold multiBracket
  rw [hS, hb]
  have h1 : (2 - 1 : ℕ) = 1 := rfl
  have h2 : (2 ^ 2 - 1 : ℕ) = 3 := rfl
  rw [h1, h2, one_mul, coe_zpow_writheFactor, one_mul]
  norm_num

/-- The coloured Jones polynomial of colour `2` of the round circle is `A ^ 2 + A ^ (-2)`. -/
theorem coloredJones_roundCircle_two (o : roundCircle.Orientation) :
    coloredJones roundCircle o 2 = T 2 + T (-2) := by
  rw [coloredJones_of_numCrossings_eq_zero roundCircle o rfl 2]
  have h : roundCircle.loops = 1 := rfl
  rw [h, pow_one, Finset.sum_range_succ, Finset.sum_range_one]
  norm_num

/-- The value of the round circle, read as a rational function, is not zero for a colour
`n ≥ 1`. -/
theorem toRatFunc_coloredJones_roundCircle_ne_zero (o : roundCircle.Orientation) (n : ℕ)
    (hn : 1 ≤ n) : toRatFunc (coloredJones roundCircle o n) ≠ 0 := by
  rw [coloredJones_of_numCrossings_eq_zero roundCircle o rfl n]
  have h : roundCircle.loops = 1 := rfl
  rw [h, pow_one]
  exact (qDegree_toRatFunc_sum_range_T n hn).1

/-! ### The round circle, the colours `0` and `1`, diagrams without crossings -/

/-- The normalisation of the sources: the round circle has the value `1` for every colour
`n ≥ 1`, whichever way it is oriented. -/
theorem coloredJonesRatio_roundCircle (o : roundCircle.Orientation) (n : ℕ) (hn : 1 ≤ n) :
    coloredJonesRatio roundCircle o n = 1 := by
  unfold coloredJonesRatio
  rw [coloredJones_of_numCrossings_eq_zero roundCircle o rfl n,
    ← coloredJones_of_numCrossings_eq_zero roundCircle roundCircleOrientation rfl n]
  exact div_self (toRatFunc_coloredJones_roundCircle_ne_zero _ n hn)

/-- The round circle by which the definition divides is the crossingless diagram of the unknot
among the standard examples, and that diagram has the value `1` for every colour `n ≥ 1`. -/
theorem coloredJonesRatio_unknot (o : Example.unknot.Orientation) (n : ℕ) (hn : 1 ≤ n) :
    roundCircle = Example.unknot ∧ coloredJonesRatio Example.unknot o n = 1 :=
  ⟨rfl, coloredJonesRatio_roundCircle o n hn⟩

/-- The quotient does not depend on the orientation chosen for the round circle in the
definition. -/
theorem coloredJonesRatio_eq_div (D : PD) (o : D.Orientation) (o' : roundCircle.Orientation)
    (n : ℕ) :
    coloredJonesRatio D o n =
      toRatFunc (coloredJones D o n) / toRatFunc (coloredJones roundCircle o' n) := by
  unfold coloredJonesRatio
  rw [coloredJones_of_numCrossings_eq_zero roundCircle o' rfl n,
    ← coloredJones_of_numCrossings_eq_zero roundCircle roundCircleOrientation rfl n]

/-- The colour `1` gives the value `1` on every oriented diagram. -/
theorem coloredJonesRatio_one (D : PD) (o : D.Orientation) : coloredJonesRatio D o 1 = 1 := by
  have h1 : ∀ (D : PD) (o : D.Orientation), coloredJones D o 1 = 1 := fun D o =>
    coloredJonesSum_one _ D o
  unfold coloredJonesRatio
  rw [h1, h1, map_one, div_one]

/-- The colour `0` gives the value `0` on every oriented diagram: this is the value of a
quotient by zero. -/
theorem coloredJonesRatio_zero (D : PD) (o : D.Orientation) : coloredJonesRatio D o 0 = 0 := by
  unfold coloredJonesRatio
  rw [coloredJones_of_numCrossings_eq_zero roundCircle roundCircleOrientation rfl 0]
  have h : roundCircle.loops = 1 := rfl
  rw [h, pow_one, Finset.sum_range_zero, map_zero, div_zero]

/-- A diagram without crossings that consists of `k + 1` circles has the value `[n] ^ k`, where
`[n] = A ^ (2 * (n - 1)) + A ^ (2 * (n - 3)) + ⋯ + A ^ (-2 * (n - 1))` is the value of one circle
before the division. -/
theorem coloredJonesRatio_of_numCrossings_eq_zero (D : PD) (o : D.Orientation)
    (h : D.numCrossings = 0) (k : ℕ) (hk : D.loops = k + 1) (n : ℕ) (hn : 1 ≤ n) :
    coloredJonesRatio D o n =
      toRatFunc (∑ j ∈ Finset.range n, T (2 * ((n : ℤ) - 1) - 4 * (j : ℤ))) ^ k := by
  have h0 := (qDegree_toRatFunc_sum_range_T n hn).1
  have hl : roundCircle.loops = 1 := rfl
  unfold coloredJonesRatio
  rw [coloredJones_of_numCrossings_eq_zero D o h n,
    coloredJones_of_numCrossings_eq_zero roundCircle roundCircleOrientation rfl n, hk, hl,
    pow_one, map_pow, pow_succ, mul_div_assoc, div_self h0, mul_one]

/-- Two disjoint circles and the colour `2`: the value is `A ^ 2 + A ^ (-2)`, which is
`q ^ (1 / 2) + q ^ (-1 / 2)` for `q = A ^ (-4)`. -/
theorem coloredJonesRatio_unlink_two (o : (Example.unlink 2).Orientation) :
    coloredJonesRatio (Example.unlink 2) o 2 =
      (RatFunc.X : RatFunc ℚ) ^ (2 : ℤ) + RatFunc.X ^ (-2 : ℤ) := by
  rw [coloredJonesRatio_of_numCrossings_eq_zero (Example.unlink 2) o rfl 1 rfl 2 (by norm_num),
    pow_one, Finset.sum_range_succ, Finset.sum_range_one, map_add, toRatFunc_T, toRatFunc_T]
  norm_num

/-- The empty diagram and the colour `2`: the value is the inverse of `A ^ 2 + A ^ (-2)`, and it
is not a Laurent polynomial in `A`. -/
theorem coloredJonesRatio_empty_two (o : Example.empty.Orientation) :
    coloredJonesRatio Example.empty o 2 =
        ((RatFunc.X : RatFunc ℚ) ^ (2 : ℤ) + RatFunc.X ^ (-2 : ℤ))⁻¹ ∧
      ∀ f : ℤ[T;T⁻¹], toRatFunc f ≠ coloredJonesRatio Example.empty o 2 := by
  have h : Example.empty.loops = 0 := rfl
  have hv : coloredJonesRatio Example.empty o 2 = (toRatFunc (T 2 + T (-2)))⁻¹ := by
    unfold coloredJonesRatio
    rw [coloredJones_roundCircle_two, coloredJones_of_numCrossings_eq_zero Example.empty o rfl 2,
      h, pow_zero, map_one, one_div]
  refine ⟨by rw [hv, map_add, toRatFunc_T, toRatFunc_T], fun f hf => ?_⟩
  have hle := minQDegree_toRatFunc_le_maxQDegree f
  rw [hf, hv, minQDegree_inv, maxQDegree_inv, qDegree_unknot_two.1, qDegree_unknot_two.2] at hle
  norm_num at hle

/-! ### The colour `2`: the Jones polynomial -/

/-- If the coloured Jones polynomial of colour `2` of a diagram is `P * (A ^ 2 + A ^ (-2))`, then
the reduced polynomial of colour `2` is `P`. -/
theorem coloredJonesRatio_two_of_eq_mul (D : PD) (o : D.Orientation) (P : ℤ[T;T⁻¹])
    (h : coloredJones D o 2 = P * (T 2 + T (-2))) : coloredJonesRatio D o 2 = toRatFunc P := by
  have hne := toRatFunc_coloredJones_roundCircle_ne_zero roundCircleOrientation 2 (by norm_num)
  unfold coloredJonesRatio
  rw [h, ← coloredJones_roundCircle_two roundCircleOrientation, map_mul, mul_div_assoc,
    div_self hne, mul_one]

/-- For the colour `2` the reduced polynomial is the Jones polynomial `V`: on an oriented diagram
with `k ≥ 1` components it is `(-1) ^ (k - 1)` times `V` with the unit `u = A ^ (-2)` substituted
for `t ^ (1 / 2)`; for a diagram of a knot it is `V` itself. -/
theorem coloredJonesRatio_two_eq_jones (D : PD) (o : D.Orientation)
    (h : 0 < D.numCrossings ∨ 0 < D.loops) (u : ℤ[T;T⁻¹]ˣ) (hu : (u : ℤ[T;T⁻¹]) = T (-2)) :
    coloredJonesRatio D o 2 = (-1) ^ (Fintype.card D.Component + 1) *
      toRatFunc (eval₂ (Int.castRingHom ℤ[T;T⁻¹]) u (jones D o)) := by
  have hu' : u = (isUnit_T (-2)).unit := Units.ext (by rw [hu, IsUnit.unit_spec])
  have hj : (-T 2 - T (-2)) * eval₂ (Int.castRingHom ℤ[T;T⁻¹]) (isUnit_T (-2)).unit (jones D o) =
      (-1) ^ (D.writhe o).natAbs * T (-3 * D.writhe o) * kauffmanBracket D :=
    delta_mul_eval₂_jonesSum D o h
  rw [hu', coloredJonesRatio_two_of_eq_mul D o ((-1) ^ (Fintype.card D.Component + 1) *
    eval₂ (Int.castRingHom ℤ[T;T⁻¹]) (isUnit_T (-2)).unit (jones D o)), map_mul, map_pow, map_neg,
    map_one]
  rw [coloredJones_two, mul_right_comm, ← hj]
  ring

/-- The right-handed trefoil: for the colour `2` the value is `A ^ (-4) + A ^ (-12) - A ^ (-16)`,
which is the Jones polynomial `q + q ^ 3 - q ^ 4` for `q = A ^ (-4)`, whichever way the diagram
is oriented. -/
theorem coloredJonesRatio_trefoilRight (o : Example.trefoilRight.Orientation) :
    coloredJonesRatio Example.trefoilRight o 2 =
      (RatFunc.X : RatFunc ℚ) ^ (-4 : ℤ) + RatFunc.X ^ (-12 : ℤ) - RatFunc.X ^ (-16 : ℤ) := by
  have hc : Fintype.card Example.trefoilRight.Component = 1 := by decide
  rw [coloredJonesRatio_two_of_eq_mul _ o (T (-4) + T (-12) - T (-16)), map_sub, map_add,
    toRatFunc_T, toRatFunc_T, toRatFunc_T]
  have h3 : (3 : ℤ).natAbs = 3 := rfl
  rw [coloredJones_two, KauffmanBracketSanity.writhe_trefoilRight, hc,
    KauffmanBracketSanity.kauffmanBracket_trefoilRight, h3]
  norm_num only [pow_succ, pow_zero, one_mul, mul_add, add_mul, mul_sub,
    sub_mul, neg_mul, mul_neg, ← T_add, mul_one, neg_neg, T_zero, Int.reduceMul, Int.reduceNeg,
    Int.reduceAdd]
  abel

/-- The same value for one explicit orientation of the diagram of the right-handed trefoil. -/
theorem coloredJonesRatio_trefoilRightOrientation :
    coloredJonesRatio Example.trefoilRight Example.trefoilRightOrientation 2 =
      (RatFunc.X : RatFunc ℚ) ^ (-4 : ℤ) + RatFunc.X ^ (-12 : ℤ) - RatFunc.X ^ (-16 : ℤ) :=
  coloredJonesRatio_trefoilRight _

/-- The left-handed trefoil: for the colour `2` the value is `A ^ 4 + A ^ 12 - A ^ 16`, the
polynomial of the right-handed trefoil with `q` and `q⁻¹` exchanged. -/
theorem coloredJonesRatio_trefoilLeft (o : Example.trefoilLeft.Orientation) :
    coloredJonesRatio Example.trefoilLeft o 2 =
      (RatFunc.X : RatFunc ℚ) ^ (4 : ℤ) + RatFunc.X ^ (12 : ℤ) - RatFunc.X ^ (16 : ℤ) := by
  have hc : Fintype.card Example.trefoilLeft.Component = 1 := by decide
  have h3 : (-3 : ℤ).natAbs = 3 := rfl
  rw [coloredJonesRatio_two_of_eq_mul _ o (T 4 + T 12 - T 16), map_sub, map_add,
    toRatFunc_T, toRatFunc_T, toRatFunc_T]
  rw [coloredJones_two, KauffmanBracketSanity.writhe_trefoilLeft, hc,
    KauffmanBracketSanity.kauffmanBracket_trefoilLeft, h3]
  norm_num only [pow_succ, pow_zero, one_mul, mul_add, add_mul, mul_sub,
    sub_mul, neg_mul, mul_neg, ← T_add, mul_one, neg_neg, T_zero, Int.reduceMul, Int.reduceNeg,
    Int.reduceAdd]
  abel

/-- The highest and the lowest power of `q = A ^ (-4)` in the reduced polynomial of colour `2`
of the right-handed trefoil are `4` and `1`, those of `q + q ^ 3 - q ^ 4`. -/
theorem qDegree_coloredJonesRatio_trefoilRight (o : Example.trefoilRight.Orientation) :
    maxQDegree (coloredJonesRatio Example.trefoilRight o 2) = 4 ∧
      minQDegree (coloredJonesRatio Example.trefoilRight o 2) = 1 := by
  have h : coloredJonesRatio Example.trefoilRight o 2 =
      toRatFunc (T (-4) + T (-12) - T (-16)) := by
    rw [coloredJonesRatio_trefoilRight, map_sub, map_add, toRatFunc_T, toRatFunc_T, toRatFunc_T]
  rw [h]
  exact qDegree_rightTrefoil

/-- The reduced polynomial tells the right-handed trefoil from the unknot and from its mirror
image. -/
theorem coloredJonesRatio_trefoilRight_ne (o : Example.trefoilRight.Orientation)
    (o' : Example.trefoilLeft.Orientation) :
    coloredJonesRatio Example.trefoilRight o 2 ≠ 1 ∧
      coloredJonesRatio Example.trefoilRight o 2 ≠ coloredJonesRatio Example.trefoilLeft o' 2 := by
  have h4 := (qDegree_coloredJonesRatio_trefoilRight o).2
  constructor
  · intro h
    rw [h, minQDegree_one] at h4
    norm_num at h4
  · intro h
    have hl : coloredJonesRatio Example.trefoilLeft o' 2 = toRatFunc (T 4 + T 12 - T 16) := by
      rw [coloredJonesRatio_trefoilLeft, map_sub, map_add, toRatFunc_T, toRatFunc_T, toRatFunc_T]
    have h5 := qDegree_toRatFunc_of_extreme_exponents (T 4 + T 12 - T 16) 4 16 (by simp) (by simp)
      (by
        intro k hk
        simp only [AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_sub, T_apply,
          Finsupp.coe_add, Finsupp.coe_sub, Pi.add_apply, Pi.sub_apply] at hk
        by_contra hcon
        apply hk
        have h1 : (4 : ℤ) ≠ k := by omega
        have h2 : (12 : ℤ) ≠ k := by omega
        have h3 : (16 : ℤ) ≠ k := by omega
        simp [h1, h2, h3])
    rw [h, hl, h5.2] at h4
    norm_num at h4

/-- The first Reidemeister move in the examples: the diagrams of the unknot with one crossing,
of either sign, have the value `1` for the colour `2`, like the round circle. -/
theorem coloredJonesRatio_kink (o : Example.kink.Orientation) (o' : Example.kinkNeg.Orientation) :
    coloredJonesRatio Example.kink o 2 = 1 ∧ coloredJonesRatio Example.kinkNeg o' 2 = 1 := by
  have hc : Fintype.card Example.kink.Component = 1 := by decide
  have hc' : Fintype.card Example.kinkNeg.Component = 1 := by decide
  have h1 : (1 : ℤ).natAbs = 1 := rfl
  have h1' : (-1 : ℤ).natAbs = 1 := rfl
  constructor
  · rw [coloredJonesRatio_two_of_eq_mul _ o 1, map_one]
    rw [coloredJones_two, KauffmanBracketSanity.writhe_kink, hc,
      KauffmanBracketSanity.kauffmanBracket_kink, h1]
    norm_num only [pow_succ, pow_zero, one_mul, mul_add, add_mul, mul_sub,
      sub_mul, neg_mul, mul_neg, ← T_add, mul_one, neg_neg, T_zero, Int.reduceMul, Int.reduceNeg,
      Int.reduceAdd]
    abel
  · rw [coloredJonesRatio_two_of_eq_mul _ o' 1, map_one]
    rw [coloredJones_two, KauffmanBracketSanity.writhe_kinkNeg, hc',
      KauffmanBracketSanity.kauffmanBracket_kinkNeg, h1']
    norm_num only [pow_succ, pow_zero, one_mul, mul_add, add_mul, mul_sub,
      sub_mul, neg_mul, mul_neg, ← T_add, mul_one, neg_neg, T_zero, Int.reduceMul, Int.reduceNeg,
      Int.reduceAdd]
    abel

/-- The Hopf link, a diagram with two components: for the colour `2` and the orientation with
two positive crossings the value is `A ^ (-2) + A ^ (-10)`, which is `q ^ (1 / 2) + q ^ (5 / 2)`;
with one component reversed it is `A ^ 2 + A ^ 10`.  These are the Jones polynomials
`-t ^ (1 / 2) - t ^ (5 / 2)` and `-t ^ (-1 / 2) - t ^ (-5 / 2)` with the sign `(-1) ^ (k - 1)`
of a diagram with `k = 2` components. -/
theorem coloredJonesRatio_hopf :
    coloredJonesRatio Example.hopf Example.hopfOrientation 2 =
        (RatFunc.X : RatFunc ℚ) ^ (-2 : ℤ) + RatFunc.X ^ (-10 : ℤ) ∧
      coloredJonesRatio Example.hopf Example.hopfOrientationNeg 2 =
        (RatFunc.X : RatFunc ℚ) ^ (2 : ℤ) + RatFunc.X ^ (10 : ℤ) := by
  have hc : Fintype.card Example.hopf.Component = 2 := by decide
  have hw : Example.hopf.writhe Example.hopfOrientation = 2 := by decide
  have hw' : Example.hopf.writhe Example.hopfOrientationNeg = -2 := by decide
  have h2 : (2 : ℤ).natAbs = 2 := rfl
  have h2' : (-2 : ℤ).natAbs = 2 := rfl
  constructor
  · rw [coloredJonesRatio_two_of_eq_mul _ _ (T (-2) + T (-10)), map_add, toRatFunc_T,
      toRatFunc_T]
    rw [coloredJones_two, hw, hc, KauffmanBracketSanity.kauffmanBracket_hopf, h2]
    norm_num only [pow_succ, pow_zero, one_mul, mul_add, add_mul, mul_sub,
      sub_mul, neg_mul, mul_neg, ← T_add, mul_one, neg_neg, T_zero, Int.reduceMul, Int.reduceNeg,
      Int.reduceAdd]
    abel
  · rw [coloredJonesRatio_two_of_eq_mul _ _ (T 2 + T 10), map_add, toRatFunc_T, toRatFunc_T]
    rw [coloredJones_two, hw', hc, KauffmanBracketSanity.kauffmanBracket_hopf, h2']
    norm_num only [pow_succ, pow_zero, one_mul, mul_add, add_mul, mul_sub,
      sub_mul, neg_mul, mul_neg, ← T_add, mul_one, neg_neg, T_zero, Int.reduceMul, Int.reduceNeg,
      Int.reduceAdd]
    abel

/-- The Hopf link with two positive crossings: the highest and the lowest power of `q = A ^ (-4)`
in the reduced polynomial of colour `2` are `5 / 2` and `1 / 2`, those of the Jones polynomial
`-q ^ (1 / 2) - q ^ (5 / 2)`; for a link with an even number of components they are not
integers. -/
theorem qDegree_coloredJonesRatio_hopf :
    maxQDegree (coloredJonesRatio Example.hopf Example.hopfOrientation 2) = 5 / 2 ∧
      minQDegree (coloredJonesRatio Example.hopf Example.hopfOrientation 2) = 1 / 2 := by
  have h : coloredJonesRatio Example.hopf Example.hopfOrientation 2 =
      toRatFunc (T (-2) + T (-10)) := by
    rw [coloredJonesRatio_hopf.1, map_add, toRatFunc_T, toRatFunc_T]
  have he := qDegree_toRatFunc_of_extreme_exponents (T (-2) + T (-10)) (-10) (-2)
    (by simp) (by simp)
    (by
      intro k hk
      simp only [AddMonoidAlgebra.coeff_add, T_apply, Finsupp.coe_add, Pi.add_apply] at hk
      by_contra hcon
      apply hk
      have h1 : (-2 : ℤ) ≠ k := by omega
      have h2 : (-10 : ℤ) ≠ k := by omega
      simp [h1, h2])
  rw [h]
  constructor
  · rw [he.1]
    norm_num
  · rw [he.2]
    norm_num

/-! ### The colours `3` and `4` on diagrams with crossings -/

/-- If the coloured Jones polynomial of colour `n ≥ 1` of a diagram is `[n] * P`, where
`[n] = A ^ (2 * n - 2) + A ^ (2 * n - 6) + ⋯ + A ^ (2 - 2 * n)` is the value of the round circle,
then the reduced polynomial of colour `n` is `P`. -/
theorem coloredJonesRatio_of_eq_mul (D : PD) (o : D.Orientation) (n : ℕ) (hn : 1 ≤ n)
    (P : ℤ[T;T⁻¹])
    (h : coloredJones D o n =
      (∑ j ∈ Finset.range n, T (2 * ((n : ℤ) - 1) - 4 * (j : ℤ))) * P) :
    coloredJonesRatio D o n = toRatFunc P := by
  have hne := toRatFunc_coloredJones_roundCircle_ne_zero roundCircleOrientation n hn
  have hr : coloredJones roundCircle roundCircleOrientation n =
      ∑ j ∈ Finset.range n, T (2 * ((n : ℤ) - 1) - 4 * (j : ℤ)) := by
    rw [coloredJones_of_numCrossings_eq_zero roundCircle roundCircleOrientation rfl n]
    exact pow_one _
  unfold coloredJonesRatio
  rw [h, ← hr, map_mul, mul_div_cancel_left₀ _ hne]

/-- The value `[3] = A ^ 4 + 1 + A ^ (-4)` of the round circle for the colour `3`. -/
theorem sum_range_three :
    (∑ j ∈ Finset.range 3, T (2 * (((3 : ℕ) : ℤ) - 1) - 4 * (j : ℤ)) : ℤ[T;T⁻¹]) =
      T 4 + 1 + T (-4) := by
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  norm_num [T_zero]

/-- The value `[4] = A ^ 6 + A ^ 2 + A ^ (-2) + A ^ (-6)` of the round circle for the colour
`4`. -/
theorem sum_range_four :
    (∑ j ∈ Finset.range 4, T (2 * (((4 : ℕ) : ℤ) - 1) - 4 * (j : ℤ)) : ℤ[T;T⁻¹]) =
      T 6 + T 2 + T (-2) + T (-6) := by
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  norm_num

/-- The right-handed trefoil and the colour `3`: the value is
`q ^ 2 + q ^ 5 - q ^ 7 + q ^ 8 - q ^ 9 - q ^ 10 + q ^ 11` for `q = A ^ (-4)`. -/
theorem coloredJonesRatio_trefoilRight_three :
    coloredJonesRatio Example.trefoilRight Example.trefoilRightOrientation 3 =
      (RatFunc.X : RatFunc ℚ) ^ (-8 : ℤ) + RatFunc.X ^ (-20 : ℤ) - RatFunc.X ^ (-28 : ℤ) +
        RatFunc.X ^ (-32 : ℤ) - RatFunc.X ^ (-36 : ℤ) - RatFunc.X ^ (-40 : ℤ) +
        RatFunc.X ^ (-44 : ℤ) := by
  rw [coloredJonesRatio_of_eq_mul _ _ 3 (by norm_num)
      (T (-8) + T (-20) - T (-28) + T (-32) - T (-36) - T (-40) + T (-44))
      (by rw [sum_range_three]; exact ColoredJonesSanity.coloredJones_trefoilRight_three)]
  simp only [map_add, map_sub, toRatFunc_T]

/-- The left-handed trefoil and the colour `3`: the value of the right-handed trefoil with `q`
and `q⁻¹` exchanged. -/
theorem coloredJonesRatio_trefoilLeft_three :
    coloredJonesRatio Example.trefoilLeft Example.trefoilLeftOrientation 3 =
      (RatFunc.X : RatFunc ℚ) ^ (8 : ℤ) + RatFunc.X ^ (20 : ℤ) - RatFunc.X ^ (28 : ℤ) +
        RatFunc.X ^ (32 : ℤ) - RatFunc.X ^ (36 : ℤ) - RatFunc.X ^ (40 : ℤ) +
        RatFunc.X ^ (44 : ℤ) := by
  rw [coloredJonesRatio_of_eq_mul _ _ 3 (by norm_num)
      (T 8 + T 20 - T 28 + T 32 - T 36 - T 40 + T 44)
      (by rw [sum_range_three]; exact ColoredJonesSanity.coloredJones_trefoilLeft_three)]
  simp only [map_add, map_sub, toRatFunc_T]

/-- The right-handed trefoil and the colour `4`: the value is
`q ^ 3 + q ^ 7 - q ^ 10 + q ^ 11 - q ^ 13 - q ^ 14 + q ^ 15 - q ^ 17 + q ^ 19 + q ^ 20 - q ^ 21`
for `q = A ^ (-4)`. -/
theorem coloredJonesRatio_trefoilRight_four :
    coloredJonesRatio Example.trefoilRight Example.trefoilRightOrientation 4 =
      (RatFunc.X : RatFunc ℚ) ^ (-12 : ℤ) + RatFunc.X ^ (-28 : ℤ) - RatFunc.X ^ (-40 : ℤ) +
        RatFunc.X ^ (-44 : ℤ) - RatFunc.X ^ (-52 : ℤ) - RatFunc.X ^ (-56 : ℤ) +
        RatFunc.X ^ (-60 : ℤ) - RatFunc.X ^ (-68 : ℤ) + RatFunc.X ^ (-76 : ℤ) +
        RatFunc.X ^ (-80 : ℤ) - RatFunc.X ^ (-84 : ℤ) := by
  rw [coloredJonesRatio_of_eq_mul _ _ 4 (by norm_num)
      (T (-12) + T (-28) - T (-40) + T (-44) - T (-52) - T (-56) + T (-60) - T (-68) +
        T (-76) + T (-80) - T (-84))
      (by rw [sum_range_four]; exact ColoredJonesSanity.coloredJones_trefoilRight_four)]
  simp only [map_add, map_sub, toRatFunc_T]

/-- The first Reidemeister move for the colours `3` and `4`: the diagrams of the unknot with one
crossing, of either sign, still have the value `1`, so the powers `A ^ (-(n ^ 2 - 1))` with the
signs `(-1) ^ (n - 1)` are the right correction of the framing for these colours. -/
theorem coloredJonesRatio_kink_three_four :
    coloredJonesRatio Example.kink Example.kinkOrientation 3 = 1 ∧
      coloredJonesRatio Example.kinkNeg Example.kinkNegOrientation 3 = 1 ∧
      coloredJonesRatio Example.kink Example.kinkOrientation 4 = 1 ∧
      coloredJonesRatio Example.kinkNeg Example.kinkNegOrientation 4 = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [coloredJonesRatio_of_eq_mul _ _ 3 (by norm_num) 1
      (by rw [sum_range_three, mul_one]; exact ColoredJonesSanity.coloredJones_kink_three),
      map_one]
  · rw [coloredJonesRatio_of_eq_mul _ _ 3 (by norm_num) 1
      (by rw [sum_range_three, mul_one]; exact ColoredJonesSanity.coloredJones_kinkNeg_three),
      map_one]
  · rw [coloredJonesRatio_of_eq_mul _ _ 4 (by norm_num) 1
      (by rw [sum_range_four, mul_one]; exact ColoredJonesSanity.coloredJones_kink_four),
      map_one]
  · rw [coloredJonesRatio_of_eq_mul _ _ 4 (by norm_num) 1
      (by rw [sum_range_four, mul_one]; exact ColoredJonesSanity.coloredJones_kinkNeg_four),
      map_one]

/-- The figure-eight knot and the colour `3`: the value
`q ^ 6 - q ^ 5 - q ^ 4 + 2 * q ^ 3 - q ^ 2 - q + 3 - q⁻¹ - q ^ (-2) + 2 * q ^ (-3) - q ^ (-4) -
q ^ (-5) + q ^ (-6)`, which does not change when `q` and `q⁻¹` are exchanged. -/
theorem coloredJonesRatio_figureEight_three :
    coloredJonesRatio Example.figureEight Example.figureEightOrientation 3 =
      (RatFunc.X : RatFunc ℚ) ^ (24 : ℤ) - RatFunc.X ^ (20 : ℤ) - RatFunc.X ^ (16 : ℤ) +
        2 * RatFunc.X ^ (12 : ℤ) - RatFunc.X ^ (8 : ℤ) - RatFunc.X ^ (4 : ℤ) + 3 -
        RatFunc.X ^ (-4 : ℤ) - RatFunc.X ^ (-8 : ℤ) + 2 * RatFunc.X ^ (-12 : ℤ) -
        RatFunc.X ^ (-16 : ℤ) - RatFunc.X ^ (-20 : ℤ) + RatFunc.X ^ (-24 : ℤ) := by
  rw [coloredJonesRatio_of_eq_mul _ _ 3 (by norm_num)
      (T 24 - T 20 - T 16 + 2 * T 12 - T 8 - T 4 + 3 - T (-4) - T (-8) + 2 * T (-12) - T (-16) -
          T (-20) + T (-24))
      (by rw [sum_range_three]; exact ColoredJonesSanity.coloredJones_figureEight_three)]
  simp only [map_add, map_sub, map_mul, toRatFunc_T, map_ofNat]

/-- The intervals `{1, …, k}` of natural numbers for `k ≤ 3`. -/
theorem Icc_one_values : Finset.Icc 1 0 = (∅ : Finset ℕ) ∧ Finset.Icc 1 1 = ({1} : Finset ℕ) ∧
    Finset.Icc 1 2 = ({1, 2} : Finset ℕ) ∧ Finset.Icc 1 3 = ({1, 2, 3} : Finset ℕ) := by
  decide

/-- The sum of products of formula (4.2) of Chen and Yang for `n = 2`, as a Laurent polynomial in
`A` with `t ^ (1 / 2) = A ^ 2`: it is `t ^ 2 - t + 1 - t⁻¹ + t ^ (-2)`. -/
theorem figureEight_sum_two :
    (∑ k ∈ Finset.range 2, ∏ i ∈ Finset.Icc 1 k,
      ((T (2 * (((2 : ℕ) : ℤ) - i)) - T (-(2 * (((2 : ℕ) : ℤ) - i)))) *
        (T (2 * (((2 : ℕ) : ℤ) + i)) - T (-(2 * (((2 : ℕ) : ℤ) + i)))) : ℤ[T;T⁻¹])) =
      T 8 - T 4 + 1 - T (-4) + T (-8) := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Icc_one_values.1,
    Icc_one_values.2.1, Finset.prod_empty, Finset.prod_singleton]
  norm_num only [mul_sub, sub_mul, ← T_add, T_zero]
  abel

/-- The sum of products of formula (4.2) of Chen and Yang for `n = 3`, as a Laurent polynomial in
`A` with `t ^ (1 / 2) = A ^ 2`. -/
theorem figureEight_sum_three :
    (∑ k ∈ Finset.range 3, ∏ i ∈ Finset.Icc 1 k,
      ((T (2 * (((3 : ℕ) : ℤ) - i)) - T (-(2 * (((3 : ℕ) : ℤ) - i)))) *
        (T (2 * (((3 : ℕ) : ℤ) + i)) - T (-(2 * (((3 : ℕ) : ℤ) + i)))) : ℤ[T;T⁻¹])) =
      T 24 - T 20 - T 16 + 2 * T 12 - T 8 - T 4 + 3 - T (-4) - T (-8) + 2 * T (-12) - T (-16) -
          T (-20) + T (-24) := by
  have h12 : (1 : ℕ) ∉ ({2} : Finset ℕ) := by decide
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Icc_one_values.1,
    Icc_one_values.2.1, Icc_one_values.2.2.1, Finset.prod_empty, Finset.prod_singleton,
    Finset.prod_insert h12]
  norm_num only [mul_sub, sub_mul, ← T_add, T_zero]
  ring

/-- The sum of products of formula (4.2) of Chen and Yang for `n = 4`, as a Laurent polynomial in
`A` with `t ^ (1 / 2) = A ^ 2`. -/
theorem figureEight_sum_four :
    (∑ k ∈ Finset.range 4, ∏ i ∈ Finset.Icc 1 k,
      ((T (2 * (((4 : ℕ) : ℤ) - i)) - T (-(2 * (((4 : ℕ) : ℤ) - i)))) *
        (T (2 * (((4 : ℕ) : ℤ) + i)) - T (-(2 * (((4 : ℕ) : ℤ) + i)))) : ℤ[T;T⁻¹])) =
      T 48 - T 44 - T 40 + 2 * T 32 - 2 * T 24 + 3 * T 16 - 3 * T 8 + 3 - 3 * T (-8) +
          3 * T (-16) - 2 * T (-24) + 2 * T (-32) - T (-40) - T (-44) + T (-48) := by
  have h12 : (1 : ℕ) ∉ ({2} : Finset ℕ) := by decide
  have h23 : (2 : ℕ) ∉ ({3} : Finset ℕ) := by decide
  have h123 : (1 : ℕ) ∉ ({2, 3} : Finset ℕ) := by decide
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Icc_one_values.1,
    Icc_one_values.2.1, Icc_one_values.2.2.1, Icc_one_values.2.2.2, Finset.prod_empty,
    Finset.prod_singleton, Finset.prod_insert h12, Finset.prod_insert h23, Finset.prod_insert h123]
  norm_num only [mul_sub, sub_mul, ← T_add, T_zero]
  ring

/-- The figure-eight knot and formula (4.2) of Chen and Yang: for the colours `n = 1, 2, 3, 4`
the reduced polynomial is
`∑_{k=0}^{n-1} ∏_{i=1}^{k} (t ^ ((n - i) / 2) - t ^ (-(n - i) / 2)) *
(t ^ ((n + i) / 2) - t ^ (-(n + i) / 2))` with `t ^ (1 / 2) = A ^ 2`. -/
theorem coloredJonesRatio_figureEight_eq_sum (n : ℕ) (hn : n ∈ ({1, 2, 3, 4} : Finset ℕ)) :
    coloredJonesRatio Example.figureEight Example.figureEightOrientation n =
      ∑ k ∈ Finset.range n, ∏ i ∈ Finset.Icc 1 k,
        ((RatFunc.X : RatFunc ℚ) ^ (2 * ((n : ℤ) - i)) - RatFunc.X ^ (-(2 * ((n : ℤ) - i)))) *
          (RatFunc.X ^ (2 * ((n : ℤ) + i)) - RatFunc.X ^ (-(2 * ((n : ℤ) + i)))) := by
  have hT : (∑ k ∈ Finset.range n, ∏ i ∈ Finset.Icc 1 k,
        ((RatFunc.X : RatFunc ℚ) ^ (2 * ((n : ℤ) - i)) - RatFunc.X ^ (-(2 * ((n : ℤ) - i)))) *
          (RatFunc.X ^ (2 * ((n : ℤ) + i)) - RatFunc.X ^ (-(2 * ((n : ℤ) + i))))) =
      toRatFunc (∑ k ∈ Finset.range n, ∏ i ∈ Finset.Icc 1 k,
        ((T (2 * ((n : ℤ) - i)) - T (-(2 * ((n : ℤ) - i)))) *
          (T (2 * ((n : ℤ) + i)) - T (-(2 * ((n : ℤ) + i)))) : ℤ[T;T⁻¹])) := by
    simp only [map_sum, map_prod, map_mul, map_sub, toRatFunc_T]
  have hc : Fintype.card Example.figureEight.Component = 1 := by decide
  rw [hT]
  simp only [Finset.mem_insert, Finset.mem_singleton] at hn
  rcases hn with rfl | rfl | rfl | rfl
  · rw [coloredJonesRatio_one, Finset.sum_range_one, Icc_one_values.1, Finset.prod_empty, map_one]
  · rw [figureEight_sum_two]
    refine coloredJonesRatio_two_of_eq_mul _ _ _ ?_
    have hw : Example.figureEight.writhe Example.figureEightOrientation = 0 := by decide
    have h0 : (0 : ℤ).natAbs = 0 := rfl
    rw [coloredJones_two, hw, hc, KauffmanBracketSanity.kauffmanBracket_figureEight, h0]
    norm_num only [pow_succ, pow_zero, one_mul, mul_add, add_mul, mul_sub,
      sub_mul, neg_mul, mul_neg, ← T_add, mul_one, neg_neg, T_zero, Int.reduceMul, Int.reduceNeg,
      Int.reduceAdd]
    abel
  · rw [figureEight_sum_three]
    exact coloredJonesRatio_of_eq_mul _ _ 3 (by norm_num) _
      (by rw [sum_range_three]; exact ColoredJonesSanity.coloredJones_figureEight_three)
  · rw [figureEight_sum_four]
    exact coloredJonesRatio_of_eq_mul _ _ 4 (by norm_num) _
      (by rw [sum_range_four]; exact ColoredJonesSanity.coloredJones_figureEight_four)

/-! ### The formula of the sources and values at a unit -/

/-- The coloured Jones polynomial of colour `n ≥ 1` with the factor of the writhe `w` written as
a Laurent monomial: for `k` components it is
`(-1) ^ ((n - 1) * w) * A ^ (-(n ^ 2 - 1) * w) * (-1) ^ ((n - 1) * k)` times the bracket of the
diagram with the Chebyshev polynomial `S_{n-1}` on every component. -/
theorem coloredJones_eq_mul_multiBracket (D : PD) (o : D.Orientation) (n : ℕ) (hn : 1 ≤ n) :
    coloredJones D o n = (-1) ^ ((n - 1) * (D.writhe o).natAbs) *
      T (-((n : ℤ) ^ 2 - 1) * D.writhe o) * (-1) ^ ((n - 1) * Fintype.card D.Component) *
      multiBracket D fun _ => Polynomial.Chebyshev.S ℤ[T;T⁻¹] ((n : ℤ) - 1) := by
  have hc : ((n ^ 2 - 1 : ℕ) : ℤ) = (n : ℤ) ^ 2 - 1 := by
    have h1 : 1 ≤ n ^ 2 := Nat.one_le_pow _ _ hn
    push_cast [Nat.cast_sub h1]
    ring
  rw [coloredJones_eq_multiBracket, coe_zpow_writheFactor, hc]

/-- The formula of the definition for a diagram `D` with `k` components and writhe `w`: the
reduced polynomial of colour `n ≥ 1` times `⟨S_{n-1}(O)⟩`, the bracket of the round circle with
the Chebyshev polynomial `S_{n-1}`, is
`(-1) ^ ((n - 1) * (k + 1)) * ((-1) ^ (n - 1) * A ^ (n ^ 2 - 1)) ^ (-w) * ⟨S_{n-1}(D)⟩`, with
`S_{n-1}` on every component of `D`. -/
theorem coloredJonesRatio_mul_multiBracket_roundCircle (D : PD) (o : D.Orientation) (n : ℕ)
    (hn : 1 ≤ n) :
    coloredJonesRatio D o n *
        toRatFunc (multiBracket roundCircle fun _ =>
          Polynomial.Chebyshev.S ℤ[T;T⁻¹] ((n : ℤ) - 1)) =
      toRatFunc ((-1) ^ ((n - 1) * (Fintype.card D.Component + 1)) *
        ((-1) ^ ((n - 1) * (D.writhe o).natAbs) * T (-((n : ℤ) ^ 2 - 1) * D.writhe o)) *
        multiBracket D fun _ => Polynomial.Chebyshev.S ℤ[T;T⁻¹] ((n : ℤ) - 1)) := by
  have hne := toRatFunc_coloredJones_roundCircle_ne_zero roundCircleOrientation n hn
  have hw := writhe_of_numCrossings_eq_zero roundCircle roundCircleOrientation rfl
  have hc : Fintype.card roundCircle.Component = 1 :=
    roundCircle.card_component_of_numCrossings_eq_zero rfl
  have hO := coloredJones_eq_mul_multiBracket roundCircle roundCircleOrientation n hn
  have hDv := coloredJones_eq_mul_multiBracket D o n hn
  have hs : ((-1 : ℤ[T;T⁻¹]) ^ (n - 1)) * (-1) ^ (n - 1) = 1 := by
    rw [← mul_pow]
    norm_num
  rw [hw, hc] at hO
  unfold coloredJonesRatio
  rw [div_mul_eq_mul_div, div_eq_iff hne, ← map_mul, ← map_mul, hO, hDv]
  refine congrArg _ ?_
  rw [Int.natAbs_zero, mul_zero, mul_zero, pow_zero, T_zero, mul_one, one_mul, mul_one]
  linear_combination (-((-1 : ℤ[T;T⁻¹]) ^ ((n - 1) * (D.writhe o).natAbs) *
    T (-((n : ℤ) ^ 2 - 1) * D.writhe o) * (-1) ^ ((n - 1) * Fintype.card D.Component) *
    (multiBracket D fun _ => Polynomial.Chebyshev.S ℤ[T;T⁻¹] ((n : ℤ) - 1)) *
    (multiBracket roundCircle fun _ => Polynomial.Chebyshev.S ℤ[T;T⁻¹] ((n : ℤ) - 1)))) * hs

/-- The formula of the sources for a diagram `D` of a knot with writhe `w`: the reduced polynomial
of colour `n ≥ 1` times `⟨S_{n-1}(O)⟩`, the bracket of the round circle with the Chebyshev
polynomial `S_{n-1}`, is `((-1) ^ (n - 1) * A ^ (n ^ 2 - 1)) ^ (-w) * ⟨S_{n-1}(D)⟩`. -/
theorem coloredJonesRatio_mul_multiBracket_roundCircle_of_knot (D : PD) (o : D.Orientation)
    (hD : Fintype.card D.Component = 1) (n : ℕ) (hn : 1 ≤ n) :
    coloredJonesRatio D o n *
        toRatFunc (multiBracket roundCircle fun _ =>
          Polynomial.Chebyshev.S ℤ[T;T⁻¹] ((n : ℤ) - 1)) =
      toRatFunc ((-1) ^ ((n - 1) * (D.writhe o).natAbs) * T (-((n : ℤ) ^ 2 - 1) * D.writhe o) *
        multiBracket D fun _ => Polynomial.Chebyshev.S ℤ[T;T⁻¹] ((n : ℤ) - 1)) := by
  have hs : ((-1 : ℤ[T;T⁻¹]) ^ ((n - 1) * (1 + 1))) = 1 := by
    rw [mul_comm, pow_mul]
    norm_num
  rw [coloredJonesRatio_mul_multiBracket_roundCircle D o n hn, hD, hs, one_mul]

/-- The bracket of the round circle with the Chebyshev polynomial `S_n` is `(-1) ^ n * [n + 1]`,
with `[n + 1] = A ^ (2 * n) + A ^ (2 * n - 4) + ⋯ + A ^ (-2 * n)`. -/
theorem multiBracket_roundCircle (n : ℕ) :
    multiBracket roundCircle (fun _ => Polynomial.Chebyshev.S ℤ[T;T⁻¹] (n : ℤ)) =
      (-1) ^ n * ∑ k ∈ Finset.range (n + 1), T (2 * (n : ℤ) - 4 * (k : ℤ)) := by
  have hO := coloredJones_eq_mul_multiBracket roundCircle roundCircleOrientation (n + 1)
    (Nat.le_add_left 1 n)
  have hw := writhe_of_numCrossings_eq_zero roundCircle roundCircleOrientation rfl
  have hc : Fintype.card roundCircle.Component = 1 :=
    roundCircle.card_component_of_numCrossings_eq_zero rfl
  have hv := coloredJones_of_numCrossings_eq_zero roundCircle roundCircleOrientation rfl (n + 1)
  have hl : roundCircle.loops = 1 := rfl
  have hs : ((-1 : ℤ[T;T⁻¹]) ^ n) * (-1) ^ n = 1 := by
    rw [← mul_pow]
    norm_num
  rw [hw, hc, hv, hl, pow_one, Int.natAbs_zero, mul_zero, mul_zero, pow_zero, T_zero, one_mul,
    Nat.add_sub_cancel, mul_one] at hO
  have h1 : ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) := by
    push_cast
    ring
  rw [h1] at hO
  rw [hO, one_mul, ← mul_assoc, hs, one_mul]

/-- The factor of the round circle without division:
`(A ^ (2 * n + 2) - A ^ (-2 * n - 2)) * (-A ^ 2 - A ^ (-2))` is
`(-1) ^ (n - 1) * (A ^ 4 - A ^ (-4)) * ⟨S_n(O)⟩`. -/
theorem quantum_mul_loop_eq (n : ℕ) :
    (T (2 * (n : ℤ) + 2) - T (-(2 * (n : ℤ) + 2))) * (-T 2 - T (-2)) =
      (-1 : ℤ[T;T⁻¹]) ^ (n + 1) * (T 4 - T (-4)) *
        multiBracket roundCircle fun _ => Polynomial.Chebyshev.S ℤ[T;T⁻¹] (n : ℤ) := by
  have hs : ((-1 : ℤ[T;T⁻¹]) ^ n) * (-1) ^ n = 1 := by
    rw [← mul_pow]
    norm_num
  have h4 : (T 2 - T (-2) : ℤ[T;T⁻¹]) * (-T 2 - T (-2)) = -(T 4 - T (-4)) := by
    have h1 : (T 2 : ℤ[T;T⁻¹]) * T 2 = T 4 := T_mul_T_of_eq (by norm_num)
    have h2 : (T (-2) : ℤ[T;T⁻¹]) * T (-2) = T (-4) := T_mul_T_of_eq (by norm_num)
    linear_combination (-1 : ℤ[T;T⁻¹]) * h1 + h2
  rw [multiBracket_roundCircle, ← T_sub_mul_sum_T, pow_succ]
  linear_combination (∑ j ∈ Finset.range (n + 1), (T (2 * (n : ℤ) - 4 * (j : ℤ)) : ℤ[T;T⁻¹])) * h4 +
    ((T 4 - T (-4) : ℤ[T;T⁻¹]) *
      ∑ j ∈ Finset.range (n + 1), (T (2 * (n : ℤ) - 4 * (j : ℤ)) : ℤ[T;T⁻¹])) * hs

/-- Display (2) of Futer, Kalfagianni and Purcell for a diagram `D` of a knot with writhe `w`,
with the denominator read at `n + 1` and no division: the reduced polynomial of colour `n + 1` times
`(A ^ (2 * (n + 1)) - A ^ (-2 * (n + 1))) * (-A ^ 2 - A ^ (-2))` is
`((-1) ^ n * A ^ (n ^ 2 + 2 * n)) ^ (-w) * (-1) ^ (n - 1) * (A ^ 4 - A ^ (-4)) * ⟨S_n(D)⟩`.  The
factor `-A ^ 2 - A ^ (-2)`, the bracket of the round circle, passes from the bracket used here
to the one with the value `1` on the unknot. -/
theorem coloredJonesRatio_succ_mul_of_knot (D : PD) (o : D.Orientation)
    (hD : Fintype.card D.Component = 1) (n : ℕ) :
    coloredJonesRatio D o (n + 1) *
        toRatFunc ((T (2 * (n : ℤ) + 2) - T (-(2 * (n : ℤ) + 2))) * (-T 2 - T (-2))) =
      toRatFunc ((-1) ^ (n * (D.writhe o).natAbs) * T (-((n : ℤ) ^ 2 + 2 * n) * D.writhe o) *
        ((-1) ^ (n + 1) * (T 4 - T (-4))) *
        multiBracket D fun _ => Polynomial.Chebyshev.S ℤ[T;T⁻¹] (n : ℤ)) := by
  have h := coloredJonesRatio_mul_multiBracket_roundCircle_of_knot D o hD (n + 1)
    (Nat.le_add_left 1 n)
  have h1 : ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) := by
    push_cast
    ring
  have h2 : -(((n + 1 : ℕ) : ℤ) ^ 2 - 1) * D.writhe o = -((n : ℤ) ^ 2 + 2 * n) * D.writhe o := by
    push_cast
    ring
  rw [h1, h2, Nat.add_sub_cancel] at h
  rw [quantum_mul_loop_eq, map_mul, ← mul_assoc, mul_right_comm, h, ← map_mul]
  refine congrArg _ ?_
  ring

/-- Display (2) of Futer, Kalfagianni and Purcell, as we read and formalise it, with the denominator
`A ^ (2 * n) - A ^ (-2 * n)`, fails in Lean on the round circle for every `n`: it would give the unknot
the value `[n + 1] / [n]` in place of `1`, and for `n = 0` its denominator vanishes. -/
theorem coloredJonesRatio_roundCircle_ne_printed (o : roundCircle.Orientation) (n : ℕ) :
    coloredJonesRatio roundCircle o (n + 1) *
        toRatFunc ((T (2 * (n : ℤ)) - T (-(2 * (n : ℤ)))) * (-T 2 - T (-2))) ≠
      toRatFunc ((-1) ^ (n + 1) * (T 4 - T (-4)) *
        multiBracket roundCircle fun _ => Polynomial.Chebyshev.S ℤ[T;T⁻¹] (n : ℤ)) := by
  rw [coloredJonesRatio_roundCircle o (n + 1) (Nat.le_add_left 1 n), one_mul,
    ← quantum_mul_loop_eq]
  intro h
  have h0 : (-T 2 - T (-2) : ℤ[T;T⁻¹]) ≠ 0 := by
    intro h2
    have h3 := congrArg (fun f : ℤ[T;T⁻¹] => f.coeff 2) h2
    simp at h3
  have h5 := mul_right_cancel₀ h0 (toRatFunc_injective h)
  have h6 := congrArg (fun f : ℤ[T;T⁻¹] => f.coeff (2 * (n : ℤ) + 2)) h5
  have e1 : ¬ (2 * (n : ℤ) = 2 * (n : ℤ) + 2) := by omega
  have e2 : ¬ (-(2 * (n : ℤ)) = 2 * (n : ℤ) + 2) := by omega
  have e3 : ¬ (-(2 * (n : ℤ) + 2) = 2 * (n : ℤ) + 2) := by omega
  simp only [AddMonoidAlgebra.coeff_sub, Finsupp.coe_sub, Pi.sub_apply, coeff_T_eq_ite, e1, e2,
    e3, if_false, if_true] at h6
  norm_num at h6

/-- Values at a unit `a` of a field of characteristic zero: if the coloured Jones expression of
the round circle does not vanish at `a`, the reduced polynomial has at `A = a` the value of the
quotient of the coloured Jones expressions at `a`. -/
theorem eval_coloredJonesRatio {L : Type} [Field L] [CharZero L] (a : Lˣ) (D : PD)
    (o : D.Orientation) (n : ℕ)
    (h : coloredJonesAt a roundCircle roundCircleOrientation n ≠ 0) :
    RatFunc.eval (algebraMap ℚ L) (a : L) (coloredJonesRatio D o n) =
      coloredJonesAt a D o n / coloredJonesAt a roundCircle roundCircleOrientation n := by
  unfold coloredJonesRatio
  rw [eval_toRatFunc_div a _ _ (by rwa [eval₂_coloredJones]), eval₂_coloredJones,
    eval₂_coloredJones]

/-! ### Knots: Laurent polynomials in `q` -/

/-- Property. For a planar diagram of a knot and a colour `n ≥ 1` the reduced coloured Jones
polynomial, a quotient in the field of rational functions of `A`, is a Laurent polynomial in
`q = A ^ (-4)` with integer coefficients: it is the image of a Laurent polynomial in `A` with
integer coefficients in which only the powers `A ^ (4 * k)` occur.  The Hopf link and the empty
diagram above show that this needs a knot. -/
theorem coloredJonesRatio_eq_toRatFunc_of_knot (D : PD) (hD : D.IsPlanar)
    (h1 : D.numComponentsB = 1) (o : D.Orientation) (n : ℕ) (hn : 1 ≤ n) :
    ∃ g : ℤ[T;T⁻¹], coloredJonesRatio D o n = toRatFunc g ∧ ∀ k : ℤ, g.coeff k ≠ 0 → 4 ∣ k :=
  exists_coloredJonesRatio_eq_toRatFunc hD h1 o hn

open scoped Manifold in
/-- The reduced coloured Jones polynomial is an invariant of knots: two diagrams of isotopic knots
of the 3-sphere give the same rational function for every colour, so `J_K(n)` does not depend on
the diagram chosen for `K`. -/
theorem coloredJonesRatio_eq_of_isDiagramOfSphere
    {K K' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hK : K.IsotopicB K') {P P' : PD} {o : P.Orientation} {o' : P'.Orientation}
    (hP : P.IsDiagramOfSphere o K) (hP' : P'.IsDiagramOfSphere o' K') (n : ℕ) :
    coloredJonesRatio P o n = coloredJonesRatio P' o' n := by
  unfold coloredJonesRatio
  rw [coloredJones_eq_of_isDiagramOfSphere hK hP hP' n]

end ColoredJonesRatioSanity

end LinkPoly

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
