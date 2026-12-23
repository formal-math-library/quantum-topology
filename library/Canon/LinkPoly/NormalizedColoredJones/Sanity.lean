/-
Tests of the normalized coloured Jones polynomials.
-/
import Canon.LinkPoly.NormalizedColoredJones
import Canon.LinkPoly.ColoredJonesRatio.Sanity
import Canon.Lemmas.LinkPoly.ChebyshevCable

/-!
# Tests of the normalized coloured Jones polynomial `J_K(V_n')`

* The linear extension: the form `LinkPoly.coloredJonesOfClass` takes the class `V_k` to the
  coloured Jones polynomial of the colour of dimension `k + 1`, and the product `V_1 * V_1` to
  the sum of the values on `V_2` and `V_0`.
* The formula `J_K(V_n') = J_K(V_n) / [n + 1]`, with `[n + 1]` in closed form for `v = A ^ (-2)`,
  and the link with `LinkPoly.coloredJonesRatio`.
* Values: `1` on the round circle for every `n`, and on every diagram for `n = 0`; the Jones
  polynomial `q + q ^ 3 - q ^ 4` of the right-handed trefoil for `n = 1`; the values of the
  literature on the trefoil and the figure-eight knot for `n = 2`; the value `1` on the diagrams
  of the unknot with one crossing.
* What fails: without the division the round circle has the value `A ^ 2 + A ^ (-2)`; the
  trefoil does not have the value of the unknot.
-/

namespace LinkPoly

namespace NormalizedColoredJonesSanity

open Diagram Polynomial

/-! ### The linear extension of the coloured Jones invariant -/

/-- The `k`-th vector of the basis of the representation ring is the class `V_k`, the Chebyshev
polynomial `S_k`. -/
theorem repClassBasis_apply (k : ℕ) : repClassBasis k = Chebyshev.S (RatFunc ℚ) (k : ℤ) :=
  Polynomial.Sequence.basis_eq_self _ _ k

/-- On the class `V_k` the linear form is the coloured Jones polynomial of the colour of
dimension `k + 1`. -/
theorem coloredJonesOfClass_chebyshevS (D : PD) (o : D.Orientation) (k : ℕ) :
    coloredJonesOfClass D o (Chebyshev.S (RatFunc ℚ) (k : ℤ)) =
      toRatFunc (coloredJones D o (k + 1)) := by
  rw [← repClassBasis_apply, coloredJonesOfClass, Module.Basis.constr_basis]

/-- The classes `V_0 = 1` and `V_1 = X` of the trivial and of the two-dimensional
representation. -/
theorem coloredJonesOfClass_one_X (D : PD) (o : D.Orientation) :
    coloredJonesOfClass D o 1 = toRatFunc (coloredJones D o 1) ∧
      coloredJonesOfClass D o X = toRatFunc (coloredJones D o 2) := by
  have h0 := coloredJonesOfClass_chebyshevS D o 0
  have h1 := coloredJonesOfClass_chebyshevS D o 1
  rw [Nat.cast_zero, Chebyshev.S_zero] at h0
  rw [Nat.cast_one, Chebyshev.S_one] at h1
  exact ⟨h0, h1⟩

/-- The extension follows the tensor product: `V_1 ⊗ V_1 ≅ V_2 ⊕ V_0`, so the value on the
square of `V_1 = X` is the sum of the coloured Jones polynomials of the colours of dimensions
`3` and `1`; it is not the polynomial of one colour. -/
theorem coloredJonesOfClass_X_sq (D : PD) (o : D.Orientation) :
    coloredJonesOfClass D o (X ^ 2) =
      toRatFunc (coloredJones D o 3) + toRatFunc (coloredJones D o 1) := by
  have h0 := coloredJonesOfClass_chebyshevS D o 0
  have h2 := coloredJonesOfClass_chebyshevS D o 2
  rw [Nat.cast_zero, Chebyshev.S_zero] at h0
  rw [Nat.cast_ofNat, Chebyshev.S_two] at h2
  rw [← h2, ← h0, ← map_add, sub_add_cancel]

/-! ### The quantum integer and the formula `J_K(V_n') = J_K(V_n) / [n + 1]` -/

/-- In a field, the quantum integers of a unit `v` satisfy
`[k + 2] = v [k + 1] + v ^ (-k - 1)`. -/
theorem sum_succ {K : Type*} [Field K] (v : Kˣ) (k : ℕ) :
    ∑ j ∈ Finset.range (k + 1 + 1), (v : K) ^ (((k + 1 : ℕ) : ℤ) - 2 * j) =
      v * ∑ j ∈ Finset.range (k + 1), (v : K) ^ ((k : ℤ) - 2 * j) + (v : K) ^ (-((k : ℤ) + 1)) := by
  rw [Finset.sum_range_succ, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [← zpow_one_add₀ v.ne_zero]
    congr 1
    push_cast
    ring
  · congr 1
    push_cast
    ring

/-- The quantum integer of a unit `v` of a field in closed form,
`(v - v⁻¹) [k + 1] = v ^ (k + 1) - v ^ (-k - 1)`. -/
theorem sub_inv_mul_sum {K : Type*} [Field K] (v : Kˣ) (k : ℕ) :
    ((v : K) - (v : K)⁻¹) * ∑ j ∈ Finset.range (k + 1), (v : K) ^ ((k : ℤ) - 2 * j) =
      (v : K) ^ ((k : ℤ) + 1) - (v : K) ^ (-((k : ℤ) + 1)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_succ, mul_add, mul_left_comm, ih]
    have hv : (v : K) ≠ 0 := v.ne_zero
    have e1 : (v : K) ^ (((k + 1 : ℕ) : ℤ) + 1) = (v : K) ^ ((k : ℤ) + 1) * v := by
      rw [← zpow_add_one₀ hv]
      congr 1
    have e2 : (v : K) ^ (-(((k + 1 : ℕ) : ℤ) + 1)) =
        ((v : K) ^ ((k : ℤ) + 1))⁻¹ * (v : K)⁻¹ := by
      rw [← zpow_neg, ← zpow_neg_one, ← zpow_add₀ hv]
      congr 1
    rw [e1, e2, zpow_neg]
    ring

/-- The divisor of the definition is the quantum integer `[n + 1]` for `v = A ^ (-2)`:
`(v - v⁻¹) [n + 1] = v ^ (n + 1) - v ^ (-n - 1)`. -/
theorem sub_mul_sum_X_zpow (n : ℕ) :
    ((RatFunc.X : RatFunc ℚ) ^ (-2 : ℤ) - ((RatFunc.X : RatFunc ℚ) ^ (-2 : ℤ))⁻¹) *
        ∑ j ∈ Finset.range (n + 1), (RatFunc.X : RatFunc ℚ) ^ (4 * (j : ℤ) - 2 * n) =
      ((RatFunc.X : RatFunc ℚ) ^ (-2 : ℤ)) ^ ((n : ℤ) + 1) -
        ((RatFunc.X : RatFunc ℚ) ^ (-2 : ℤ)) ^ (-((n : ℤ) + 1)) := by
  have h := sub_inv_mul_sum (Units.mk0 ((RatFunc.X : RatFunc ℚ) ^ (-2 : ℤ))
    (zpow_ne_zero _ RatFunc.X_ne_zero)) n
  rw [Units.val_mk0] at h
  rw [← h]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← zpow_mul]
  congr 1
  ring

/-- The first quantum integers: `[1] = 1` and `[2] = A ^ (-2) + A ^ 2`. -/
theorem sum_X_zpow_zero_one :
    ∑ j ∈ Finset.range (0 + 1), (RatFunc.X : RatFunc ℚ) ^ (4 * (j : ℤ) - 2 * (0 : ℕ)) = 1 ∧
      ∑ j ∈ Finset.range (1 + 1), (RatFunc.X : RatFunc ℚ) ^ (4 * (j : ℤ) - 2 * (1 : ℕ)) =
        RatFunc.X ^ (-2 : ℤ) + RatFunc.X ^ (2 : ℤ) := by
  constructor
  · simp
  · rw [Finset.sum_range_succ, Finset.sum_range_one]
    norm_num

/-- The formula of the source: `J_K(V_n') = J_K(V_n) / [n + 1]`, the coloured Jones polynomial
of the colour of dimension `n + 1` divided by the quantum integer. -/
theorem normalizedColoredJones_eq_div (D : PD) (o : D.Orientation) (n : ℕ) :
    normalizedColoredJones D o n =
      toRatFunc (coloredJones D o (n + 1)) /
        ∑ j ∈ Finset.range (n + 1), (RatFunc.X : RatFunc ℚ) ^ (4 * (j : ℤ) - 2 * n) := by
  unfold normalizedColoredJones
  rw [← smul_eq_C_mul, map_smul, coloredJonesOfClass_chebyshevS, smul_eq_mul, div_eq_inv_mul]

/-- The quantum integer `[n + 1]` is the value `J_O(V_n)` of the coloured Jones polynomial on
the round circle. -/
theorem toRatFunc_coloredJones_roundCircle (o : roundCircle.Orientation) (n : ℕ) :
    toRatFunc (coloredJones roundCircle o (n + 1)) =
      ∑ j ∈ Finset.range (n + 1), (RatFunc.X : RatFunc ℚ) ^ (4 * (j : ℤ) - 2 * n) := by
  rw [coloredJones_of_numCrossings_eq_zero roundCircle o rfl (n + 1)]
  have h : roundCircle.loops = 1 := rfl
  rw [h, pow_one, map_sum, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' := Finset.mem_range.1 hj
  rw [toRatFunc_T]
  congr 1
  rw [Nat.add_sub_cancel, Nat.cast_sub (by omega)]
  push_cast
  ring

/-- The normalized coloured Jones polynomial `J_K(V_n')` is the reduced coloured Jones
polynomial `LinkPoly.coloredJonesRatio` of the colour of dimension `n + 1`: the quotient of
`J_K(V_n)` by its value on the round circle. -/
theorem normalizedColoredJones_eq_coloredJonesRatio (D : PD) (o : D.Orientation) (n : ℕ) :
    normalizedColoredJones D o n = coloredJonesRatio D o (n + 1) := by
  rw [normalizedColoredJones_eq_div, coloredJonesRatio, toRatFunc_coloredJones_roundCircle]

/-! ### Values -/

/-- The unknot gets `1`: the round circle has the value `1` for every `n`, whichever way it is
oriented. -/
theorem normalizedColoredJones_roundCircle (o : roundCircle.Orientation) (n : ℕ) :
    normalizedColoredJones roundCircle o n = 1 := by
  rw [normalizedColoredJones_eq_coloredJonesRatio]
  exact ColoredJonesRatioSanity.coloredJonesRatio_roundCircle o (n + 1) (Nat.succ_pos n)

/-- The trivial representation `V_0' = V_0` gives the value `1` on every oriented diagram. -/
theorem normalizedColoredJones_zero (D : PD) (o : D.Orientation) :
    normalizedColoredJones D o 0 = 1 := by
  rw [normalizedColoredJones_eq_coloredJonesRatio]
  exact ColoredJonesRatioSanity.coloredJonesRatio_one D o

/-- The right-handed trefoil and `V_1'`: the Jones polynomial `q + q ^ 3 - q ^ 4` for
`q = v ^ 2 = A ^ (-4)`. -/
theorem normalizedColoredJones_trefoilRight (o : Example.trefoilRight.Orientation) :
    normalizedColoredJones Example.trefoilRight o 1 =
      (RatFunc.X : RatFunc ℚ) ^ (-4 : ℤ) + RatFunc.X ^ (-12 : ℤ) - RatFunc.X ^ (-16 : ℤ) := by
  rw [normalizedColoredJones_eq_coloredJonesRatio]
  exact ColoredJonesRatioSanity.coloredJonesRatio_trefoilRight o

/-- The right-handed trefoil and `V_2'`: the value
`q ^ 2 + q ^ 5 - q ^ 7 + q ^ 8 - q ^ 9 - q ^ 10 + q ^ 11` for `q = A ^ (-4)`. -/
theorem normalizedColoredJones_trefoilRight_two :
    normalizedColoredJones Example.trefoilRight Example.trefoilRightOrientation 2 =
      (RatFunc.X : RatFunc ℚ) ^ (-8 : ℤ) + RatFunc.X ^ (-20 : ℤ) - RatFunc.X ^ (-28 : ℤ) +
        RatFunc.X ^ (-32 : ℤ) - RatFunc.X ^ (-36 : ℤ) - RatFunc.X ^ (-40 : ℤ) +
        RatFunc.X ^ (-44 : ℤ) := by
  rw [normalizedColoredJones_eq_coloredJonesRatio]
  exact ColoredJonesRatioSanity.coloredJonesRatio_trefoilRight_three

/-- The figure-eight knot and `V_2'`: the value
`q ^ 6 - q ^ 5 - q ^ 4 + 2 * q ^ 3 - q ^ 2 - q + 3 - q⁻¹ - q ^ (-2) + 2 * q ^ (-3) - q ^ (-4) -
q ^ (-5) + q ^ (-6)`. -/
theorem normalizedColoredJones_figureEight_two :
    normalizedColoredJones Example.figureEight Example.figureEightOrientation 2 =
      (RatFunc.X : RatFunc ℚ) ^ (24 : ℤ) - RatFunc.X ^ (20 : ℤ) - RatFunc.X ^ (16 : ℤ) +
        2 * RatFunc.X ^ (12 : ℤ) - RatFunc.X ^ (8 : ℤ) - RatFunc.X ^ (4 : ℤ) + 3 -
        RatFunc.X ^ (-4 : ℤ) - RatFunc.X ^ (-8 : ℤ) + 2 * RatFunc.X ^ (-12 : ℤ) -
        RatFunc.X ^ (-16 : ℤ) - RatFunc.X ^ (-20 : ℤ) + RatFunc.X ^ (-24 : ℤ) := by
  rw [normalizedColoredJones_eq_coloredJonesRatio]
  exact ColoredJonesRatioSanity.coloredJonesRatio_figureEight_three

/-- The framing `0`: the diagrams of the unknot with one crossing, of either sign, have the
value `1` for `V_2'` and `V_3'`, like the round circle, although their writhes are `1` and
`-1`. -/
theorem normalizedColoredJones_kink :
    normalizedColoredJones Example.kink Example.kinkOrientation 2 = 1 ∧
      normalizedColoredJones Example.kinkNeg Example.kinkNegOrientation 2 = 1 ∧
      normalizedColoredJones Example.kink Example.kinkOrientation 3 = 1 ∧
      normalizedColoredJones Example.kinkNeg Example.kinkNegOrientation 3 = 1 := by
  simp only [normalizedColoredJones_eq_coloredJonesRatio]
  exact ColoredJonesRatioSanity.coloredJonesRatio_kink_three_four

/-! ### What fails -/

/-- Without the division the unknot does not get `1`: on the class `V_1` itself the round
circle has the value `[2] = A ^ (-2) + A ^ 2`, which is not `1`. -/
theorem coloredJonesOfClass_roundCircle_X (o : roundCircle.Orientation) :
    coloredJonesOfClass roundCircle o X = RatFunc.X ^ (-2 : ℤ) + RatFunc.X ^ (2 : ℤ) ∧
      coloredJonesOfClass roundCircle o X ≠ 1 := by
  have h : coloredJonesOfClass roundCircle o X =
      RatFunc.X ^ (-2 : ℤ) + RatFunc.X ^ (2 : ℤ) := by
    rw [(coloredJonesOfClass_one_X roundCircle o).2, toRatFunc_coloredJones_roundCircle o 1,
      sum_X_zpow_zero_one.2]
  refine ⟨h, fun h1 => ?_⟩
  have h2 : toRatFunc (LaurentPolynomial.T (-2) + LaurentPolynomial.T 2) =
      toRatFunc (LaurentPolynomial.T 0) := by
    rw [map_add, toRatFunc_T, toRatFunc_T, toRatFunc_T, zpow_zero, ← h, h1]
  have h3 := coeff_eq_of_toRatFunc_eq h2 2
  simp only [AddMonoidAlgebra.coeff_add, LaurentPolynomial.T_apply, Finsupp.coe_add,
    Pi.add_apply] at h3
  norm_num at h3

/-- The right-handed trefoil does not have the value of the unknot. -/
theorem normalizedColoredJones_trefoilRight_ne (o : Example.trefoilRight.Orientation) :
    normalizedColoredJones Example.trefoilRight o 1 ≠ 1 := by
  rw [normalizedColoredJones_eq_coloredJonesRatio]
  exact (ColoredJonesRatioSanity.coloredJonesRatio_trefoilRight_ne o
    Example.trefoilLeftOrientation).1

end NormalizedColoredJonesSanity

end LinkPoly
