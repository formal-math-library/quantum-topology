/-
Tests of the reduced coloured Jones polynomial computed from a diagram by cabling.
-/
import Canon.LinkPoly.ReducedColoredJones
import Canon.LinkPoly.ColoredJonesRatio
import Canon.LinkPoly.ColoredJonesRatio.Sanity
import Canon.LinkPoly.KauffmanBracket.Sanity
import Canon.LinkPoly.Jones.Sanity
import Canon.ColoredJones.Reduced
import Canon.ColoredJones.Reduced.Sanity
import Canon.Lemmas.Diagram.CircleCard
import Canon.Lemmas.LinkPoly.ChebyshevCable
import Canon.Lemmas.LinkPoly.CableBracket
import Canon.Lemmas.LinkPoly.Iso
import Canon.Lemmas.Diagram.Cable
import Canon.Lemmas.Diagram.FramedOfPresents

/-!
# Tests of the reduced coloured Jones polynomial from a diagram

* The bracket with the value `1` on the unknot: the round circle, the empty diagram, `k + 1`
  circles, the two trefoils; it is the state-sum bracket divided by the value of a circle.
* The bracket of the Chebyshev combination of cables for `n = 0, 1, 2`: the empty diagram, the
  diagram itself, and the `2`-cable minus the empty diagram.
* The normalisation: the value `1` for `n = 0` on every diagram, and the value `1` on the round
  circle for every `n`.
* The correction of the framing: the value `1` for every `n` on the two diagrams of the unknot
  with one crossing.
* Knots: the value is `LinkPoly.coloredJonesRatio` of colour `n + 1`; for `n = 1` it is
  Kauffman's formula `(-A ^ 3) ^ (-w) * ⟨D⟩` for the Jones polynomial; the values of the
  literature on the trefoils and on the figure-eight knot; the right-handed trefoil is told from
  its mirror image and from the unknot; diagrams of isotopic knots give the same value.
* Knots of `ℝ³`: for `n = 1` the value on a diagram of `K` is the reduced coloured Jones
  polynomial `ColoredJones.reduced K 2`, defined from braids, with `A⁻¹` for `q ^ (1 / 4)`.
* Links: on two disjoint circles and `n = 2` the value is not that of the colouring of each
  component by `S_2`.
-/

namespace LinkPoly

namespace ReducedColoredJonesSanity

open Diagram LaurentPolynomial Polynomial

/-! ### The bracket with the value `1` on the unknot -/

/-- The state-sum bracket is the value `-A ^ 2 - A ^ (-2)` of a circle times the bracket with the
value `1` on the unknot. -/
theorem toRatFunc_kauffmanBracket_eq (D : PD) :
    toRatFunc (kauffmanBracket D) =
      (-RatFunc.X ^ 2 - RatFunc.X ^ (-2 : ℤ)) * unitBracket D := by
  unfold unitBracket
  rw [mul_div_cancel₀ _ neg_X_sq_sub_X_zpow_ne_zero]

/-- The value of a circle, read as a rational function. -/
theorem toRatFunc_loop :
    toRatFunc (-T 2 - T (-2)) = -(RatFunc.X : RatFunc ℚ) ^ 2 - RatFunc.X ^ (-2 : ℤ) := by
  rw [map_sub, map_neg, toRatFunc_T, toRatFunc_T, zpow_ofNat]

/-- If the state-sum bracket of a diagram is the value of a circle times `P`, the bracket with the
value `1` on the unknot is `P`. -/
theorem unitBracket_of_eq_mul (D : PD) (P : ℤ[T;T⁻¹])
    (h : kauffmanBracket D = (-T 2 - T (-2)) * P) : unitBracket D = toRatFunc P := by
  unfold unitBracket
  rw [h, map_mul, toRatFunc_loop, mul_div_cancel_left₀ _ neg_X_sq_sub_X_zpow_ne_zero]

/-- The diagram of the unknot without crossings has the bracket `1`. -/
theorem unitBracket_roundCircle : unitBracket roundCircle = 1 := by
  rw [unitBracket_of_eq_mul roundCircle 1
    (by rw [mul_one]; exact KauffmanBracketSanity.kauffmanBracket_unknot), map_one]

/-- The empty diagram has the bracket `1 / (-A ^ 2 - A ^ (-2))`. -/
theorem unitBracket_empty :
    unitBracket Example.empty = 1 / (-(RatFunc.X : RatFunc ℚ) ^ 2 - RatFunc.X ^ (-2 : ℤ)) := by
  unfold unitBracket
  rw [KauffmanBracketSanity.kauffmanBracket_empty, map_one]

/-- The diagram of `k + 1` disjoint circles has the bracket `(-A ^ 2 - A ^ (-2)) ^ k`. -/
theorem unitBracket_unlink (k : ℕ) :
    unitBracket (Example.unlink (k + 1)) =
      (-(RatFunc.X : RatFunc ℚ) ^ 2 - RatFunc.X ^ (-2 : ℤ)) ^ k := by
  rw [unitBracket_of_eq_mul _ ((-T 2 - T (-2)) ^ k)
    (by rw [KauffmanBracketSanity.kauffmanBracket_unlink, pow_succ']), map_pow, toRatFunc_loop]

/-- The two trefoils: the right-handed one has the bracket `A ^ (-7) - A ^ (-3) - A ^ 5`, the
left-handed one `A ^ 7 - A ^ 3 - A ^ (-5)`. -/
theorem unitBracket_trefoil :
    unitBracket Example.trefoilRight =
        (RatFunc.X : RatFunc ℚ) ^ (-7 : ℤ) - RatFunc.X ^ (-3 : ℤ) - RatFunc.X ^ (5 : ℤ) ∧
      unitBracket Example.trefoilLeft =
        (RatFunc.X : RatFunc ℚ) ^ (7 : ℤ) - RatFunc.X ^ (3 : ℤ) - RatFunc.X ^ (-5 : ℤ) := by
  constructor
  · rw [unitBracket_of_eq_mul _ _ KauffmanBracketSanity.kauffmanBracket_trefoilRight, map_sub,
      map_sub, toRatFunc_T, toRatFunc_T, toRatFunc_T]
  · rw [unitBracket_of_eq_mul _ _ KauffmanBracketSanity.kauffmanBracket_trefoilLeft, map_sub,
      map_sub, toRatFunc_T, toRatFunc_T, toRatFunc_T]

/-! ### The bracket of the Chebyshev combination of cables -/

/-- The bracket of the cable with no copies is that of the empty diagram. -/
theorem unitBracket_cable_zero (D : PD) :
    unitBracket (D.cable fun _ => 0) =
      1 / (-(RatFunc.X : RatFunc ℚ) ^ 2 - RatFunc.X ^ (-2 : ℤ)) := by
  unfold unitBracket kauffmanBracket
  rw [bracketAt_cable_zero, map_one]

/-- The bracket of the cable with one copy is that of the diagram. -/
theorem unitBracket_cable_one (D : PD) : unitBracket (D.cable fun _ => 1) = unitBracket D := by
  obtain ⟨e, r, h⟩ := (PD.iso_iff _ _).1 D.cable_one_iso
  unfold unitBracket kauffmanBracket
  rw [bracketAt_eq_of_isIsoVia _ h]

/-- For `n = 0` the combination is the empty diagram: `S_0 = 1`. -/
theorem chebyshevBracket_zero (D : PD) :
    chebyshevBracket D 0 = 1 / (-(RatFunc.X : RatFunc ℚ) ^ 2 - RatFunc.X ^ (-2 : ℤ)) := by
  unfold chebyshevBracket
  rw [Finset.sum_range_one, unitBracket_cable_zero]
  simp

/-- For `n = 1` the combination is the diagram itself: `S_1 = x`. -/
theorem chebyshevBracket_one (D : PD) : chebyshevBracket D 1 = unitBracket D := by
  unfold chebyshevBracket
  rw [Finset.sum_range_succ, Finset.sum_range_one, unitBracket_cable_one]
  simp

/-- For `n = 2` the combination is the `2`-cable minus the empty diagram: `S_2 = x ^ 2 - 1`. -/
theorem chebyshevBracket_two (D : PD) :
    chebyshevBracket D 2 = unitBracket (D.cable fun _ => 2) -
      1 / (-(RatFunc.X : RatFunc ℚ) ^ 2 - RatFunc.X ^ (-2 : ℤ)) := by
  unfold chebyshevBracket
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, unitBracket_cable_zero]
  simp [Chebyshev.S_two, coeff_one]
  ring

/-! ### The normalisation -/

/-- For `n = 0`, the colour `1`, the value is `1` on every oriented diagram. -/
theorem reducedColoredJones_zero (D : PD) (o : D.Orientation) : reducedColoredJones D o 0 = 1 := by
  have key := quantumFactor_mul_toRatFunc_eval_chebyshevS 0
  simp only [Nat.cast_zero, Chebyshev.S_zero, eval_one, map_one] at key
  have h1 : ((-1 : RatFunc ℚ) ^ 0 * RatFunc.X ^ (0 ^ 2 + 2 * 0)) ^ (-D.writhe o) = 1 := by
    norm_num
  unfold reducedColoredJones
  rw [chebyshevBracket_zero, h1, one_mul]
  exact key

/-- The normalisation: the diagram of the unknot without crossings has the value `1` for every
`n`, whichever way it is oriented. -/
theorem reducedColoredJones_roundCircle (o : roundCircle.Orientation) (n : ℕ) :
    reducedColoredJones roundCircle o n = 1 := by
  have hw := writhe_of_numCrossings_eq_zero roundCircle o rfl
  have key := quantumFactor_mul_sum_of_numCrossings_eq_zero roundCircle rfl (by decide) n
  unfold reducedColoredJones chebyshevBracket unitBracket
  rw [hw, neg_zero, zpow_zero, one_mul, key]

/-- The correction of the framing: the diagrams of the unknot with one positive and with one
negative crossing have the value `1` for every `n`, like the round circle. -/
theorem reducedColoredJones_kinkCode (n : ℕ) :
    reducedColoredJones (Example.kinkCode true) (Example.kinkCodeOrientation true) n = 1 ∧
      reducedColoredJones (Example.kinkCode false) (Example.kinkCodeOrientation false) n = 1 := by
  obtain ⟨ht, hf⟩ := quantumFactor_mul_sum_kinkCode n
  have hx : (-1 : RatFunc ℚ) ^ n * RatFunc.X ^ (n ^ 2 + 2 * n) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ RatFunc.X_ne_zero)
  constructor
  · unfold reducedColoredJones chebyshevBracket unitBracket
    rw [Example.writhe_kinkCode.1, mul_assoc, mul_assoc,
      ← mul_assoc ((-1 : RatFunc ℚ) ^ ((n : ℤ) - 1)), ht, zpow_neg, zpow_one,
      inv_mul_cancel₀ hx]
  · unfold reducedColoredJones chebyshevBracket unitBracket
    rw [Example.writhe_kinkCode.2, neg_neg, zpow_one, mul_assoc, mul_assoc,
      ← mul_assoc ((-1 : RatFunc ℚ) ^ ((n : ℤ) - 1)), hf, zpow_neg, zpow_natCast]
    have hs : ((-1 : RatFunc ℚ) ^ n) * (-1) ^ n = 1 := by
      rw [← mul_pow]
      norm_num
    have hX : (RatFunc.X : RatFunc ℚ) ^ (n ^ 2 + 2 * n) ≠ 0 := pow_ne_zero _ RatFunc.X_ne_zero
    field_simp
    rw [sq]
    exact hs

/-! ### Knots: the reduced coloured Jones polynomial of the library -/

/-- `(-1) ^ (n - 1)`, with an integer exponent, is `(-1) ^ (n + 1)`. -/
theorem neg_one_zpow_sub_one (n : ℕ) : (-1 : RatFunc ℚ) ^ ((n : ℤ) - 1) = (-1) ^ (n + 1) := by
  have e : ((n + 1 : ℕ) : ℤ) = ((n : ℤ) - 1) + 2 := by
    push_cast
    ring
  rw [← zpow_natCast (-1 : RatFunc ℚ) (n + 1), e, zpow_add₀ (by norm_num)]
  norm_num

/-- The factor of the writhe `w` as a sign times a power of `A`:
`((-1) ^ n * A ^ (n ^ 2 + 2 * n)) ^ (-w) = (-1) ^ (n * |w|) * A ^ (-(n ^ 2 + 2 * n) * w)`. -/
theorem writheFactor_eq (n : ℕ) (w : ℤ) :
    ((-1 : RatFunc ℚ) ^ n * RatFunc.X ^ (n ^ 2 + 2 * n)) ^ (-w) =
      (-1) ^ (n * w.natAbs) * RatFunc.X ^ (-((n : ℤ) ^ 2 + 2 * n) * w) := by
  rw [mul_zpow, ← zpow_natCast (RatFunc.X : RatFunc ℚ), ← zpow_mul]
  congr 1
  · rcases Int.natAbs_eq w with h | h
    · rw [h, zpow_neg, zpow_natCast, ← pow_mul, ← inv_pow, inv_neg_one, Int.natAbs_natCast]
    · rw [h, neg_neg, zpow_natCast, ← pow_mul, Int.natAbs_neg, Int.natAbs_natCast]
  · congr 1
    push_cast
    ring

/-- The link with the reduced coloured Jones polynomial `LinkPoly.coloredJonesRatio`, the
quotient of the coloured Jones polynomial by its value on the round circle: for a diagram with
one component, a diagram of a knot, the value for `n` is that quotient for the colour `n + 1`. -/
theorem reducedColoredJones_eq_coloredJonesRatio (D : PD) (o : D.Orientation)
    (hD : Fintype.card D.Component = 1) (n : ℕ) :
    reducedColoredJones D o n = coloredJonesRatio D o (n + 1) := by
  have h := ColoredJonesRatioSanity.coloredJonesRatio_succ_mul_of_knot D o hD n
  have e : (RatFunc.X : RatFunc ℚ) ^ (2 * (n : ℤ) + 2) = RatFunc.X ^ (2 * n + 2) := by
    rw [← zpow_natCast]
    congr 1
  have e2 : (RatFunc.X : RatFunc ℚ) ^ (2 : ℤ) = RatFunc.X ^ 2 := zpow_ofNat _ _
  have e4 : (RatFunc.X : RatFunc ℚ) ^ (4 : ℤ) = RatFunc.X ^ 4 := zpow_ofNat _ _
  simp only [map_mul, map_sub, map_neg, map_pow, map_one, toRatFunc_T, e, e2, e4] at h
  have hd1 := X_pow_sub_X_zpow_ne_zero n
  have hd2 := neg_X_sq_sub_X_zpow_ne_zero
  unfold reducedColoredJones chebyshevBracket unitBracket
  rw [sum_range_coeff_chebyshevS_mul_toRatFunc_div D hD n, writheFactor_eq, neg_one_zpow_sub_one]
  generalize (RatFunc.X : RatFunc ℚ) ^ (2 * n + 2) - RatFunc.X ^ (-(2 * (n : ℤ) + 2)) = c
    at h hd1 ⊢
  generalize -(RatFunc.X : RatFunc ℚ) ^ 2 - RatFunc.X ^ (-2 : ℤ) = b at h hd2 ⊢
  generalize (RatFunc.X : RatFunc ℚ) ^ 4 - RatFunc.X ^ (-4 : ℤ) = a at h ⊢
  generalize (RatFunc.X : RatFunc ℚ) ^ (-((n : ℤ) ^ 2 + 2 * n) * D.writhe o) = x at h ⊢
  generalize toRatFunc (multiBracket D fun _ => Chebyshev.S ℤ[T;T⁻¹] (n : ℤ)) = M at h ⊢
  field_simp
  linear_combination -h

/-- For `n = 1`, the colour `2`, the value is Kauffman's formula for the Jones polynomial:
`(-A ^ 3) ^ (-w) * ⟨D⟩` with the bracket that is `1` on the unknot, on every oriented diagram. -/
theorem reducedColoredJones_one (D : PD) (o : D.Orientation) :
    reducedColoredJones D o 1 =
      (-(RatFunc.X : RatFunc ℚ) ^ 3) ^ (-D.writhe o) * unitBracket D := by
  have h := X_pow_sub_X_zpow_ne_zero 1
  have e1 : ((-1 : RatFunc ℚ) ^ 1 * RatFunc.X ^ (1 ^ 2 + 2 * 1)) = -RatFunc.X ^ 3 := by
    norm_num
  have e2 : (-1 : RatFunc ℚ) ^ (((1 : ℕ) : ℤ) - 1) = 1 := by norm_num
  have e3 : ((RatFunc.X : RatFunc ℚ) ^ 4 - RatFunc.X ^ (-4 : ℤ)) /
      (RatFunc.X ^ (2 * 1 + 2) - RatFunc.X ^ (-(2 * ((1 : ℕ) : ℤ) + 2))) = 1 := by
    have e : (RatFunc.X : RatFunc ℚ) ^ 4 - RatFunc.X ^ (-4 : ℤ) =
        RatFunc.X ^ (2 * 1 + 2) - RatFunc.X ^ (-(2 * ((1 : ℕ) : ℤ) + 2)) := by
      norm_num
    rw [e, div_self h]
  unfold reducedColoredJones
  rw [chebyshevBracket_one, e1, e2, e3, mul_one, mul_one]

/-- The right-handed trefoil: for `n = 1` the value is the Jones polynomial `q + q ^ 3 - q ^ 4`,
for `n = 2` it is `q ^ 2 + q ^ 5 - q ^ 7 + q ^ 8 - q ^ 9 - q ^ 10 + q ^ 11`, with
`q = A ^ (-4)`. -/
theorem reducedColoredJones_trefoilRight :
    reducedColoredJones Example.trefoilRight Example.trefoilRightOrientation 1 =
        (RatFunc.X : RatFunc ℚ) ^ (-4 : ℤ) + RatFunc.X ^ (-12 : ℤ) - RatFunc.X ^ (-16 : ℤ) ∧
      reducedColoredJones Example.trefoilRight Example.trefoilRightOrientation 2 =
        (RatFunc.X : RatFunc ℚ) ^ (-8 : ℤ) + RatFunc.X ^ (-20 : ℤ) - RatFunc.X ^ (-28 : ℤ) +
          RatFunc.X ^ (-32 : ℤ) - RatFunc.X ^ (-36 : ℤ) - RatFunc.X ^ (-40 : ℤ) +
          RatFunc.X ^ (-44 : ℤ) := by
  have hc : Fintype.card Example.trefoilRight.Component = 1 := by decide
  constructor
  · rw [reducedColoredJones_eq_coloredJonesRatio _ _ hc]
    exact ColoredJonesRatioSanity.coloredJonesRatio_trefoilRight _
  · rw [reducedColoredJones_eq_coloredJonesRatio _ _ hc]
    exact ColoredJonesRatioSanity.coloredJonesRatio_trefoilRight_three

/-- The left-handed trefoil: for `n = 1` the value is `q⁻¹ + q ^ (-3) - q ^ (-4)` with
`q = A ^ (-4)`, the polynomial of the right-handed trefoil with `q` and `q⁻¹` exchanged. -/
theorem reducedColoredJones_trefoilLeft :
    reducedColoredJones Example.trefoilLeft Example.trefoilLeftOrientation 1 =
      (RatFunc.X : RatFunc ℚ) ^ (4 : ℤ) + RatFunc.X ^ (12 : ℤ) - RatFunc.X ^ (16 : ℤ) := by
  have hc : Fintype.card Example.trefoilLeft.Component = 1 := by decide
  rw [reducedColoredJones_eq_coloredJonesRatio _ _ hc]
  exact ColoredJonesRatioSanity.coloredJonesRatio_trefoilLeft _

/-- The right-handed trefoil is told from the unknot and from its mirror image. -/
theorem reducedColoredJones_trefoilRight_ne :
    reducedColoredJones Example.trefoilRight Example.trefoilRightOrientation 1 ≠ 1 ∧
      reducedColoredJones Example.trefoilRight Example.trefoilRightOrientation 1 ≠
        reducedColoredJones Example.trefoilLeft Example.trefoilLeftOrientation 1 := by
  have hc : Fintype.card Example.trefoilRight.Component = 1 := by decide
  have hc' : Fintype.card Example.trefoilLeft.Component = 1 := by decide
  rw [reducedColoredJones_eq_coloredJonesRatio _ _ hc,
    reducedColoredJones_eq_coloredJonesRatio _ _ hc']
  exact ColoredJonesRatioSanity.coloredJonesRatio_trefoilRight_ne _ _

/-- The figure-eight knot: for `n = 2`, the colour `3`, the value is
`q ^ 6 - q ^ 5 - q ^ 4 + 2 * q ^ 3 - q ^ 2 - q + 3 - q⁻¹ - q ^ (-2) + 2 * q ^ (-3) - q ^ (-4) -
q ^ (-5) + q ^ (-6)` with `q = A ^ (-4)`. -/
theorem reducedColoredJones_figureEight :
    reducedColoredJones Example.figureEight Example.figureEightOrientation 2 =
      (RatFunc.X : RatFunc ℚ) ^ (24 : ℤ) - RatFunc.X ^ (20 : ℤ) - RatFunc.X ^ (16 : ℤ) +
        2 * RatFunc.X ^ (12 : ℤ) - RatFunc.X ^ (8 : ℤ) - RatFunc.X ^ (4 : ℤ) + 3 -
        RatFunc.X ^ (-4 : ℤ) - RatFunc.X ^ (-8 : ℤ) + 2 * RatFunc.X ^ (-12 : ℤ) -
        RatFunc.X ^ (-16 : ℤ) - RatFunc.X ^ (-20 : ℤ) + RatFunc.X ^ (-24 : ℤ) := by
  have hc : Fintype.card Example.figureEight.Component = 1 := by decide
  rw [reducedColoredJones_eq_coloredJonesRatio _ _ hc]
  exact ColoredJonesRatioSanity.coloredJonesRatio_figureEight_three

open scoped Manifold in
/-- The value is an invariant of knots: two diagrams of isotopic knots of the 3-sphere give the
same rational function for every `n`, so `J_K(n + 1, q)` does not depend on the diagram chosen
for `K`. -/
theorem reducedColoredJones_eq_of_isDiagramOfSphere
    {K K' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hK : K.IsotopicB K') {P P' : PD} {o : P.Orientation} {o' : P'.Orientation}
    (hP : P.IsDiagramOfSphere o K) (hP' : P'.IsDiagramOfSphere o' K') (n : ℕ) :
    reducedColoredJones P o n = reducedColoredJones P' o' n := by
  rw [reducedColoredJones_eq_coloredJonesRatio _ _ hP.card_component,
    reducedColoredJones_eq_coloredJonesRatio _ _ hP'.card_component]
  exact ColoredJonesRatioSanity.coloredJonesRatio_eq_of_isDiagramOfSphere hK hP hP' (n + 1)

open scoped Manifold in
/-- The link with the reduced coloured Jones polynomial `ColoredJones.reduced` of a knot of `ℝ³`,
a Laurent polynomial in `T = q ^ (1 / 4)` defined from braids: for `n = 1`, the colour `2`, the
value on a diagram of the knot `K` is `J'_K(2)` with `A⁻¹` substituted for `T`, as
`q = A ^ (-4)`. -/
theorem reducedColoredJones_one_eq_reduced {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    {P : PD} {o : P.Orientation} (hP : P.IsDiagramOf o K) :
    reducedColoredJones P o 1 =
      toRatFunc (eval₂ (Int.castRingHom ℤ[T;T⁻¹]) (isUnit_T (-1)).unit
        (ColoredJones.reduced K 2)) := by
  have hc : P.numComponentsB = 1 := hP.numComponents_eq
  have hne : 0 < P.numCrossings ∨ 0 < P.loops := by
    by_contra h
    have h0 : P.numCrossings = 0 ∧ P.loops = 0 := by omega
    have := (PD.numComponents_eq_zero_iff P).2 h0
    omega
  have hu : Units.map (eval₂ (Int.castRingHom ℤ[T;T⁻¹]) (isUnit_T (R := ℤ) (-1)).unit :
      ℤ[T;T⁻¹] →* ℤ[T;T⁻¹]) ColoredJones.v = (isUnit_T (R := ℤ) (-2)).unit := by
    ext1
    rw [Units.coe_map]
    change eval₂ (Int.castRingHom ℤ[T;T⁻¹]) (isUnit_T (R := ℤ) (-1)).unit (T 2) = T (-2)
    rw [eval₂_T]
    simp
  rw [ColoredJones.ReducedSanity.reduced_two_eq_jones hP, JonesSanity.eval₂_jones,
    JonesSanity.map_jonesAt, hu, ← JonesSanity.eval₂_jones, reducedColoredJones_one]
  have h := congrArg toRatFunc (JonesSanity.delta_mul_jones P o hne)
  have e : (RatFunc.X : RatFunc ℚ) ^ (2 : ℤ) = RatFunc.X ^ 2 := zpow_ofNat _ _
  simp only [map_mul, map_sub, map_neg, map_pow, map_one, toRatFunc_T, e] at h
  have hd := neg_X_sq_sub_X_zpow_ne_zero
  have hw : (-(RatFunc.X : RatFunc ℚ) ^ 3) ^ (-P.writhe o) =
      (-1) ^ (P.writhe o).natAbs * RatFunc.X ^ (-3 * P.writhe o) := by
    have h1 := writheFactor_eq 1 (P.writhe o)
    have e1 : ((-1 : RatFunc ℚ) ^ 1 * RatFunc.X ^ (1 ^ 2 + 2 * 1)) = -RatFunc.X ^ 3 := by
      norm_num
    have e2 : -(((1 : ℕ) : ℤ) ^ 2 + 2 * ((1 : ℕ) : ℤ)) * P.writhe o = -3 * P.writhe o := by
      norm_num
    rw [e1, e2, one_mul] at h1
    exact h1
  unfold unitBracket
  rw [hw, ← mul_div_assoc, ← h, mul_div_cancel_left₀ _ hd]

/-! ### Links -/

/-- Links: every component is replaced by the same number of copies.  On the diagram of two
disjoint circles and `n = 2` the value is `A ^ 4 + 3 + A ^ (-4)`; colouring each circle by `S_2`
on its own, as `LinkPoly.coloredJonesRatio` does for the colour `3`, gives
`A ^ 4 + 1 + A ^ (-4)`, so the two differ on links. -/
theorem reducedColoredJones_unlink_two (o : (Example.unlink 2).Orientation) :
    reducedColoredJones (Example.unlink 2) o 2 =
        (RatFunc.X : RatFunc ℚ) ^ (4 : ℤ) + 3 + RatFunc.X ^ (-4 : ℤ) ∧
      coloredJonesRatio (Example.unlink 2) o 3 =
        (RatFunc.X : RatFunc ℚ) ^ (4 : ℤ) + 1 + RatFunc.X ^ (-4 : ℤ) ∧
      reducedColoredJones (Example.unlink 2) o 2 ≠ coloredJonesRatio (Example.unlink 2) o 3 := by
  have hX : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
  have h1 : reducedColoredJones (Example.unlink 2) o 2 =
      (RatFunc.X : RatFunc ℚ) ^ (4 : ℤ) + 3 + RatFunc.X ^ (-4 : ℤ) := by
    have hw := writhe_of_numCrossings_eq_zero (Example.unlink 2) o rfl
    have hcard : Fintype.card (Example.unlink 2).Component = 2 :=
      (Example.unlink 2).card_component_of_numCrossings_eq_zero rfl
    have hb : unitBracket ((Example.unlink 2).cable fun _ => 2) =
        (-(RatFunc.X : RatFunc ℚ) ^ 2 - RatFunc.X ^ (-2 : ℤ)) ^ 3 := by
      unfold unitBracket kauffmanBracket
      rw [bracketAt_cable_of_numCrossings_eq_zero _ _ rfl, Finset.sum_const, Finset.card_univ,
        hcard, KauffmanBracketSanity.inv_unit_T, IsUnit.unit_spec, T_pow, T_pow, map_pow,
        map_sub, map_neg, toRatFunc_T, toRatFunc_T]
      have e : ((2 : ℕ) : ℤ) * 1 = 2 := by norm_num
      have e' : ((2 : ℕ) : ℤ) * -1 = -2 := by norm_num
      rw [e, e', zpow_ofNat, smul_eq_mul, pow_succ _ 3, mul_div_assoc,
        div_self neg_X_sq_sub_X_zpow_ne_zero, mul_one]
    have hq := X_pow_sub_X_zpow_ne_zero 2
    have hd := neg_X_sq_sub_X_zpow_ne_zero
    unfold reducedColoredJones
    rw [chebyshevBracket_two, hb, hw, neg_zero, zpow_zero, one_mul]
    have e2 : (RatFunc.X : RatFunc ℚ) ^ (-2 : ℤ) = (RatFunc.X ^ 2)⁻¹ := by
      rw [zpow_neg, zpow_ofNat]
    have e4 : (RatFunc.X : RatFunc ℚ) ^ (-4 : ℤ) = (RatFunc.X ^ 4)⁻¹ := by
      rw [zpow_neg, zpow_ofNat]
    have e6 : (RatFunc.X : RatFunc ℚ) ^ (-(2 * ((2 : ℕ) : ℤ) + 2)) = (RatFunc.X ^ 6)⁻¹ := by
      have e : -(2 * ((2 : ℕ) : ℤ) + 2) = -((6 : ℕ) : ℤ) := by norm_num
      rw [e, zpow_neg, zpow_natCast]
    have es : (-1 : RatFunc ℚ) ^ (((2 : ℕ) : ℤ) - 1) = -1 := by norm_num
    have e4' : (RatFunc.X : RatFunc ℚ) ^ (4 : ℤ) = RatFunc.X ^ 4 := zpow_ofNat _ _
    rw [e6] at hq
    rw [e2] at hd
    rw [e2, e6, e4, es, e4']
    have hq2 : (RatFunc.X : RatFunc ℚ) ^ (2 * 2 + 2) - (RatFunc.X ^ 6)⁻¹ =
        (RatFunc.X ^ 12 - 1) / RatFunc.X ^ 6 := by
      field_simp
      ring
    have hd2 : -(RatFunc.X : RatFunc ℚ) ^ 2 - (RatFunc.X ^ 2)⁻¹ =
        -(RatFunc.X ^ 4 + 1) / RatFunc.X ^ 2 := by
      field_simp
      ring
    have hq' : (RatFunc.X : RatFunc ℚ) ^ 12 - 1 ≠ 0 := by
      intro h0
      rw [hq2, h0, zero_div] at hq
      exact hq rfl
    have hd' : (RatFunc.X : RatFunc ℚ) ^ 4 + 1 ≠ 0 := by
      intro h0
      rw [hd2, h0, neg_zero, zero_div] at hd
      exact hd rfl
    rw [hq2, hd2]
    field_simp
    ring
  have h2 : coloredJonesRatio (Example.unlink 2) o 3 =
      (RatFunc.X : RatFunc ℚ) ^ (4 : ℤ) + 1 + RatFunc.X ^ (-4 : ℤ) := by
    rw [ColoredJonesRatioSanity.coloredJonesRatio_of_numCrossings_eq_zero (Example.unlink 2) o rfl
      1 rfl 3 (by norm_num), pow_one, ColoredJonesRatioSanity.sum_range_three, map_add, map_add,
      map_one, toRatFunc_T, toRatFunc_T]
  refine ⟨h1, h2, ?_⟩
  rw [h1, h2]
  intro h
  have h3 : (3 : RatFunc ℚ) = 1 := by linear_combination h
  norm_num at h3

end ReducedColoredJonesSanity

end LinkPoly
