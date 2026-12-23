/-
Tests of the coloured Jones polynomials of a link with one colour for each component.
-/
import Canon.LinkPoly.MultiColoredJones
import Canon.LinkPoly.ColoredJones.Sanity
import Canon.Lemmas.LinkPoly.ChebyshevFraming

/-!
# Tests of the coloured Jones polynomials of a link

* General facts: the colour `1` on every component gives `1`; the polynomial does not depend on
  the orientation of the diagram; at a complex number `A` of modulus `1` its modulus is that of
  the Kauffman multi-bracket; a diagram without crossings has the product of the values
  `(-1) ^ i * [i + 1]` of its circles, so the round circle has `(-1) ^ i * [i + 1]`.
* Knots: the formula of the source with the writhe of the diagram; the colour `2` is
  `-(A ^ 2 + A ^ (-2))` times the Jones polynomial; the polynomial is `(-1) ^ n` times
  `LinkPoly.coloredJones` of the colour `n + 1`, and with the same colour on every component of a
  link the two differ by the crossings between different components.
* The first Reidemeister move: the two diagrams of the unknot with one crossing have the values
  of the round circle, for every colour; two diagrams of isotopic knots of the 3-sphere have the
  same polynomials.
* Values: the trefoils and the figure-eight knot; the Hopf link with the colours `(n + 1, 2)`,
  where the polynomial is `(-1) ^ (n + 1) * [2 * (n + 1)]` for both orientations of the diagram,
  and with the colours `(3, 3)`.
* What it tells apart: the trefoils from the unknot and from each other, the Hopf link from two
  circles that are not linked.
-/

namespace LinkPoly

namespace MultiColoredJonesSanity

open Diagram LaurentPolynomial Polynomial

/-! ### General properties -/

/-- With `i = 0` on every component, the colour `1`, the polynomial is `1`. -/
theorem multiColoredJones_zero (D : PD) (o : D.Orientation) :
    multiColoredJones D o (fun _ => 0) = 1 := by
  unfold multiColoredJones
  simp only [pow_zero, Nat.cast_zero, Chebyshev.S_zero, mul_zero, add_zero, mul_one, one_zpow,
    Finset.prod_const_one, Units.val_one, one_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow]
  exact MultiBracketSanity.multiBracket_one D

/-- The polynomial does not depend on the orientation of the diagram: reversing components does
not change the signs of the crossings of a component with itself. -/
theorem multiColoredJones_orientation (D : PD) (o o' : D.Orientation) (i : D.Component → ℕ) :
    multiColoredJones D o i = multiColoredJones D o' i := by
  unfold multiColoredJones
  simp only [PD.linking_self_eq o o']

/-- At a complex number `A` of modulus `1` the modulus of the polynomial is the modulus of the
Kauffman multi-bracket `⟨e_{i_1}, …, e_{i_n}⟩_D` of the diagram. -/
theorem norm_eval₂_multiColoredJones (D : PD) (o : D.Orientation) (i : D.Component → ℕ)
    (A : ℂˣ) (hA : ‖(A : ℂ)‖ = 1) :
    ‖LaurentPolynomial.eval₂ (Int.castRingHom ℂ) A (multiColoredJones D o i)‖ =
      ‖LaurentPolynomial.eval₂ (Int.castRingHom ℂ) A
        (multiBracket D fun k => Chebyshev.S ℤ[T;T⁻¹] (i k))‖ := by
  unfold multiColoredJones
  rw [map_mul, norm_mul, Units.coe_prod, map_prod, norm_prod]
  have h1 : ∀ k, ‖LaurentPolynomial.eval₂ (Int.castRingHom ℂ) A
      ((((-1) ^ i k * (isUnit_T (R := ℤ) 1).unit ^ (i k ^ 2 + 2 * i k)) ^ (-D.linking o k k) :
        ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹])‖ = 1 := by
    intro k
    rw [val_neg_one_pow_mul_unit_T_pow_zpow, map_mul, map_pow, map_neg, map_one, eval₂_T,
      norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Units.val_zpow_eq_zpow_val,
      norm_zpow, hA, one_zpow]
  rw [Finset.prod_congr rfl fun k _ => h1 k, Finset.prod_const_one, one_mul]

/-- On a diagram without crossings the polynomial is the product of the values
`(-1) ^ i * (A ^ (2 * i) + A ^ (2 * i - 4) + ⋯ + A ^ (-2 * i))` of its circles. -/
theorem multiColoredJones_of_numCrossings_eq_zero (D : PD) (o : D.Orientation)
    (h : D.numCrossings = 0) (i : D.Component → ℕ) :
    multiColoredJones D o i =
      ∏ k, (-1) ^ i k * ∑ j ∈ Finset.range (i k + 1), T (2 * (i k : ℤ) - 4 * (j : ℤ)) := by
  unfold multiColoredJones
  simp only [PD.linking_of_numCrossings_eq_zero D o h, neg_zero, zpow_zero, Finset.prod_const_one,
    Units.val_one, one_mul]
  rw [MultiBracketSanity.multiBracket_of_numCrossings_eq_zero D h]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [← aeval_chebyshevS_loop, ← Polynomial.Chebyshev.map_S (Int.castRingHom ℤ[T;T⁻¹]),
    Polynomial.eval_map, Polynomial.aeval_def]
  congr 1

/-- **The round circle.**  The unknot has the polynomials
`(-1) ^ n * (A ^ (2 * n) + A ^ (2 * n - 4) + ⋯ + A ^ (-2 * n))`: the bracket `⟨e_n⟩` of the
Chebyshev polynomial on the unknot, which is `(-1) ^ n` times the quantum integer `[n + 1]`. -/
theorem multiColoredJones_unknot (o : Example.unknot.Orientation) (n : ℕ) :
    multiColoredJones Example.unknot o (fun _ => n) =
      (-1) ^ n * ∑ j ∈ Finset.range (n + 1), T (2 * (n : ℤ) - 4 * (j : ℤ)) := by
  rw [multiColoredJones_of_numCrossings_eq_zero _ _ rfl, Finset.prod_const, Finset.card_univ,
    Example.unknot.card_component_of_numCrossings_eq_zero rfl]
  exact pow_one _

/-- The round circle with the colours `2` and `3`: `-(A ^ 2 + A ^ (-2))` and
`A ^ 4 + 1 + A ^ (-4)`. -/
theorem multiColoredJones_unknot_values (o : Example.unknot.Orientation) :
    multiColoredJones Example.unknot o (fun _ => 1) = -(T 2 + T (-2)) ∧
      multiColoredJones Example.unknot o (fun _ => 2) = T 4 + 1 + T (-4) := by
  constructor
  · rw [multiColoredJones_unknot]
    norm_num [Finset.sum_range_succ]
  · rw [multiColoredJones_unknot]
    norm_num [Finset.sum_range_succ]

/-! ### Knots -/

/-- **Knots.**  For a diagram `D` of a knot with writhe `w` the polynomial with the colour
`n + 1` is `((-1) ^ n * A ^ (n ^ 2 + 2 * n)) ^ (-w) * ⟨e_n⟩_D`, the formula of the source for
knots. -/
theorem multiColoredJones_of_card_component_eq_one (D : PD) (o : D.Orientation)
    (h : Fintype.card D.Component = 1) (n : ℕ) :
    multiColoredJones D o (fun _ => n) =
      ((((-1) ^ n * (isUnit_T (R := ℤ) 1).unit ^ (n ^ 2 + 2 * n)) ^ (-D.writhe o) :
          ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) *
        multiBracket D fun _ => Chebyshev.S ℤ[T;T⁻¹] (n : ℤ) := by
  obtain ⟨hU⟩ := Fintype.card_eq_one_iff_nonempty_unique.1 h
  unfold multiColoredJones
  rw [Fintype.prod_unique, D.linking_eq_writhe_of_subsingleton]

/-- **The coloured Jones polynomial with one colour.**  With the same colour on every component,
the polynomial differs from `LinkPoly.coloredJones` by a sign and by the power of
`(-1) ^ n * A ^ (n ^ 2 + 2 * n)` that belongs to the crossings between different components,
which the latter counts in its writhe. -/
theorem coloredJones_succ_eq_mul_multiColoredJones (D : PD) (o : D.Orientation) (n : ℕ) :
    coloredJones D o (n + 1) =
      (-1) ^ (n * Fintype.card D.Component) *
        ((((-1) ^ n * (isUnit_T (R := ℤ) 1).unit ^ (n ^ 2 + 2 * n)) ^
          (∑ k, D.linking o k k - D.writhe o) : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) *
        multiColoredJones D o fun _ => n := by
  have e : n * (n + 2) = n ^ 2 + 2 * n := by ring
  unfold coloredJones multiColoredJones multiBracket
  rw [WRT.coloredJonesAt_succ]
  unfold WRT.twistFactor
  rw [e, prod_zpow_eq_zpow_sum]
  have hz : ((-1 : ℤ[T;T⁻¹]ˣ) ^ n * (isUnit_T (R := ℤ) 1).unit ^ (n ^ 2 + 2 * n)) ^
        (-D.writhe o) =
      ((-1) ^ n * (isUnit_T (R := ℤ) 1).unit ^ (n ^ 2 + 2 * n)) ^
          (∑ k, D.linking o k k - D.writhe o) *
        ((-1) ^ n * (isUnit_T (R := ℤ) 1).unit ^ (n ^ 2 + 2 * n)) ^
          (∑ k, -D.linking o k k) := by
    rw [← zpow_add]
    congr 1
    rw [Finset.sum_neg_distrib]
    ring
  rw [hz, Units.val_mul]
  ring

/-- For a diagram of a knot the polynomial with the colour `n + 1` is `(-1) ^ n` times
`LinkPoly.coloredJones` of the colour `n + 1`, which has the value `[n + 1]` on the unknot. -/
theorem multiColoredJones_eq_mul_coloredJones (D : PD) (o : D.Orientation)
    (h : Fintype.card D.Component = 1) (n : ℕ) :
    multiColoredJones D o (fun _ => n) = (-1) ^ n * coloredJones D o (n + 1) := by
  obtain ⟨hU⟩ := Fintype.card_eq_one_iff_nonempty_unique.1 h
  rw [coloredJones_succ_eq_mul_multiColoredJones, h, mul_one, Fintype.sum_unique,
    D.linking_eq_writhe_of_subsingleton, sub_self, zpow_zero, Units.val_one, mul_one,
    ← mul_assoc, ← mul_pow]
  norm_num

/-- With `i = 1` on every component, the colour `2`, the polynomial is the Kauffman bracket of
the diagram times `(-A ^ 3) ^ (-w)`, where `w` is the sum of the writhes of the components. -/
theorem multiColoredJones_one (D : PD) (o : D.Orientation) :
    multiColoredJones D o (fun _ => 1) =
      (((-(isUnit_T (R := ℤ) 1).unit ^ 3) ^ (-∑ k, D.linking o k k) : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) *
        kauffmanBracket D := by
  unfold multiColoredJones
  rw [prod_zpow_eq_zpow_sum, Finset.sum_neg_distrib]
  simp only [Nat.cast_one, Chebyshev.S_one]
  rw [MultiBracketSanity.multiBracket_X]
  norm_num

/-- For a diagram of a knot the colour `2` is `-(A ^ 2 + A ^ (-2))` times the Jones polynomial
with `A ^ (-2)` put for its variable `t ^ (1 / 2)`, so that `t = A ^ (-4)`. -/
theorem multiColoredJones_one_eq_mul_eval₂_jones (D : PD) (o : D.Orientation)
    (h : 0 < D.numCrossings ∨ 0 < D.loops) (hk : Fintype.card D.Component = 1) :
    multiColoredJones D o (fun _ => 1) =
      -((T 2 + T (-2)) *
        LaurentPolynomial.eval₂ (Int.castRingHom ℤ[T;T⁻¹]) (isUnit_T (-2)).unit (jones D o)) := by
  rw [multiColoredJones_eq_mul_coloredJones D o hk,
    ColoredJonesSanity.coloredJones_two_eq_mul_eval₂_jones_of_card_eq_one D o h hk]
  norm_num

/-! ### The first Reidemeister move -/

/-- **The diagrams of the unknot with one crossing** have the values of the round circle, for
every colour and both signs of the crossing: the power of `(-1) ^ n * A ^ (n ^ 2 + 2 * n)` in
front of the bracket makes up for the curl. -/
theorem multiColoredJones_kinkCode (b : Bool) (o : (Example.kinkCode b).Orientation) (n : ℕ) :
    multiColoredJones (Example.kinkCode b) o (fun _ => n) =
      (-1) ^ n * ∑ j ∈ Finset.range (n + 1), T (2 * (n : ℤ) - 4 * (j : ℤ)) := by
  obtain ⟨hU⟩ := Fintype.card_eq_one_iff_nonempty_unique.1 (PD.card_component_kinkCode b)
  unfold multiColoredJones
  rw [Fintype.prod_unique, PD.linking_kinkCode, multiBracket_kinkCode_chebyshevS_eq,
    val_neg_one_pow_mul_unit_T_pow_zpow, ← mul_assoc, ← mul_assoc]
  congr 1
  have hs : ((-1 : ℤ[T;T⁻¹]) ^ n) * (-1) ^ n = 1 := by
    rw [← mul_pow]
    norm_num
  cases b
  · simp only [Bool.false_eq_true, if_false, neg_neg, Int.natAbs_one, mul_one]
    have hT : (T ((n ^ 2 + 2 * n : ℕ) : ℤ) : ℤ[T;T⁻¹]) * T (-((n : ℤ) ^ 2 + 2 * (n : ℤ))) = 1 := by
      rw [← T_add, ← T_zero]
      congr 1
      push_cast
      ring
    rw [show ∀ s a b : ℤ[T;T⁻¹], s * a * (s * b) * s = s * (s * s) * (a * b) by
      intro s a b; ring, hs, hT, mul_one, mul_one]
  · simp only [if_true, Int.natAbs_neg, Int.natAbs_one, mul_one]
    have hT : (T (((n ^ 2 + 2 * n : ℕ) : ℤ) * -1) : ℤ[T;T⁻¹]) *
        T ((n : ℤ) ^ 2 + 2 * (n : ℤ)) = 1 := by
      rw [← T_add, ← T_zero]
      congr 1
      push_cast
      ring
    rw [show ∀ s a b : ℤ[T;T⁻¹], s * a * (s * b) * s = s * (s * s) * (a * b) by
      intro s a b; ring, hs, hT, mul_one, mul_one]

open scoped Manifold in
/-- **Knots of the 3-sphere.**  Two diagrams of isotopic knots have the same polynomials, for
every colour: the polynomial does not depend on the diagram chosen for the knot. -/
theorem multiColoredJones_invariant
    {K K' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hK : K.IsotopicB K') {P P' : PD} {o : P.Orientation} {o' : P'.Orientation}
    (hP : P.IsDiagramOfSphere o K) (hP' : P'.IsDiagramOfSphere o' K') (n : ℕ) :
    multiColoredJones P o (fun _ => n) = multiColoredJones P' o' (fun _ => n) := by
  rw [multiColoredJones_eq_mul_coloredJones P o hP.card_component,
    multiColoredJones_eq_mul_coloredJones P' o' hP'.card_component,
    coloredJones_eq_of_isDiagramOfSphere hK hP hP']

/-! ### Values -/

/-- The left-handed trefoil and the colour `2`: `-(A ^ 2 + A ^ (-2))` times its Jones polynomial
`t ^ (-1) + t ^ (-3) - t ^ (-4)` in `t = A ^ (-4)`. -/
theorem multiColoredJones_trefoilLeft_one :
    multiColoredJones Example.trefoilLeft Example.trefoilLeftOrientation (fun _ => 1) =
      -((T 2 + T (-2)) * (T 4 + T 12 - T 16)) := by
  rw [multiColoredJones_eq_mul_coloredJones _ _ CableWitness.card_component_values.2.2.2.1,
    ColoredJonesSanity.coloredJones_trefoilLeft_two]
  norm_num

/-- The right-handed trefoil and the colour `2`: `-(A ^ 2 + A ^ (-2))` times its Jones
polynomial `t + t ^ 3 - t ^ 4` in `t = A ^ (-4)`. -/
theorem multiColoredJones_trefoilRight_one :
    multiColoredJones Example.trefoilRight Example.trefoilRightOrientation (fun _ => 1) =
      -((T 2 + T (-2)) * (T (-4) + T (-12) - T (-16))) := by
  rw [multiColoredJones_eq_mul_coloredJones _ _ CableWitness.card_component_values.2.2.2.2,
    ColoredJonesSanity.coloredJones_trefoilRight_two]
  norm_num

/-- The left-handed trefoil and the colour `3`: `A ^ 4 + 1 + A ^ (-4)` times
`t ^ (-2) + t ^ (-5) - t ^ (-7) + t ^ (-8) - t ^ (-9) - t ^ (-10) + t ^ (-11)` in
`t = A ^ (-4)`. -/
theorem multiColoredJones_trefoilLeft_two :
    multiColoredJones Example.trefoilLeft Example.trefoilLeftOrientation (fun _ => 2) =
      (T 4 + 1 + T (-4)) * (T 8 + T 20 - T 28 + T 32 - T 36 - T 40 + T 44) := by
  rw [multiColoredJones_eq_mul_coloredJones _ _ CableWitness.card_component_values.2.2.2.1,
    ColoredJonesSanity.coloredJones_trefoilLeft_three]
  norm_num

/-- **The Hopf link with the colours `(n + 1, 2)`.**  For every orientation of the standard
diagram of the Hopf link the polynomial is
`(-1) ^ (n + 1) * (A ^ (4 * n + 2) + A ^ (4 * n - 2) + ⋯ + A ^ (-(4 * n + 2)))`, a sign times the
quantum integer `[2 * (n + 1)]`.  The writhe of each component is `0`, so no power of `A` stands
in front of the bracket, although the diagram has writhe `2` or `-2`. -/
theorem multiColoredJones_hopfCode (o : Example.hopfCode.Orientation) (n : ℕ) :
    multiColoredJones Example.hopfCode o
        (fun k => if k = Example.hopfCode.componentOf ((0 : Fin 2), (0 : ZMod 4)) then n else 1) =
      (-1) ^ (n + 1) *
        ∑ j ∈ Finset.range (2 * n + 2), T (2 * (2 * (n : ℤ) + 1) - 4 * (j : ℤ)) := by
  have hS : (fun k : Example.hopfCode.Component => Chebyshev.S ℤ[T;T⁻¹]
        ((if k = Example.hopfCode.componentOf ((0 : Fin 2), (0 : ZMod 4)) then n else 1 : ℕ) :
          ℤ)) =
      fun k => if k = Example.hopfCode.componentOf ((0 : Fin 2), (0 : ZMod 4))
        then Chebyshev.S ℤ[T;T⁻¹] (n : ℤ) else X := by
    funext k
    split_ifs
    · rfl
    · rw [Nat.cast_one, Chebyshev.S_one]
  unfold multiColoredJones
  simp only [PD.linking_hopfCode_self, neg_zero, zpow_zero, Finset.prod_const_one, Units.val_one,
    one_mul]
  rw [hS]
  exact multiBracket_hopfCode_chebyshevS_X n

/-- The Hopf link with the colours `(2, 2)`: `A ^ 6 + A ^ 2 + A ^ (-2) + A ^ (-6)`, the quantum
integer `[4]`, for both orientations of the diagram. -/
theorem multiColoredJones_hopfCode_one (o : Example.hopfCode.Orientation) :
    multiColoredJones Example.hopfCode o (fun _ => 1) = T 6 + T 2 + T (-2) + T (-6) := by
  have h := multiColoredJones_hopfCode o 1
  simp only [ite_self] at h
  rw [h]
  norm_num [Finset.sum_range_succ]

/-- The Hopf link with the colours `(3, 3)`: `A ^ 16 + A ^ 12 + ⋯ + A ^ (-16)`, the quantum
integer `[9]`. -/
theorem multiColoredJones_hopfCode_two (o : Example.hopfCode.Orientation) :
    multiColoredJones Example.hopfCode o (fun _ => 2) =
      T 16 + T 12 + T 8 + T 4 + 1 + T (-4) + T (-8) + T (-12) + T (-16) := by
  unfold multiColoredJones
  simp only [PD.linking_hopfCode_self, neg_zero, zpow_zero, Finset.prod_const_one, Units.val_one,
    one_mul]
  have hS : Chebyshev.S ℤ[T;T⁻¹] ((2 : ℕ) : ℤ) = X ^ 2 - 1 := by
    rw [Nat.cast_ofNat, Chebyshev.S_two]
  rw [hS]
  exact MultiBracketSanity.multiBracket_hopf_chebyshev_two

/-! ### What the polynomials tell apart -/

/-- The colour `2` tells the left-handed trefoil from the unknot. -/
theorem multiColoredJones_trefoilLeft_ne_unknot (o : Example.unknot.Orientation) :
    multiColoredJones Example.trefoilLeft Example.trefoilLeftOrientation (fun _ => 1) ≠
      multiColoredJones Example.unknot o (fun _ => 1) := by
  rw [multiColoredJones_trefoilLeft_one, (multiColoredJones_unknot_values o).1]
  intro h
  have h2 := congrArg
    (fun p => LaurentPolynomial.eval₂ (Int.castRingHom (ZMod 101)) ColoredJonesSanity.two p) h
  simp only [map_sub, map_mul, map_add, map_neg, eval₂_T] at h2
  revert h2
  decide

/-- The colour `2` tells the two trefoils apart. -/
theorem multiColoredJones_trefoilLeft_ne_trefoilRight :
    multiColoredJones Example.trefoilLeft Example.trefoilLeftOrientation (fun _ => 1) ≠
      multiColoredJones Example.trefoilRight Example.trefoilRightOrientation (fun _ => 1) := by
  rw [multiColoredJones_trefoilLeft_one, multiColoredJones_trefoilRight_one]
  intro h
  have h2 := congrArg
    (fun p => LaurentPolynomial.eval₂ (Int.castRingHom (ZMod 101)) ColoredJonesSanity.two p) h
  simp only [map_sub, map_mul, map_add, map_neg, eval₂_T] at h2
  revert h2
  decide

/-- The colours `(2, 2)` tell the Hopf link from two circles that are not linked, whose
polynomial is `(A ^ 2 + A ^ (-2)) ^ 2`. -/
theorem multiColoredJones_hopfCode_ne_unlink (o : Example.hopfCode.Orientation)
    (o' : (Example.unlink 2).Orientation) :
    multiColoredJones Example.hopfCode o (fun _ => 1) ≠
      multiColoredJones (Example.unlink 2) o' (fun _ => 1) := by
  have hU : multiColoredJones (Example.unlink 2) o' (fun _ => 1) = (T 2 + T (-2)) ^ 2 := by
    rw [multiColoredJones_of_numCrossings_eq_zero _ _ rfl, Finset.prod_const, Finset.card_univ,
      (Example.unlink 2).card_component_of_numCrossings_eq_zero rfl]
    change ((-1) ^ 1 * ∑ j ∈ Finset.range (1 + 1), T (2 * ((1 : ℕ) : ℤ) - 4 * (j : ℤ))) ^ 2 = _
    norm_num [Finset.sum_range_succ]
    ring
  rw [multiColoredJones_hopfCode_one, hU]
  intro h
  have h2 := congrArg
    (fun p => LaurentPolynomial.eval₂ (Int.castRingHom (ZMod 101)) ColoredJonesSanity.two p) h
  simp only [map_add, map_pow, eval₂_T] at h2
  revert h2
  decide

end MultiColoredJonesSanity

end LinkPoly
