/-
Tests of the coloured Jones polynomials.
-/
import Canon.LinkPoly.ColoredJones
import Canon.LinkPoly.ColoredJonesColors
import Canon.LinkPoly.Jones
import Canon.LinkPoly.MultiBracket.Sanity
import Canon.Braid.ClosureDiagram.Sanity
import Canon.ColoredJones.Braid.Sanity
import Canon.Lemmas.ColoredJones.TrefoilThree
import Canon.Lemmas.Diagram.Cable
import Canon.Lemmas.LinkPoly.CableBracket
import Canon.Lemmas.LinkPoly.CableMirror
import Canon.Lemmas.LinkPoly.ChebyshevCoeff
import Canon.Lemmas.LinkPoly.ChebyshevFraming
import Canon.Lemmas.LinkPoly.ColoredJonesInvariance
import Canon.Lemmas.LinkPoly.Iso
import Canon.Lemmas.LinkPoly.JonesBridge
import Canon.Lemmas.FurtherNotions.ColouredJones.LinkDiagram
import Canon.LinkPoly.Witnesses.CableStateSums
import Canon.LinkPoly.Witnesses.Cables
import Canon.Diagram.Witnesses.Standard
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum.Basic
import Mathlib.Tactic.Ring

/-!
# Tests of the coloured Jones polynomials

* General facts: a diagram without crossings with `l` circles has the value
  `(A ^ (2 * (n - 1)) + A ^ (2 * (n - 1) - 4) + ⋯ + A ^ (-2 * (n - 1))) ^ l`; the colour `1` gives
  `1` and the colour `0` gives `0`; the colour `2` is a signed power of `A` times the Kauffman
  bracket; for a knot diagram the colour `3` is a power of `A` times the bracket of the cable with
  two copies minus `1`; the orientation enters through the writhe alone; the state sums of the
  cables and their combination, which the definition writes out, make up the Kauffman
  multi-bracket `LinkPoly.multiBracket` with the Chebyshev polynomial on every component.
* Diagrams of knots: the polynomials do not depend on the orientation, and they are given by the
  formula of the source, `((-1) ^ (n - 1) * A ^ (-(n ^ 2 - 1))) ^ w * (-1) ^ (n - 1)` times the
  combination of the brackets of the cables with `k` copies that the Chebyshev polynomial
  `S_{n-1}` prescribes; the colour `4` written out; the same formula read at a negative colour
  `-m` gives minus the polynomial of the colour `m`, the convention of the source.
* Values: the two diagrams of the unknot with one crossing have the values of the round circle
  for the colours `2` and `3`, although their Kauffman brackets differ; the Hopf link with its two
  orientations; the two trefoils, whose colour `2` is `A ^ 2 + A ^ (-2)` times their Jones
  polynomials.
* The colour `2` on every diagram: a unit times the Kauffman bracket of the diagram, and
  `A ^ 2 + A ^ (-2)` times the Jones polynomial, up to a sign for links.  The mirror image
  exchanges `A` and `A⁻¹`.
* Closed braids: on the closures of the braid words of the unknot, the Hopf link, the two
  trefoils and the figure-eight knot the polynomial is `ColoredJones.unnormalized`, the coloured
  Jones polynomial of a braid word defined from the braid group representations, with `A⁻¹` put
  for the variable `q ^ (1 / 4)` of the latter.
* The colour `3` on knots with crossings: the two trefoils and the figure-eight knot have the
  values of the literature, computed from cables with `12` and `16` crossings; on the closure of
  the cube of the generator on two strands the colour `3` is again `ColoredJones.unnormalized`,
  now for the representation of dimension `3`.
* The colour `3` on the Hopf link, where each component is cabled on its own: `A ^ (-16)` or
  `A ^ 16`, according to the orientation, times the sum of nine powers of `A` that belongs to the
  product `3 * 3` of the colours.
* Values of the colour `4`: the round circle's value on the two diagrams of the unknot with one
  crossing, and the values of the literature on the two trefoils and the figure-eight knot, from
  cables with `27` and `36` crossings.
* Links: two diagrams of isotopic links of the 3-sphere have the same polynomials, for every
  colour; they are the quantum integer `[n]` times the polynomials `ColoredJones.ofLink`, defined
  from braids and the R-matrix of quantum `sl₂`; every diagram of the unknot has the values of the
  round circle.
* What it tells apart: the trefoils from the unknot and from each other, the two orientations of
  the Hopf link.
-/

namespace LinkPoly

namespace ColoredJonesSanity

open Diagram LaurentPolynomial

/-! ### General properties -/

/-- A diagram without crossings with `l` circles: the value is the `l`-th power of
`A ^ (2 * (n - 1)) + A ^ (2 * (n - 1) - 4) + ⋯ + A ^ (-2 * (n - 1))`. -/
theorem coloredJones_of_numCrossings_eq_zero (D : PD) (o : D.Orientation)
    (h : D.numCrossings = 0) (n : ℕ) :
    coloredJones D o n =
      (∑ k ∈ Finset.range n, T (2 * ((n : ℤ) - 1) - 4 * (k : ℤ))) ^ D.loops :=
  coloredJonesSum_unit_T_of_numCrossings_eq_zero D o h n

/-- The round circle has the value `A ^ (2 * (n - 1)) + A ^ (2 * (n - 1) - 4) + ⋯ +
A ^ (-2 * (n - 1))`, a sum of `n` powers of `A`. -/
theorem coloredJones_unknot (o : Example.unknot.Orientation) (n : ℕ) :
    coloredJones Example.unknot o n =
      ∑ k ∈ Finset.range n, T (2 * ((n : ℤ) - 1) - 4 * (k : ℤ)) :=
  (coloredJones_of_numCrossings_eq_zero _ o rfl n).trans (pow_one _)

/-- The round circle with the colour `2`: `A ^ 2 + A ^ (-2)`. -/
theorem coloredJones_unknot_two (o : Example.unknot.Orientation) :
    coloredJones Example.unknot o 2 = T 2 + T (-2) := by
  rw [coloredJones_unknot, Finset.sum_range_succ, Finset.sum_range_one]
  norm_num

/-- The round circle with the colour `3`: `A ^ 4 + 1 + A ^ (-4)`. -/
theorem coloredJones_unknot_three (o : Example.unknot.Orientation) :
    coloredJones Example.unknot o 3 = T 4 + 1 + T (-4) := by
  rw [coloredJones_unknot, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  norm_num

/-- Disjoint round circles: the values multiply. -/
theorem coloredJones_unlink (k : ℕ) (o : (Example.unlink k).Orientation) (n : ℕ) :
    coloredJones (Example.unlink k) o n =
      (∑ j ∈ Finset.range n, T (2 * ((n : ℤ) - 1) - 4 * (j : ℤ))) ^ k :=
  coloredJones_of_numCrossings_eq_zero _ o rfl n

/-- The empty diagram has the value `1` for every colour. -/
theorem coloredJones_empty (o : Example.empty.Orientation) (n : ℕ) :
    coloredJones Example.empty o n = 1 :=
  (coloredJones_of_numCrossings_eq_zero _ o rfl n).trans (pow_zero _)

/-- The colour `1` gives `1` on every diagram. -/
theorem coloredJones_one (D : PD) (o : D.Orientation) : coloredJones D o 1 = 1 :=
  coloredJonesSum_one _ D o

/-- The colour `0` gives `0` on every diagram that is not empty. -/
theorem coloredJones_zero (D : PD) (o : D.Orientation) (i : D.Component) :
    coloredJones D o 0 = 0 := by
  have hS : Polynomial.Chebyshev.S ℤ[T;T⁻¹] (((0 : ℕ) : ℤ) - 1) = 0 := by
    rw [Nat.cast_zero, zero_sub, Polynomial.Chebyshev.S_neg_one]
  have hempty : (Fintype.piFinset fun _ : D.Component =>
      (Polynomial.Chebyshev.S ℤ[T;T⁻¹] (((0 : ℕ) : ℤ) - 1)).support) = ∅ := by
    rw [hS]
    ext m
    simp only [Fintype.mem_piFinset, Polynomial.support_zero, Finset.notMem_empty, iff_false,
      not_forall]
    exact ⟨i, fun h => h⟩
  show _ * _ * (∑ m ∈ Fintype.piFinset fun _ : D.Component =>
      (Polynomial.Chebyshev.S ℤ[T;T⁻¹] (((0 : ℕ) : ℤ) - 1)).support, _) = 0
  rw [hempty, Finset.sum_empty, mul_zero]

/-- The colour `2` is the Kauffman bracket up to a unit: for a diagram with writhe `w` and `k`
components, `(-A ^ (-3)) ^ w * (-1) ^ k` times the bracket of the cable with one copy of every
component. -/
theorem coloredJones_two (D : PD) (o : D.Orientation) :
    coloredJones D o 2 =
      (((-(isUnit_T (R := ℤ) 1).unit⁻¹ ^ 3) ^ D.writhe o : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) *
        (-1) ^ Fintype.card D.Component * kauffmanBracket (D.cable fun _ => 1) :=
  coloredJonesSum_two _ D o

/-- For a diagram of a knot with writhe `w`, the colour `3` is `A ^ (-8 * w)` times the bracket
of the cable with two copies minus `1`. -/
theorem coloredJones_three (D : PD) (o : D.Orientation) (h : Fintype.card D.Component = 1) :
    coloredJones D o 3 =
      ((((isUnit_T (R := ℤ) 1).unit⁻¹ ^ 8) ^ D.writhe o : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) *
        (kauffmanBracket (D.cable fun _ => 2) - 1) :=
  coloredJonesSum_three _ D o h

/-- Two orientations with the same writhe give the same coloured Jones polynomials. -/
theorem coloredJones_congr (D : PD) (o o' : D.Orientation) (h : D.writhe o = D.writhe o')
    (n : ℕ) : coloredJones D o n = coloredJones D o' n := by
  unfold coloredJones coloredJonesAt
  rw [h]

/-- The state sums of the cables and their combination with the coefficients of the Chebyshev
polynomial are the Kauffman multi-bracket: for a diagram with writhe `w` and `k` components the
polynomial is `((-1) ^ (n - 1) * A ^ (-(n ^ 2 - 1))) ^ w * (-1) ^ ((n - 1) * k)` times the
multi-bracket of the diagram in which every component carries `S_{n-1}`. -/
theorem coloredJones_eq_mul_multiBracket (D : PD) (o : D.Orientation) (n : ℕ) :
    coloredJones D o n =
      ((((-1) ^ (n - 1) * (isUnit_T (R := ℤ) 1).unit⁻¹ ^ (n ^ 2 - 1)) ^ D.writhe o :
          ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) * (-1) ^ ((n - 1) * Fintype.card D.Component) *
        multiBracket D fun _ => Polynomial.Chebyshev.S ℤ[T;T⁻¹] ((n : ℤ) - 1) :=
  coloredJones_eq_multiBracket D o n

/-- Reversing some of the components changes the polynomial only by a unit, a signed power of
`A`: the factor `(-1) ^ (n - 1) * A ^ (-(n ^ 2 - 1))` to the change of the writhe. -/
theorem coloredJones_orientation_change (D : PD) (o o' : D.Orientation) (n : ℕ) :
    coloredJones D o' n =
      ((((-1) ^ (n - 1) * (isUnit_T (R := ℤ) 1).unit⁻¹ ^ (n ^ 2 - 1)) ^
          (D.writhe o' - D.writhe o) : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) * coloredJones D o n := by
  rw [coloredJones_eq_mul_multiBracket, coloredJones_eq_mul_multiBracket, ← mul_assoc,
    ← mul_assoc, ← Units.val_mul, ← zpow_add, sub_add_cancel]

/-- The framing of a link is corrected by the writhe of the whole diagram, crossings between
different components included: between the two orientations of the Hopf link, whose writhes are
`2` and `-2`, the colour `n` differs by the factor to the power `4`, that is by
`A ^ (-4 * (n ^ 2 - 1))`. -/
theorem coloredJones_hopf_orientation_change (n : ℕ) :
    coloredJones Example.hopf Example.hopfOrientation n =
      T (-4 * ((n ^ 2 - 1 : ℕ) : ℤ)) * coloredJones Example.hopf Example.hopfOrientationNeg n := by
  rw [coloredJones_orientation_change Example.hopf Example.hopfOrientationNeg,
    CableWitness.writhe_values.2.2.1, CableWitness.writhe_values.2.2.2.1,
    show (2 : ℤ) - -2 = ((4 : ℕ) : ℤ) from rfl, zpow_natCast, mul_pow, ← pow_mul, ← pow_mul,
    pow_mul' _ (n - 1) 4, show ((-1 : ℤ[T;T⁻¹]ˣ) ^ 4) = 1 by norm_num, one_pow, one_mul,
    Units.val_pow_eq_pow_val,
    show (((isUnit_T (R := ℤ) 1).unit⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = T (-1) by
      rw [Units.inv_eq_of_mul_eq_one_right]
      rw [IsUnit.unit_spec, ← T_add]
      simp,
    T_pow]
  congr 2
  push_cast
  ring

/-! ### Diagrams of knots -/

/-- The writhe of a diagram with one component does not depend on the orientation: two
orientations agree on every dart or differ on every dart, and the local writhe of a crossing is
the same when both strands through it are reversed. -/
theorem writhe_eq_of_card_component_eq_one (D : PD) (o o' : D.Orientation)
    (h : Fintype.card D.Component = 1) : D.writhe o = D.writhe o' := by
  have key : ∀ d d' : D.Dart, D.componentSetoid.r d d' →
      (o.out d == o'.out d) = (o.out d' == o'.out d') := by
    intro d d' hdd
    induction hdd with
    | rel x y hxy =>
      rcases hxy with rfl | rfl
      · rw [o.out_edge, o'.out_edge]
        cases o.out x <;> cases o'.out x <;> rfl
      · rw [o.out_opp, o'.out_opp]
        cases o.out x <;> cases o'.out x <;> rfl
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  have hall : ∀ d d' : D.Dart, D.componentSetoid.r d d' := fun d d' =>
    Quotient.exact (Sum.inl_injective ((Fintype.card_le_one_iff.1 h.le)
      (Sum.inl (Quotient.mk D.componentSetoid d)) (Sum.inl (Quotient.mk D.componentSetoid d'))))
  unfold PD.writhe
  refine Finset.sum_congr rfl fun c _ => ?_
  unfold PD.sign
  have hc := key _ _ (hall (c, 0) (c, 1))
  have e : (o.out (c, 0) == o.out (c, 1)) = (o'.out (c, 0) == o'.out (c, 1)) := by
    revert hc
    cases o.out (c, 0) <;> cases o.out (c, 1) <;> cases o'.out (c, 0) <;>
      cases o'.out (c, 1) <;> decide
  rw [e]

/-- The coloured Jones polynomials of a diagram of a knot do not depend on the orientation. -/
theorem coloredJones_eq_of_card_component_eq_one (D : PD) (o o' : D.Orientation)
    (h : Fintype.card D.Component = 1) (n : ℕ) : coloredJones D o n = coloredJones D o' n :=
  coloredJones_congr D o o' (writhe_eq_of_card_component_eq_one D o o' h) n

/-- For a diagram `D` of a knot with writhe `w` the polynomial is
`((-1) ^ (n - 1) * A ^ (-(n ^ 2 - 1))) ^ w * (-1) ^ (n - 1) * ⟨S_{n-1}(D)⟩`, where `⟨S_{n-1}(D)⟩`
is the combination of the Kauffman brackets of the cables with `k < n` parallel copies of the
diagram whose coefficients are those of the Chebyshev polynomial `S_{n-1}` over the integers. -/
theorem coloredJones_of_card_component_eq_one (D : PD) (o : D.Orientation)
    (h : Fintype.card D.Component = 1) (n : ℕ) :
    coloredJones D o n =
      ((((-1) ^ (n - 1) * (isUnit_T (R := ℤ) 1).unit⁻¹ ^ (n ^ 2 - 1)) ^ D.writhe o :
          ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) * (-1) ^ (n - 1) *
        ∑ k ∈ Finset.range n, ((Polynomial.Chebyshev.S ℤ ((n : ℤ) - 1)).coeff k : ℤ[T;T⁻¹]) *
          kauffmanBracket (D.cable fun _ => k) := by
  obtain ⟨hU⟩ := Fintype.card_eq_one_iff_nonempty_unique.1 h
  have := hU
  have hmap : Polynomial.Chebyshev.S ℤ[T;T⁻¹] ((n : ℤ) - 1) =
      (Polynomial.Chebyshev.S ℤ ((n : ℤ) - 1)).map (Int.castRingHom ℤ[T;T⁻¹]) :=
    (Polynomial.Chebyshev.map_S (Int.castRingHom ℤ[T;T⁻¹]) _).symm
  have hzero : ∀ k : ℕ, k ∉ Finset.range n →
      (Polynomial.Chebyshev.S ℤ ((n : ℤ) - 1)).coeff k = 0 := by
    intro k hk
    rcases n with _ | n
    · simp
    · have hn : (((n + 1 : ℕ) : ℤ) - 1) = (n : ℤ) := by push_cast; ring
      rw [hn]
      exact coeff_chebyshevS_eq_zero_of_lt n k (by
        have := Finset.mem_range.not.1 hk
        omega)
  rw [coloredJones_eq_multiBracket]
  unfold multiBracket multiBracketAt kauffmanBracket
  rw [sum_piFinset_prod_coeff_mul_of_unique, h, mul_one]
  congr 1
  rw [hmap]
  have hsub : ((Polynomial.Chebyshev.S ℤ ((n : ℤ) - 1)).map (Int.castRingHom ℤ[T;T⁻¹])).support ⊆
      Finset.range n := by
    intro k hk
    by_contra hkn
    rw [Polynomial.mem_support_iff, Polynomial.coeff_map, hzero k hkn] at hk
    exact hk (map_zero _)
  rw [Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [Polynomial.coeff_map]
    rfl
  · intro k _ hk
    rw [Polynomial.notMem_support_iff.1 hk, zero_mul]

/-- For a diagram of a knot with writhe `w`, the colour `4` is `-(-A ^ (-15)) ^ w` times
`⟨D ^ 3⟩ - 2 * ⟨D⟩`, the brackets of the cables with three copies and with one copy: the
Chebyshev polynomial `S_3 = x * S_2 - S_1` is `x ^ 3 - 2 * x`. -/
theorem coloredJones_four (D : PD) (o : D.Orientation) (h : Fintype.card D.Component = 1) :
    coloredJones D o 4 =
      -((((-(isUnit_T (R := ℤ) 1).unit⁻¹ ^ 15) ^ D.writhe o : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) *
        (kauffmanBracket (D.cable fun _ => 3) - 2 * kauffmanBracket (D.cable fun _ => 1))) := by
  have hS : Polynomial.Chebyshev.S ℤ (((4 : ℕ) : ℤ) - 1) = Polynomial.X ^ 3 - 2 * Polynomial.X := by
    have h3 : (((4 : ℕ) : ℤ) - 1) = 1 + 2 := by norm_num
    rw [h3, Polynomial.Chebyshev.S_add_two, show (1 : ℤ) + 1 = 2 by norm_num,
      Polynomial.Chebyshev.S_two, Polynomial.Chebyshev.S_one]
    ring
  rw [coloredJones_of_card_component_eq_one D o h 4, hS]
  have hu : ((-1 : ℤ[T;T⁻¹]ˣ) ^ (4 - 1) * (isUnit_T (R := ℤ) 1).unit⁻¹ ^ (4 ^ 2 - 1)) =
      -(isUnit_T (R := ℤ) 1).unit⁻¹ ^ 15 := by
    norm_num
  rw [hu]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Polynomial.coeff_sub,
    Polynomial.coeff_X_pow, Polynomial.coeff_ofNat_mul, Polynomial.coeff_X]
  norm_num
  ring

/-- The source's convention `J(-m) = -J(m)` for negative colours: for a diagram of a knot, the
defining formula read at the colour `-m`, that is with the Chebyshev polynomial `S_{-m-1}`, which
is `-S_{m-1}`, and with the same factor, as `(-m) ^ 2 - 1 = m ^ 2 - 1` and
`(-1) ^ (-m - 1) = (-1) ^ (m - 1)`, gives `-coloredJones D o m`. -/
theorem coloredJones_neg_colour_of_card_component_eq_one (D : PD) (o : D.Orientation)
    (h : Fintype.card D.Component = 1) (m : ℕ) :
    ((((-1) ^ (m - 1) * (isUnit_T (R := ℤ) 1).unit⁻¹ ^ (m ^ 2 - 1)) ^ D.writhe o :
          ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) * (-1) ^ (m - 1) *
        multiBracket D (fun _ => Polynomial.Chebyshev.S ℤ[T;T⁻¹] (-(m : ℤ) - 1)) =
      -coloredJones D o m := by
  obtain ⟨hU⟩ := Fintype.card_eq_one_iff_nonempty_unique.1 h
  have := hU
  have hneg : (fun _ : D.Component => Polynomial.Chebyshev.S ℤ[T;T⁻¹] (-(m : ℤ) - 1)) =
      Function.update (fun _ : D.Component => Polynomial.Chebyshev.S ℤ[T;T⁻¹] ((m : ℤ) - 1))
        default ((-1 : ℤ[T;T⁻¹]) • Polynomial.Chebyshev.S ℤ[T;T⁻¹] ((m : ℤ) - 1)) := by
    funext i
    rw [Subsingleton.elim i default, Function.update_self, Polynomial.Chebyshev.S_neg_sub_one,
      neg_one_smul]
  have hpos : Function.update (fun _ : D.Component =>
        Polynomial.Chebyshev.S ℤ[T;T⁻¹] ((m : ℤ) - 1)) default
        (Polynomial.Chebyshev.S ℤ[T;T⁻¹] ((m : ℤ) - 1)) =
      fun _ : D.Component => Polynomial.Chebyshev.S ℤ[T;T⁻¹] ((m : ℤ) - 1) := by
    funext i
    rw [Subsingleton.elim i default, Function.update_self]
  rw [coloredJones_eq_multiBracket]
  unfold multiBracket
  rw [hneg, multiBracketAt_update_smul, hpos, h, mul_one]
  ring

/-! ### Values -/

/-- The inverse of the variable, as a unit of the ring of Laurent polynomials. -/
theorem inv_unit_T :
    (((isUnit_T (R := ℤ) 1).unit⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = T (-1) := by
  rw [Units.inv_eq_of_mul_eq_one_right]
  rw [IsUnit.unit_spec, ← T_add]
  simp

/-- The unknot with one positive crossing has the value `A ^ 2 + A ^ (-2)` of the round circle:
the power of `A` in front of the bracket makes up for the curl. -/
theorem coloredJones_kink_two :
    coloredJones Example.kink Example.kinkOrientation 2 = T 2 + T (-2) := by
  rw [coloredJones_two, CableWitness.writhe_values.1, CableWitness.card_component_values.1,
    CableWitness.kauffmanBracket_kink_cable_one, zpow_one, Units.val_neg, Units.val_pow_eq_pow_val,
    inv_unit_T, T_pow]
  norm_num only [pow_one, mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_neg, ← T_add, mul_one,
    neg_neg, T_zero, Nat.cast_ofNat]
  abel

/-- The unknot with one negative crossing also has the value `A ^ 2 + A ^ (-2)`. -/
theorem coloredJones_kinkNeg_two :
    coloredJones Example.kinkNeg Example.kinkNegOrientation 2 = T 2 + T (-2) := by
  rw [coloredJones_two, CableWitness.writhe_values.2.1, CableWitness.card_component_values.2.1,
    CableWitness.kauffmanBracket_kinkNeg_cable_one, zpow_neg_one, inv_neg, inv_pow, inv_inv,
    Units.val_neg, Units.val_pow_eq_pow_val, IsUnit.unit_spec, T_pow]
  norm_num only [pow_one, mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_neg, ← T_add, mul_one,
    neg_neg, T_zero, Nat.cast_ofNat]
  abel

/-- The unknot with one positive crossing and the colour `3`: the value `A ^ 4 + 1 + A ^ (-4)` of
the round circle.  The cable with two copies has four crossings and a full twist. -/
theorem coloredJones_kink_three :
    coloredJones Example.kink Example.kinkOrientation 3 = T 4 + 1 + T (-4) := by
  rw [coloredJones_three _ _ CableWitness.card_component_values.1, CableWitness.writhe_values.1,
    CableWitness.kauffmanBracket_kink_cable_two, zpow_one, Units.val_pow_eq_pow_val, inv_unit_T,
    T_pow]
  norm_num only [pow_one, mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_neg, ← T_add, mul_one,
    neg_neg, T_zero, Nat.cast_ofNat, add_sub_cancel_right]

/-- The unknot with one negative crossing and the colour `3`: again `A ^ 4 + 1 + A ^ (-4)`. -/
theorem coloredJones_kinkNeg_three :
    coloredJones Example.kinkNeg Example.kinkNegOrientation 3 = T 4 + 1 + T (-4) := by
  rw [coloredJones_three _ _ CableWitness.card_component_values.2.1,
    CableWitness.writhe_values.2.1, CableWitness.kauffmanBracket_kinkNeg_cable_two, zpow_neg_one,
    inv_pow, inv_inv, Units.val_pow_eq_pow_val, IsUnit.unit_spec, T_pow]
  norm_num only [pow_one, mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_neg, ← T_add, mul_one,
    neg_neg, T_zero, Nat.cast_ofNat, add_sub_cancel_right]
  abel

/-- The Hopf link with two positive crossings and the colour `2`:
`1 + A ^ (-4) + A ^ (-8) + A ^ (-12)`, which is `A ^ (-6)` times `A ^ 6 + A ^ 2 + A ^ (-2) +
A ^ (-6)`. -/
theorem coloredJones_hopf_two :
    coloredJones Example.hopf Example.hopfOrientation 2 = 1 + T (-4) + T (-8) + T (-12) := by
  rw [coloredJones_two, CableWitness.writhe_values.2.2.1,
    CableWitness.card_component_values.2.2.1, CableWitness.kauffmanBracket_hopf_cable_one]
  have h2 : (((-(isUnit_T (R := ℤ) 1).unit⁻¹ ^ 3) ^ (2 : ℤ) : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = T (-6) := by
    rw [zpow_ofNat, neg_sq, ← pow_mul, Units.val_pow_eq_pow_val, inv_unit_T, T_pow]
    norm_num
  rw [h2]
  norm_num only [pow_one, mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_neg, ← T_add, mul_one,
    neg_neg, T_zero, Nat.cast_ofNat, neg_sq, one_pow]
  abel

/-- The Hopf link with two negative crossings and the colour `2`:
`1 + A ^ 4 + A ^ 8 + A ^ 12`. -/
theorem coloredJones_hopf_two_neg :
    coloredJones Example.hopf Example.hopfOrientationNeg 2 = 1 + T 4 + T 8 + T 12 := by
  rw [coloredJones_two, CableWitness.writhe_values.2.2.2.1,
    CableWitness.card_component_values.2.2.1, CableWitness.kauffmanBracket_hopf_cable_one]
  have h2 : (((-(isUnit_T (R := ℤ) 1).unit⁻¹ ^ 3) ^ (-2 : ℤ) : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = T 6 := by
    rw [zpow_neg, zpow_ofNat, neg_sq, ← pow_mul, inv_pow, inv_inv, Units.val_pow_eq_pow_val,
      IsUnit.unit_spec, T_pow]
    norm_num
  rw [h2]
  norm_num only [pow_one, mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_neg, ← T_add, mul_one,
    neg_neg, T_zero, Nat.cast_ofNat, neg_sq, one_pow]
  abel

/-- The right-handed trefoil and the colour `2`: `A ^ 2 + A ^ (-2)` times its Jones polynomial
`v + v ^ 3 - v ^ 4` in `v = A ^ (-4)`. -/
theorem coloredJones_trefoilRight_two :
    coloredJones Example.trefoilRight Example.trefoilRightOrientation 2 =
      (T 2 + T (-2)) * (T (-4) + T (-12) - T (-16)) := by
  rw [coloredJones_two, CableWitness.writhe_values.2.2.2.2.2,
    CableWitness.card_component_values.2.2.2.2, CableWitness.kauffmanBracket_trefoilRight_cable_one]
  have h3 : (((-(isUnit_T (R := ℤ) 1).unit⁻¹ ^ 3) ^ (3 : ℤ) : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = -T (-9) := by
    rw [zpow_ofNat, Odd.neg_pow (by decide), ← pow_mul, Units.val_neg, Units.val_pow_eq_pow_val,
      inv_unit_T, T_pow]
    norm_num
  rw [h3]
  norm_num only [pow_one, mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_neg, ← T_add, mul_one,
    neg_neg, T_zero, Nat.cast_ofNat]
  abel

/-- The left-handed trefoil and the colour `2`: `A ^ 2 + A ^ (-2)` times its Jones polynomial
`v ^ (-1) + v ^ (-3) - v ^ (-4)` in `v = A ^ (-4)`. -/
theorem coloredJones_trefoilLeft_two :
    coloredJones Example.trefoilLeft Example.trefoilLeftOrientation 2 =
      (T 2 + T (-2)) * (T 4 + T 12 - T 16) := by
  rw [coloredJones_two, CableWitness.writhe_values.2.2.2.2.1,
    CableWitness.card_component_values.2.2.2.1, CableWitness.kauffmanBracket_trefoilLeft_cable_one]
  have h3 : (((-(isUnit_T (R := ℤ) 1).unit⁻¹ ^ 3) ^ (-3 : ℤ) : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = -T 9 := by
    rw [zpow_neg, zpow_ofNat, Odd.neg_pow (by decide), ← pow_mul, inv_neg, inv_pow, inv_inv,
      Units.val_neg, Units.val_pow_eq_pow_val, IsUnit.unit_spec, T_pow]
    norm_num
  rw [h3]
  norm_num only [pow_one, mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_neg, ← T_add, mul_one,
    neg_neg, T_zero, Nat.cast_ofNat]
  abel

/-! ### The colour `2`, the Kauffman bracket and the Jones polynomial -/

/-- The colour `2` on every diagram: for a diagram `D` with writhe `w` and `k` components,
`(-A ^ (-3)) ^ w * (-1) ^ k` times the Kauffman bracket of `D` itself. -/
theorem coloredJones_two_eq_kauffmanBracket (D : PD) (o : D.Orientation) :
    coloredJones D o 2 =
      (((-(isUnit_T (R := ℤ) 1).unit⁻¹ ^ 3) ^ D.writhe o : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) *
        (-1) ^ Fintype.card D.Component * kauffmanBracket D := by
  rw [coloredJones_two, kauffmanBracket_eq_of_iso D.cable_one_iso]

/-- The unit `(-A ^ (-3)) ^ w` of the ring of Laurent polynomials is
`(-1) ^ |w| * A ^ (-3 * w)`. -/
theorem neg_inv_unit_T_pow_three_zpow (w : ℤ) :
    (((-(isUnit_T (R := ℤ) 1).unit⁻¹ ^ 3) ^ w : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) =
      (-1) ^ w.natAbs * T (-3 * w) := by
  have h3 : (((isUnit_T (R := ℤ) 1).unit⁻¹ ^ 3 : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = T (-3) := by
    rw [Units.val_pow_eq_pow_val, inv_unit_T, T_pow]
    norm_num
  have h3' : ((((isUnit_T (R := ℤ) 1).unit⁻¹ ^ 3)⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = T 3 := by
    rw [inv_pow, inv_inv, Units.val_pow_eq_pow_val, IsUnit.unit_spec, T_pow]
    norm_num
  obtain ⟨m, rfl | rfl⟩ := w.eq_nat_or_neg
  · rw [zpow_natCast, Units.val_pow_eq_pow_val, Units.val_neg, h3, neg_pow, T_pow,
      Int.natAbs_natCast]
    congr 2
    ring
  · rw [zpow_neg, zpow_natCast, ← inv_pow, inv_neg, Units.val_pow_eq_pow_val, Units.val_neg, h3',
      neg_pow, T_pow, Int.natAbs_neg, Int.natAbs_natCast]
    congr 2
    ring

/-- The colour `2` and the Jones polynomial: on a diagram with `k` components, at least one, the
colour `2` is `(-1) ^ (k + 1) * (A ^ 2 + A ^ (-2))` times the Jones polynomial with `A ^ (-2)` put
for its variable `t ^ (1 / 2)`. -/
theorem coloredJones_two_eq_mul_eval₂_jones (D : PD) (o : D.Orientation)
    (h : 0 < D.numCrossings ∨ 0 < D.loops) :
    coloredJones D o 2 =
      (-1) ^ (Fintype.card D.Component + 1) * ((T 2 + T (-2)) *
        eval₂ (Int.castRingHom ℤ[T;T⁻¹]) (isUnit_T (-2)).unit (jones D o)) := by
  have hj : (-T 2 - T (-2)) * eval₂ (Int.castRingHom ℤ[T;T⁻¹]) (isUnit_T (-2)).unit (jones D o) =
      (-1) ^ (D.writhe o).natAbs * T (-3 * D.writhe o) * kauffmanBracket D :=
    delta_mul_eval₂_jonesSum D o h
  rw [coloredJones_two_eq_kauffmanBracket, neg_inv_unit_T_pow_three_zpow,
    mul_right_comm ((-1) ^ (D.writhe o).natAbs * T (-3 * D.writhe o)), ← hj]
  ring

/-- For a diagram of a knot the colour `2` is `A ^ 2 + A ^ (-2)` times the Jones polynomial with
`A ^ (-2)` put for `t ^ (1 / 2)`. -/
theorem coloredJones_two_eq_mul_eval₂_jones_of_card_eq_one (D : PD) (o : D.Orientation)
    (h : 0 < D.numCrossings ∨ 0 < D.loops) (hk : Fintype.card D.Component = 1) :
    coloredJones D o 2 =
      (T 2 + T (-2)) * eval₂ (Int.castRingHom ℤ[T;T⁻¹]) (isUnit_T (-2)).unit (jones D o) := by
  rw [coloredJones_two_eq_mul_eval₂_jones D o h, hk]
  norm_num

/-! ### The mirror image -/

/-- The mirror image: with an orientation of the mirror image that has the directions of the
orientation of the diagram, the coloured Jones polynomials of the mirror image are those of the
diagram with `A⁻¹` put for `A`. -/
theorem coloredJones_mirror (D : PD) (o : D.Orientation) (o' : D.mirror.Orientation)
    (h : o'.out = o.out) (n : ℕ) :
    coloredJones D.mirror o' n = invert (coloredJones D o n) :=
  coloredJonesSum_unit_T_mirror D o o' h n

/-! ### Closed braids: the polynomials of braid words -/

/-- The unknot as the closure of the braid with one strand: for every colour `N ≥ 1` the
coloured Jones polynomial is the polynomial `ColoredJones.unnormalized` of the empty word for
the representation of dimension `N`, with `A⁻¹` put for its variable `q ^ (1 / 4)`. -/
theorem coloredJones_closureDiagram_unknotWord
    (o : (Braid.closureDiagram Braid.ClosureDiagramSanity.unknotWord).Orientation) (N : ℕ)
    (hN : 1 ≤ N) :
    coloredJones (Braid.closureDiagram Braid.ClosureDiagramSanity.unknotWord) o N =
      invert (ColoredJones.unnormalized N 1 Braid.ClosureDiagramSanity.unknotWord) := by
  have hu : ColoredJones.unnormalized N 1 Braid.ClosureDiagramSanity.unknotWord =
      ∑ i ∈ Finset.range N, T (2 * ((N : ℤ) - 1 - 2 * (i : ℤ))) := by
    rw [ColoredJones.unnormalized_of_ne_zero _ one_ne_zero, Braid.ClosureDiagramSanity.unknotWord,
      ColoredJones.normalized_unknot N hN, mul_one, QuantumGroup.qInt_natCast]
    exact Finset.sum_congr rfl fun i _ => ColoredJones.val_v_zpow _
  rw [coloredJones_of_numCrossings_eq_zero _ o
      Braid.ClosureDiagramSanity.closureDiagram_unknotWord.1 N,
    Braid.ClosureDiagramSanity.closureDiagram_unknotWord.2.1, pow_one, hu, map_sum,
    ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i + 1 ≤ N := Finset.mem_range.1 hi
  rw [invert_T, Nat.cast_sub (by omega), Nat.cast_sub hN]
  congr 1
  push_cast
  ring

section BraidValues

open ColoredJones

/-- A sum over the colourings of two strands by two colours, written out. -/
private theorem sum_two_strands (f : (Fin 2 → Fin 2) → ℤ[T;T⁻¹]) :
    ∑ x, f x = f ![0, 0] + f ![0, 1] + (f ![1, 0] + f ![1, 1]) := by
  rw [← Equiv.sum_comp (⟨fun p => ![p.1, p.2], fun x => (x 0, x 1), fun _ => rfl,
    fun x => by funext i; fin_cases i <;> rfl⟩ : Fin 2 × Fin 2 ≃ (Fin 2 → Fin 2)) f]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two]
  rfl

/-- A sum over the colourings of three strands by two colours, written out. -/
private theorem sum_three_strands (f : (Fin 3 → Fin 2) → ℤ[T;T⁻¹]) :
    ∑ x, f x = f ![0, 0, 0] + f ![0, 0, 1] + (f ![0, 1, 0] + f ![0, 1, 1]) +
      (f ![1, 0, 0] + f ![1, 0, 1] + (f ![1, 1, 0] + f ![1, 1, 1])) := by
  rw [← Equiv.sum_comp (⟨fun p => ![p.1, p.2.1, p.2.2], fun x => (x 0, x 1, x 2), fun _ => rfl,
    fun x => by funext i; fin_cases i <;> rfl⟩ : Fin 2 × Fin 2 × Fin 2 ≃ (Fin 3 → Fin 2)) f]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two]
  rfl

/-- The entries of the braiding operator for the dimension `2`. -/
private theorem rPlus_two_entries (c d a b : Fin 2) :
    rPlus 2 (c, d) (a, b) =
      ![![![![T (-1), 0], ![0, 0]], ![![0, 0], ![T 1, 0]]],
        ![![![0, T 1], ![T (-1) - T 3, 0]], ![![0, 0], ![0, T (-1)]]]] c d a b := by
  fin_cases c <;> fin_cases d <;> fin_cases a <;> fin_cases b <;>
    simp [rPlus, bPlus, fPlus, braceFactorial, brace, QuantumGroup.qBinomial_self]
  all_goals
    simp only [sub_mul, ← T_add]
    norm_num

/-- The entries of the inverse braiding operator for the dimension `2`. -/
private theorem rMinus_two_entries (c d a b : Fin 2) :
    rMinus 2 (c, d) (a, b) =
      ![![![![T 1, 0], ![0, 0]], ![![0, T 1 - T (-3)], ![T (-1), 0]]],
        ![![![0, T (-1)], ![0, 0]], ![![0, 0], ![0, T 1]]]] c d a b := by
  fin_cases c <;> fin_cases d <;> fin_cases a <;> fin_cases b <;>
    simp [rMinus, bMinus, fMinus, braceFactorial, brace, QuantumGroup.qBinomial_self]
  all_goals
    simp only [sub_mul, ← T_add]
    norm_num

/-- The polynomial of the braid word of the Hopf link for the dimension `2`. -/
private theorem normalized_hopfWord :
    ColoredJones.normalized 2 2 [(0, true), (0, true)] = T 2 + T 10 := by
  simp [normalized_eq_brokenTrace _ two_ne_zero, brokenTrace, braidMatrix, YangBaxter.wordMatrix,
    YangBaxter.letterMatrix, wordExponent, Matrix.mul_apply, sum_two_strands]
  simp only [rPlus_two_entries, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, mul_zero, zero_mul, add_zero, zero_add,
    mul_add, add_mul, mul_sub, sub_mul, ← T_add]
  norm_num <;> ring

/-- The polynomial of the braid word of the right-handed trefoil for the dimension `2`. -/
private theorem normalized_trefoilWord :
    ColoredJones.normalized 2 2 [(0, true), (0, true), (0, true)] = T 4 + T 12 - T 16 := by
  simp [normalized_eq_brokenTrace _ two_ne_zero, brokenTrace, braidMatrix, YangBaxter.wordMatrix,
    YangBaxter.letterMatrix, wordExponent, Matrix.mul_apply, sum_two_strands]
  simp only [rPlus_two_entries, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, mul_zero, zero_mul, add_zero, zero_add,
    mul_add, add_mul, mul_sub, sub_mul, ← T_add]
  norm_num <;> ring

/-- The polynomial of the braid word of the left-handed trefoil for the dimension `2`. -/
private theorem normalized_leftTrefoilWord :
    ColoredJones.normalized 2 2 [(0, false), (0, false), (0, false)] =
      T (-4) + T (-12) - T (-16) := by
  simp [normalized_eq_brokenTrace _ two_ne_zero, brokenTrace, braidMatrix, YangBaxter.wordMatrix,
    YangBaxter.letterMatrix, wordExponent, Matrix.mul_apply, sum_two_strands]
  simp only [rMinus_two_entries, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, mul_zero, zero_mul, add_zero, zero_add,
    mul_add, add_mul, mul_sub, sub_mul, ← T_add]
  norm_num <;> ring

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
/-- The polynomial of the braid word of the figure-eight knot for the dimension `2`. -/
private theorem normalized_figureEightWord :
    ColoredJones.normalized 2 3 [(0, true), (1, false), (0, true), (1, false)] =
      T 8 - T 4 + 1 - T (-4) + T (-8) := by
  simp (decide := true) [normalized_eq_brokenTrace _ three_ne_zero, brokenTrace, braidMatrix,
    YangBaxter.wordMatrix, YangBaxter.letterMatrix, wordExponent, ↓Matrix.mul_apply,
    ↓sum_three_strands, Fin.sum_univ_succ, Fin.prod_univ_succ, ColoredJones.val_v_zpow]
  simp only [rPlus_two_entries, rMinus_two_entries, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, mul_zero, zero_mul, add_zero, zero_add]
  norm_num only [mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_neg, T_pow, ← T_add, mul_one,
    one_mul, neg_neg, T_zero, Nat.cast_ofNat] <;> ring

end BraidValues

/-- The Hopf link as the closure of the square of the generator on two strands: the colour `2`
is the polynomial `ColoredJones.unnormalized` of the word for the dimension `2`, with `A⁻¹` put
for its variable. -/
theorem coloredJones_closureDiagram_hopfWord :
    coloredJones (Braid.closureDiagram Braid.ClosureDiagramSanity.hopfWord)
        (Braid.closureOrientation Braid.ClosureDiagramSanity.hopfWord) 2 =
      invert (ColoredJones.unnormalized 2 2 Braid.ClosureDiagramSanity.hopfWord) := by
  have hk : Fintype.card (Braid.closureDiagram Braid.ClosureDiagramSanity.hopfWord).Component
      = 2 := by
    rw [PD.card_component]
    exact Braid.ClosureDiagramSanity.closureDiagram_hopfWord.2.2.1
  have hu : ColoredJones.unnormalized 2 2 Braid.ClosureDiagramSanity.hopfWord =
      (T 2 + T (-2)) * (T 2 + T 10) := by
    have hq : QuantumGroup.qInt ColoredJones.v ((2 : ℕ) : ℤ) = T 2 + T (-2) := by
      rw [QuantumGroup.qInt_natCast, Finset.sum_range_succ, Finset.sum_range_one,
        ColoredJones.val_v_zpow, ColoredJones.val_v_zpow]
      norm_num
    rw [ColoredJones.unnormalized_of_ne_zero _ two_ne_zero,
      Braid.ClosureDiagramSanity.hopfWord, normalized_hopfWord, hq]
  have h2 : (((-(isUnit_T (R := ℤ) 1).unit⁻¹ ^ 3) ^ (2 : ℤ) : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = T (-6) := by
    rw [zpow_ofNat, neg_sq, ← pow_mul, Units.val_pow_eq_pow_val, inv_unit_T, T_pow]
    norm_num
  rw [coloredJones_two_eq_kauffmanBracket,
    Braid.ClosureDiagramSanity.closureDiagram_hopfWord.2.2.2.2, hk,
    kauffmanBracket_eq_of_iso Braid.ClosureDiagramSanity.closureDiagram_hopfWord_iso,
    KauffmanBracketSanity.kauffmanBracket_hopf, hu, h2]
  simp only [map_add, map_mul, invert_T]
  norm_num only [pow_one, mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_neg, ← T_add, mul_one,
    neg_neg, T_zero, Nat.cast_ofNat, neg_sq, one_pow]
  abel

/-- The right-handed trefoil as the closure of the cube of the generator on two strands: the
colour `2` is the polynomial `ColoredJones.unnormalized` of the braid word for the representation
of dimension `2`, with `A⁻¹` put for its variable `q ^ (1 / 4)`. -/
theorem coloredJones_closureDiagram_trefoilWord :
    coloredJones (Braid.closureDiagram Braid.ClosureDiagramSanity.trefoilWord)
        (Braid.closureOrientation Braid.ClosureDiagramSanity.trefoilWord) 2 =
      invert (ColoredJones.unnormalized 2 2 Braid.ClosureDiagramSanity.trefoilWord) := by
  have hk : Fintype.card (Braid.closureDiagram Braid.ClosureDiagramSanity.trefoilWord).Component
      = 1 := by
    rw [PD.card_component]
    exact Braid.ClosureDiagramSanity.closureDiagram_trefoilWord.2.2.1
  have hu : ColoredJones.unnormalized 2 2 Braid.ClosureDiagramSanity.trefoilWord =
      T 2 + T 6 + T 10 - T 18 := by
    have hq : QuantumGroup.qInt ColoredJones.v ((2 : ℕ) : ℤ) = T 2 + T (-2) := by
      rw [QuantumGroup.qInt_natCast, Finset.sum_range_succ, Finset.sum_range_one,
        ColoredJones.val_v_zpow, ColoredJones.val_v_zpow]
      norm_num
    rw [ColoredJones.unnormalized_of_ne_zero _ two_ne_zero,
      show ColoredJones.normalized 2 2 Braid.ClosureDiagramSanity.trefoilWord =
        T 4 + T 12 - T 16 from normalized_trefoilWord, hq]
    norm_num only [mul_add, add_mul, mul_sub, sub_mul, ← T_add]
    abel
  have h3 : (((-(isUnit_T (R := ℤ) 1).unit⁻¹ ^ 3) ^ (3 : ℤ) : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = -T (-9) := by
    rw [zpow_ofNat, Odd.neg_pow (by decide), ← pow_mul, Units.val_neg, Units.val_pow_eq_pow_val,
      inv_unit_T, T_pow]
    norm_num
  rw [coloredJones_two_eq_kauffmanBracket, Braid.ClosureDiagramSanity.writhe_trefoilWord.1, hk,
    Braid.ClosureDiagramSanity.kauffmanBracket_trefoilWord, hu, h3]
  simp only [map_add, map_sub, invert_T]
  norm_num only [pow_one, mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_neg, ← T_add, mul_one,
    neg_neg, T_zero, Nat.cast_ofNat]
  abel

/-- The left-handed trefoil as the closure of the cube of the inverse of the generator: again
the colour `2` is the polynomial `ColoredJones.unnormalized` of the word with `A⁻¹` put for its
variable. -/
theorem coloredJones_closureDiagram_leftTrefoilWord :
    coloredJones (Braid.closureDiagram Braid.ClosureDiagramSanity.leftTrefoilWord)
        (Braid.closureOrientation Braid.ClosureDiagramSanity.leftTrefoilWord) 2 =
      invert (ColoredJones.unnormalized 2 2 Braid.ClosureDiagramSanity.leftTrefoilWord) := by
  have hk : Fintype.card
      (Braid.closureDiagram Braid.ClosureDiagramSanity.leftTrefoilWord).Component = 1 := by
    decide
  have hu : ColoredJones.unnormalized 2 2 Braid.ClosureDiagramSanity.leftTrefoilWord =
      (T 2 + T (-2)) * (T (-4) + T (-12) - T (-16)) := by
    have hq : QuantumGroup.qInt ColoredJones.v ((2 : ℕ) : ℤ) = T 2 + T (-2) := by
      rw [QuantumGroup.qInt_natCast, Finset.sum_range_succ, Finset.sum_range_one,
        ColoredJones.val_v_zpow, ColoredJones.val_v_zpow]
      norm_num
    rw [ColoredJones.unnormalized_of_ne_zero _ two_ne_zero,
      Braid.ClosureDiagramSanity.leftTrefoilWord, normalized_leftTrefoilWord, hq]
  have h3 : (((-(isUnit_T (R := ℤ) 1).unit⁻¹ ^ 3) ^ (-3 : ℤ) : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = -T 9 := by
    rw [zpow_neg, zpow_ofNat, Odd.neg_pow (by decide), ← pow_mul, inv_neg, inv_pow, inv_inv,
      Units.val_neg, Units.val_pow_eq_pow_val, IsUnit.unit_spec, T_pow]
    norm_num
  rw [coloredJones_two_eq_kauffmanBracket, Braid.ClosureDiagramSanity.writhe_trefoilWord.2, hk,
    Braid.ClosureDiagramSanity.kauffmanBracket_leftTrefoilWord, hu, h3]
  simp only [map_add, map_sub, map_mul, invert_T]
  norm_num only [pow_one, mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_neg, ← T_add, mul_one,
    neg_neg, T_zero, Nat.cast_ofNat]
  abel

/-- The figure-eight knot as the closure of `σ₀ σ₁⁻¹ σ₀ σ₁⁻¹` on three strands, a word with
letters of both signs: the colour `2` is the polynomial `ColoredJones.unnormalized` of the word
with `A⁻¹` put for its variable. -/
theorem coloredJones_closureDiagram_figureEightWord :
    coloredJones (Braid.closureDiagram Braid.ClosureDiagramSanity.figureEightWord)
        (Braid.closureOrientation Braid.ClosureDiagramSanity.figureEightWord) 2 =
      invert (ColoredJones.unnormalized 2 3 Braid.ClosureDiagramSanity.figureEightWord) := by
  have hk : Fintype.card
      (Braid.closureDiagram Braid.ClosureDiagramSanity.figureEightWord).Component = 1 := by
    rw [PD.card_component]
    exact Braid.ClosureDiagramSanity.closureDiagram_figureEightWord.2.2.1
  have hu : ColoredJones.unnormalized 2 3 Braid.ClosureDiagramSanity.figureEightWord =
      (T 2 + T (-2)) * (T 8 - T 4 + 1 - T (-4) + T (-8)) := by
    have hq : QuantumGroup.qInt ColoredJones.v ((2 : ℕ) : ℤ) = T 2 + T (-2) := by
      rw [QuantumGroup.qInt_natCast, Finset.sum_range_succ, Finset.sum_range_one,
        ColoredJones.val_v_zpow, ColoredJones.val_v_zpow]
      norm_num
    rw [ColoredJones.unnormalized_of_ne_zero _ three_ne_zero,
      Braid.ClosureDiagramSanity.figureEightWord, normalized_figureEightWord, hq]
  rw [coloredJones_two_eq_kauffmanBracket,
    Braid.ClosureDiagramSanity.closureDiagram_figureEightWord.2.2.2.2, hk,
    Braid.ClosureDiagramSanity.kauffmanBracket_figureEightWord, hu]
  simp only [map_add, map_sub, map_mul, map_one, invert_T, zpow_zero, Units.val_one]
  norm_num only [pow_one, mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_neg, ← T_add, mul_one,
    one_mul, neg_neg, T_zero, Nat.cast_ofNat]
  abel

/-! ### The colour `3` on knots with crossings -/

/-- The right-handed trefoil and the colour `3`: `A ^ 4 + 1 + A ^ (-4)` times
`v ^ 2 + v ^ 5 - v ^ 7 + v ^ 8 - v ^ 9 - v ^ 10 + v ^ 11` in `v = A ^ (-4)`.  The cable with two
copies has `12` crossings. -/
theorem coloredJones_trefoilRight_three :
    coloredJones Example.trefoilRight Example.trefoilRightOrientation 3 =
      (T 4 + 1 + T (-4)) *
        (T (-8) + T (-20) - T (-28) + T (-32) - T (-36) - T (-40) + T (-44)) := by
  have h : kauffmanBracket (Example.trefoilRight.cable fun _ => 2) =
      T (-24) - T (-16) - T (-12) - T (-8) + 1 + T 4 + T 8 + T 12 + T 16 + T 20 :=
    bracketSum_trefoilRight_cable_two
  have h8 : ((((isUnit_T (R := ℤ) 1).unit⁻¹ ^ 8) ^ (3 : ℤ) : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) =
      T (-24) := by
    rw [zpow_ofNat, ← pow_mul, Units.val_pow_eq_pow_val, inv_unit_T, T_pow]
    norm_num
  rw [coloredJones_three _ _ CableWitness.card_component_values.2.2.2.2,
    CableWitness.writhe_values.2.2.2.2.2, h8, h]
  norm_num only [pow_one, mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_neg, ← T_add, mul_one,
    one_mul, neg_neg, T_zero, Nat.cast_ofNat, add_sub_cancel_right]
  abel

/-- The left-handed trefoil and the colour `3`: the value of the right-handed trefoil with `A⁻¹`
put for `A`. -/
theorem coloredJones_trefoilLeft_three :
    coloredJones Example.trefoilLeft Example.trefoilLeftOrientation 3 =
      (T 4 + 1 + T (-4)) * (T 8 + T 20 - T 28 + T 32 - T 36 - T 40 + T 44) := by
  have h : kauffmanBracket (Example.trefoilLeft.cable fun _ => 2) =
      T (-20) + T (-16) + T (-12) + T (-8) + T (-4) + 1 - T 8 - T 12 - T 16 + T 24 :=
    bracketSum_trefoilLeft_cable_two
  have h8 : ((((isUnit_T (R := ℤ) 1).unit⁻¹ ^ 8) ^ (-3 : ℤ) : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) =
      T 24 := by
    rw [zpow_neg, zpow_ofNat, ← pow_mul, inv_pow, inv_inv, Units.val_pow_eq_pow_val,
      IsUnit.unit_spec, T_pow]
    norm_num
  rw [coloredJones_three _ _ CableWitness.card_component_values.2.2.2.1,
    CableWitness.writhe_values.2.2.2.2.1, h8, h]
  norm_num only [pow_one, mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_neg, ← T_add, mul_one,
    one_mul, neg_neg, T_zero, Nat.cast_ofNat, add_sub_cancel_right]
  abel

/-- The figure-eight knot and the colour `3`: `A ^ 4 + 1 + A ^ (-4)` times
`v ^ 6 - v ^ 5 - v ^ 4 + 2 * v ^ 3 - v ^ 2 - v + 3 - v ^ (-1) - v ^ (-2) + 2 * v ^ (-3) - v ^ (-4)
- v ^ (-5) + v ^ (-6)` in `v = A ^ 4`, a polynomial that does not change when `A⁻¹` is put for
`A`.  The diagram has writhe `0`, and its cable with two copies has `16` crossings. -/
theorem coloredJones_figureEight_three :
    coloredJones Example.figureEight Example.figureEightOrientation 3 =
      (T 4 + 1 + T (-4)) *
        (T 24 - T 20 - T 16 + 2 * T 12 - T 8 - T 4 + 3 - T (-4) - T (-8) + 2 * T (-12) - T (-16) -
          T (-20) + T (-24)) := by
  have h : kauffmanBracket (Example.figureEight.cable fun _ => 2) =
      T (-28) - T (-20) + T (-4) + 2 + T 4 - T 20 + T 28 :=
    bracketSum_figureEight_cable_two
  have hw : Example.figureEight.writhe Example.figureEightOrientation = 0 := by decide
  have hk : Fintype.card Example.figureEight.Component = 1 := by decide
  rw [coloredJones_three _ _ hk, hw, h, zpow_zero, Units.val_one, one_mul, two_mul, two_mul,
    show (3 : ℤ[T;T⁻¹]) = 1 + 1 + 1 by norm_num]
  simp only [mul_add, add_mul, mul_sub, ← T_add, mul_one, one_mul]
  norm_num only [T_zero]
  ring

/-- The right-handed trefoil as the closure of the cube of the generator on two strands, with the
colour `3`: the polynomial `ColoredJones.unnormalized` of the braid word for the representation
of dimension `3`, with `A⁻¹` put for its variable `q ^ (1 / 4)`.  Here the cabling side is the
bracket of a diagram with `12` crossings and the other side a trace over a space of dimension
`9`. -/
theorem coloredJones_closureDiagram_trefoilWord_three :
    coloredJones (Braid.closureDiagram Braid.ClosureDiagramSanity.trefoilWord)
        (Braid.closureOrientation Braid.ClosureDiagramSanity.trefoilWord) 3 =
      invert (ColoredJones.unnormalized 3 2 Braid.ClosureDiagramSanity.trefoilWord) := by
  have hk : Fintype.card (Braid.closureDiagram Braid.ClosureDiagramSanity.trefoilWord).Component
      = 1 := by
    rw [PD.card_component]
    exact Braid.ClosureDiagramSanity.closureDiagram_trefoilWord.2.2.1
  have hu : ColoredJones.unnormalized 3 2 Braid.ClosureDiagramSanity.trefoilWord =
      (T 4 + 1 + T (-4)) * (T 8 + T 20 - T 28 + T 32 - T 36 - T 40 + T 44) := by
    have hq : QuantumGroup.qInt ColoredJones.v ((3 : ℕ) : ℤ) = T 4 + 1 + T (-4) := by
      rw [QuantumGroup.qInt_natCast, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_one, ColoredJones.val_v_zpow, ColoredJones.val_v_zpow,
        ColoredJones.val_v_zpow]
      norm_num
    rw [ColoredJones.unnormalized_of_ne_zero _ two_ne_zero,
      Braid.ClosureDiagramSanity.trefoilWord, ColoredJones.normalized_three_trefoil, hq]
  have h : kauffmanBracket
      ((Braid.closureDiagram Braid.ClosureDiagramSanity.trefoilWord).cable fun _ => 2) =
      T (-24) - T (-16) - T (-12) - T (-8) + 1 + T 4 + T 8 + T 12 + T 16 + T 20 :=
    bracketSum_closureDiagram_cube_cable_two
  have h8 : ((((isUnit_T (R := ℤ) 1).unit⁻¹ ^ 8) ^ (3 : ℤ) : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) =
      T (-24) := by
    rw [zpow_ofNat, ← pow_mul, Units.val_pow_eq_pow_val, inv_unit_T, T_pow]
    norm_num
  rw [coloredJones_three _ _ hk, Braid.ClosureDiagramSanity.writhe_trefoilWord.1, h8, h, hu]
  simp only [map_add, map_sub, map_mul, map_one, invert_T]
  norm_num only [pow_one, mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_neg, ← T_add, mul_one,
    one_mul, neg_neg, T_zero, Nat.cast_ofNat, add_sub_cancel_right]
  abel

/-! ### The colour `3` on the Hopf link -/

/-- The Hopf link with two positive crossings and the colour `3`: `A ^ (-16)` times the sum
`A ^ 16 + A ^ 12 + ⋯ + A ^ (-16)` of nine powers of `A`, which belongs to the product `3 * 3`
of the two colours.  Each component is cabled on its own: the cables with two copies of both
components, of one component only and of none enter. -/
theorem coloredJones_hopf_three :
    coloredJones Example.hopf Example.hopfOrientation 3 =
      1 + T (-4) + T (-8) + T (-12) + T (-16) + T (-20) + T (-24) + T (-28) + T (-32) := by
  have hS : Polynomial.Chebyshev.S ℤ[T;T⁻¹] (((3 : ℕ) : ℤ) - 1) = Polynomial.X ^ 2 - 1 := by
    have : (((3 : ℕ) : ℤ) - 1) = 2 := by norm_num
    rw [this, Polynomial.Chebyshev.S_two]
  have h16 : ((((-1 : ℤ[T;T⁻¹]ˣ) ^ (3 - 1) * (isUnit_T (R := ℤ) 1).unit⁻¹ ^ (3 ^ 2 - 1)) ^
      (2 : ℤ) : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = T (-16) := by
    rw [show 3 - 1 = 2 from rfl, show 3 ^ 2 - 1 = 8 from rfl, neg_one_sq, one_mul, zpow_ofNat,
      ← pow_mul, Units.val_pow_eq_pow_val, inv_unit_T, T_pow]
    norm_num
  show ((((-1 : ℤ[T;T⁻¹]ˣ) ^ (3 - 1) * (isUnit_T (R := ℤ) 1).unit⁻¹ ^ (3 ^ 2 - 1)) ^
        Example.hopf.writhe Example.hopfOrientation : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) *
      (-1) ^ ((3 - 1) * Fintype.card Example.hopf.Component) *
      multiBracket Example.hopf
        (fun _ => Polynomial.Chebyshev.S ℤ[T;T⁻¹] (((3 : ℕ) : ℤ) - 1)) = _
  rw [hS, MultiBracketSanity.multiBracket_hopf_chebyshev_two, CableWitness.writhe_values.2.2.1,
    CableWitness.card_component_values.2.2.1, h16, show (3 - 1) * 2 = 2 * 2 from rfl, pow_mul,
    neg_one_sq, one_pow, mul_one]
  simp only [mul_add, ← T_add, mul_one]
  norm_num only [T_zero]

/-- The Hopf link with two negative crossings and the colour `3`: `A ^ 16` times the same sum
of nine powers of `A`. -/
theorem coloredJones_hopf_three_neg :
    coloredJones Example.hopf Example.hopfOrientationNeg 3 =
      1 + T 4 + T 8 + T 12 + T 16 + T 20 + T 24 + T 28 + T 32 := by
  have hS : Polynomial.Chebyshev.S ℤ[T;T⁻¹] (((3 : ℕ) : ℤ) - 1) = Polynomial.X ^ 2 - 1 := by
    have : (((3 : ℕ) : ℤ) - 1) = 2 := by norm_num
    rw [this, Polynomial.Chebyshev.S_two]
  have h16 : ((((-1 : ℤ[T;T⁻¹]ˣ) ^ (3 - 1) * (isUnit_T (R := ℤ) 1).unit⁻¹ ^ (3 ^ 2 - 1)) ^
      (-2 : ℤ) : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = T 16 := by
    rw [show 3 - 1 = 2 from rfl, show 3 ^ 2 - 1 = 8 from rfl, neg_one_sq, one_mul, zpow_neg,
      zpow_ofNat, ← pow_mul, inv_pow, inv_inv, Units.val_pow_eq_pow_val, IsUnit.unit_spec, T_pow]
    norm_num
  show ((((-1 : ℤ[T;T⁻¹]ˣ) ^ (3 - 1) * (isUnit_T (R := ℤ) 1).unit⁻¹ ^ (3 ^ 2 - 1)) ^
        Example.hopf.writhe Example.hopfOrientationNeg : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) *
      (-1) ^ ((3 - 1) * Fintype.card Example.hopf.Component) *
      multiBracket Example.hopf
        (fun _ => Polynomial.Chebyshev.S ℤ[T;T⁻¹] (((3 : ℕ) : ℤ) - 1)) = _
  rw [hS, MultiBracketSanity.multiBracket_hopf_chebyshev_two, CableWitness.writhe_values.2.2.2.1,
    CableWitness.card_component_values.2.2.1, h16, show (3 - 1) * 2 = 2 * 2 from rfl, pow_mul,
    neg_one_sq, one_pow, mul_one]
  simp only [mul_add, ← T_add, mul_one]
  norm_num only [T_zero]
  ring

/-! ### Values of the colour `4` -/

/-- The unknot with one positive crossing and the colour `4`: the value
`A ^ 6 + A ^ 2 + A ^ (-2) + A ^ (-6)` of the round circle.  The cable with three copies has nine
crossings. -/
theorem coloredJones_kink_four :
    coloredJones Example.kink Example.kinkOrientation 4 = T 6 + T 2 + T (-2) + T (-6) := by
  have h3 : kauffmanBracket (Example.kink.cable fun _ => 3) =
      2 * T 1 + 2 * T 5 + T 9 + T 13 + T 17 + T 21 :=
    bracketSum_kink_cable_three
  rw [coloredJones_four _ _ CableWitness.card_component_values.1, CableWitness.writhe_values.1,
    CableWitness.kauffmanBracket_kink_cable_one, h3, zpow_one, Units.val_neg,
    Units.val_pow_eq_pow_val, inv_unit_T, T_pow]
  simp only [two_mul, mul_add, mul_sub, neg_mul, mul_neg, ← T_add]
  norm_num only
  ring

/-- The unknot with one negative crossing and the colour `4`: again
`A ^ 6 + A ^ 2 + A ^ (-2) + A ^ (-6)`. -/
theorem coloredJones_kinkNeg_four :
    coloredJones Example.kinkNeg Example.kinkNegOrientation 4 = T 6 + T 2 + T (-2) + T (-6) := by
  have h3 : kauffmanBracket (Example.kinkNeg.cable fun _ => 3) =
      T (-21) + T (-17) + T (-13) + T (-9) + 2 * T (-5) + 2 * T (-1) :=
    bracketSum_kinkNeg_cable_three
  rw [coloredJones_four _ _ CableWitness.card_component_values.2.1,
    CableWitness.writhe_values.2.1, CableWitness.kauffmanBracket_kinkNeg_cable_one, h3,
    zpow_neg_one, inv_neg, inv_pow, inv_inv, Units.val_neg, Units.val_pow_eq_pow_val,
    IsUnit.unit_spec, T_pow]
  simp only [two_mul, mul_add, mul_sub, neg_mul, mul_neg, ← T_add]
  norm_num only
  ring

/-- The right-handed trefoil and the colour `4`: `A ^ 6 + A ^ 2 + A ^ (-2) + A ^ (-6)` times
`v ^ 3 + v ^ 7 - v ^ 10 + v ^ 11 - v ^ 13 - v ^ 14 + v ^ 15 - v ^ 17 + v ^ 19 + v ^ 20 - v ^ 21`
in `v = A ^ (-4)`.  The cable with three copies has `27` crossings. -/
theorem coloredJones_trefoilRight_four :
    coloredJones Example.trefoilRight Example.trefoilRightOrientation 4 =
      (T 6 + T 2 + T (-2) + T (-6)) *
        (T (-12) + T (-28) - T (-40) + T (-44) - T (-52) - T (-56) + T (-60) - T (-68) +
          T (-76) + T (-80) - T (-84)) := by
  have h3 : kauffmanBracket (Example.trefoilRight.cable fun _ => 3) =
      -T (-45) + T (-37) + T (-33) + T (-29) - T (-17) - T (-13) - 3 * T (-9) - T (-5) +
        T (-1) + 2 * T 3 + 2 * T 7 + T 15 + T 19 + T 23 + T 27 + T 31 + T 35 + T 39 :=
    bracketSum_trefoilRight_cable_three
  have h15 : (((-(isUnit_T (R := ℤ) 1).unit⁻¹ ^ 15) ^ (3 : ℤ) : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) =
      -T (-45) := by
    rw [zpow_ofNat, Odd.neg_pow (by decide), ← pow_mul, Units.val_neg, Units.val_pow_eq_pow_val,
      inv_unit_T, T_pow]
    norm_num
  have e2 : ∀ a b : ℤ, (T a : ℤ[T;T⁻¹]) * (2 * T b) = 2 * T (a + b) := fun a b => by
    rw [mul_left_comm, ← T_add]
  have e3 : ∀ a b : ℤ, (T a : ℤ[T;T⁻¹]) * (3 * T b) = 3 * T (a + b) := fun a b => by
    rw [mul_left_comm, ← T_add]
  rw [coloredJones_four _ _ CableWitness.card_component_values.2.2.2.2,
    CableWitness.writhe_values.2.2.2.2.2, CableWitness.kauffmanBracket_trefoilRight_cable_one,
    h3, h15]
  simp only [mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_neg, ← T_add, e2, e3]
  norm_num only
  ring

/-- The left-handed trefoil and the colour `4`: the value of the right-handed trefoil with `A⁻¹`
put for `A`. -/
theorem coloredJones_trefoilLeft_four :
    coloredJones Example.trefoilLeft Example.trefoilLeftOrientation 4 =
      (T 6 + T 2 + T (-2) + T (-6)) *
        (T 12 + T 28 - T 40 + T 44 - T 52 - T 56 + T 60 - T 68 + T 76 + T 80 - T 84) := by
  have h3 : kauffmanBracket (Example.trefoilLeft.cable fun _ => 3) =
      T (-39) + T (-35) + T (-31) + T (-27) + T (-23) + T (-19) + T (-15) + 2 * T (-7) +
        2 * T (-3) + T 1 - T 5 - 3 * T 9 - T 13 - T 17 + T 29 + T 33 + T 37 - T 45 :=
    bracketSum_trefoilLeft_cable_three
  have h15 : (((-(isUnit_T (R := ℤ) 1).unit⁻¹ ^ 15) ^ (-3 : ℤ) : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) =
      -T 45 := by
    rw [zpow_neg, zpow_ofNat, Odd.neg_pow (by decide), ← pow_mul, inv_neg, inv_pow, inv_inv,
      Units.val_neg, Units.val_pow_eq_pow_val, IsUnit.unit_spec, T_pow]
    norm_num
  have e2 : ∀ a b : ℤ, (T a : ℤ[T;T⁻¹]) * (2 * T b) = 2 * T (a + b) := fun a b => by
    rw [mul_left_comm, ← T_add]
  have e3 : ∀ a b : ℤ, (T a : ℤ[T;T⁻¹]) * (3 * T b) = 3 * T (a + b) := fun a b => by
    rw [mul_left_comm, ← T_add]
  rw [coloredJones_four _ _ CableWitness.card_component_values.2.2.2.1,
    CableWitness.writhe_values.2.2.2.2.1, CableWitness.kauffmanBracket_trefoilLeft_cable_one,
    h3, h15]
  simp only [mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_neg, ← T_add, e2, e3]
  norm_num only
  ring

/-- The figure-eight knot and the colour `4`: `A ^ 6 + A ^ 2 + A ^ (-2) + A ^ (-6)` times
`v ^ 12 - v ^ 11 - v ^ 10 + 2 * v ^ 8 - 2 * v ^ 6 + 3 * v ^ 4 - 3 * v ^ 2 + 3 - 3 * v ^ (-2) +
3 * v ^ (-4) - 2 * v ^ (-6) + 2 * v ^ (-8) - v ^ (-10) - v ^ (-11) + v ^ (-12)` in `v = A ^ 4`.
The cable with three copies has `36` crossings. -/
theorem coloredJones_figureEight_four :
    coloredJones Example.figureEight Example.figureEightOrientation 4 =
      (T 6 + T 2 + T (-2) + T (-6)) *
        (T 48 - T 44 - T 40 + 2 * T 32 - 2 * T 24 + 3 * T 16 - 3 * T 8 + 3 - 3 * T (-8) +
          3 * T (-16) - 2 * T (-24) + 2 * T (-32) - T (-40) - T (-44) + T (-48)) := by
  have h1 : kauffmanBracket (Example.figureEight.cable fun _ => 1) = -T (-10) - T 10 :=
    bracketSum_figureEight_cable_one
  have h3 : kauffmanBracket (Example.figureEight.cable fun _ => 3) =
      -T (-54) + T (-46) + T (-42) - T (-34) - T (-22) - T (-18) - 2 * T (-10) - 2 * T 10 -
        T 18 - T 22 - T 34 + T 42 + T 46 - T 54 :=
    bracketSum_figureEight_cable_three
  have hw : Example.figureEight.writhe Example.figureEightOrientation = 0 := by decide
  have hk : Fintype.card Example.figureEight.Component = 1 := by decide
  have e2 : ∀ a b : ℤ, (T a : ℤ[T;T⁻¹]) * (2 * T b) = 2 * T (a + b) := fun a b => by
    rw [mul_left_comm, ← T_add]
  have e3 : ∀ a b : ℤ, (T a : ℤ[T;T⁻¹]) * (3 * T b) = 3 * T (a + b) := fun a b => by
    rw [mul_left_comm, ← T_add]
  rw [coloredJones_four _ _ hk, hw, h1, h3, zpow_zero, Units.val_one, one_mul]
  simp only [mul_add, add_mul, mul_sub, mul_neg, ← T_add, e2, e3]
  norm_num only
  ring

/-! ### A colour on each component -/

/-- The single colour `n` is the diagonal of the polynomials with a colour of its own on every
component: `LinkPoly.coloredJonesOfColors` at the constant family `n`. -/
theorem coloredJones_eq_coloredJonesOfColors (D : PD) (o : D.Orientation) (n : ℕ) :
    coloredJones D o n = coloredJonesOfColors D o fun _ => n := by
  rw [coloredJones_eq_mul_multiBracket]
  unfold coloredJonesOfColors
  rw [prod_zpow_eq_zpow_sum, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    mul_comm (Fintype.card _)]
  rfl

/-! ### The polynomials of a link -/

open scoped Manifold in
/-- The coloured Jones polynomials are invariants of links: two diagrams of isotopic links of the
3-sphere, with any number of components, have the same polynomial for every colour, so it does not
matter which diagram of a link is used. -/
theorem coloredJones_invariant {k : ℕ}
    {K K' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k}
    (hK : K.IsotopicB K') {P P' : PD} {o : P.Orientation} {o' : P'.Orientation}
    (hP : P.IsDiagramOfSphere o K) (hP' : P'.IsDiagramOfSphere o' K') (n : ℕ) :
    coloredJones P o n = coloredJones P' o' n :=
  FurtherNotions.ColouredJones.coloredJones_eq_of_isotopic hK hP hP' n

open scoped Manifold in
/-- The cables of a diagram and the R-matrix of quantum `sl₂` give the same polynomials: on every
diagram of a link with at least one component the polynomial is the quantum integer `[n]`, the
value of the round circle, times `ColoredJones.ofLink`, the coloured Jones polynomial of the link
defined from the braids that close to it. -/
theorem coloredJones_eq_qInt_mul_ofLink {k : ℕ}
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (k + 1)}
    {P : PD} {o : P.Orientation} (hP : P.IsDiagramOfSphere o K) (n : ℕ) :
    coloredJones P o n = QuantumGroup.qInt ColoredJones.v n * ColoredJones.ofLink K n :=
  FurtherNotions.ColouredJones.coloredJones_eq_qInt_mul_ofLink hP n

/-- Every diagram of the unknot of the 3-sphere, with any number of crossings, has the values of
the round circle: `A ^ (2 * (n - 1)) + A ^ (2 * (n - 1) - 4) + ⋯ + A ^ (-2 * (n - 1))`. -/
theorem coloredJones_of_isDiagramOfSphere_unknot {P : PD} {o : P.Orientation}
    (hP : P.IsDiagramOfSphere o Knot.unknot.toSphere) (n : ℕ) :
    coloredJones P o n = ∑ k ∈ Finset.range n, T (2 * ((n : ℤ) - 1) - 4 * (k : ℤ)) := by
  obtain ⟨w₁, w₂, -, -, hD₀, -, -, -⟩ := Braid.exists_unknot_two_curls
  rw [coloredJones_eq_of_isDiagramOfSphere (Knot.Link.IsotopicB.refl _) hP hD₀ n,
    coloredJones_of_numCrossings_eq_zero _ _ rfl n]
  exact pow_one _

/-! ### What the coloured Jones polynomials tell apart -/

/-- The unit `2` of `ZMod 101`, with inverse `51`. -/
def two : (ZMod 101)ˣ := ⟨2, 51, by decide, by decide⟩

/-- The colour `2` tells the right-handed trefoil from the unknot. -/
theorem coloredJones_trefoilRight_ne_unknot (o : Example.unknot.Orientation) :
    coloredJones Example.trefoilRight Example.trefoilRightOrientation 2 ≠
      coloredJones Example.unknot o 2 := by
  rw [coloredJones_trefoilRight_two, coloredJones_unknot_two]
  intro h
  have h2 := congrArg (fun p => eval₂ (Int.castRingHom (ZMod 101)) two p) h
  simp only [map_sub, map_mul, map_add, eval₂_T] at h2
  revert h2
  decide

/-- The colour `2` tells the two trefoils apart. -/
theorem coloredJones_trefoilLeft_ne_trefoilRight :
    coloredJones Example.trefoilLeft Example.trefoilLeftOrientation 2 ≠
      coloredJones Example.trefoilRight Example.trefoilRightOrientation 2 := by
  rw [coloredJones_trefoilLeft_two, coloredJones_trefoilRight_two]
  intro h
  have h2 := congrArg (fun p => eval₂ (Int.castRingHom (ZMod 101)) two p) h
  simp only [map_sub, map_mul, map_add, eval₂_T] at h2
  revert h2
  decide

/-- For a link the coloured Jones polynomials depend on the orientation: the two orientations
of the Hopf link diagram give different values. -/
theorem coloredJones_hopf_two_ne :
    coloredJones Example.hopf Example.hopfOrientation 2 ≠
      coloredJones Example.hopf Example.hopfOrientationNeg 2 := by
  rw [coloredJones_hopf_two, coloredJones_hopf_two_neg]
  intro h
  have h2 := congrArg (fun p => eval₂ (Int.castRingHom (ZMod 101)) two p) h
  simp only [map_add, map_one, eval₂_T] at h2
  revert h2
  decide

end ColoredJonesSanity

end LinkPoly
