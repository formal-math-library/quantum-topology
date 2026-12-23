/-
Tests of the Kauffman multi-bracket as a multilinear map.
-/
import Canon.LinkPoly.MultiBracketMap
import Canon.LinkPoly.MultiBracket.Sanity
import Canon.Lemmas.LinkPoly.ChebyshevFraming

/-!
# Tests of the Kauffman multi-bracket as a multilinear map

* What determines it: on monomials it is the Kauffman bracket of the cable, and it is the only
  multilinear map with these values; its values are those of `LinkPoly.multiBracket`; scalars
  come out of every argument.
* General values: the constant `1` on every component gives `1`, the variable on every component
  gives the Kauffman bracket of the diagram, and on a diagram without crossings the value is the
  product of the values of the polynomials at `δ = -A ^ 2 - A ^ (-2)`.
* Values of the source's kind: the round circle with the Chebyshev polynomial `S_n`; the circle
  with one curl, which is the unknot with the framing `1`, with `z`, with `S_2`, with every `S_n`
  and with the combination `∑ Δ_n S_n` of the Kirby colour; the Hopf link diagram, a circle with
  its meridian, with `S_2` and `S_1`, with `S_n` and `z`, where the meridian multiplies the value
  of the coloured circle by `-A ^ (2 * n + 2) - A ^ (-(2 * n + 2))`, and with `S_2` on both
  components.
* What it is not: it is not evaluation of the polynomials at `δ` when there are crossings, and it
  depends on the framing.
-/

namespace LinkPoly

namespace MultiBracketMapSanity

open Diagram LaurentPolynomial Polynomial MultiBracketSanity

/-! ### What determines the map -/

/-- On monomials the map is the Kauffman bracket of a cable: the component `i` is replaced by
`k i` parallel copies. -/
theorem multiBracketMap_monomial (D : PD) (k : D.Component → ℕ) :
    multiBracketMap D (fun i => (X : ℤ[T;T⁻¹][X]) ^ k i) = kauffmanBracket (D.cable k) :=
  multiBracket_monomial D k

/-- It is the only such map: a multilinear map that sends every family of monomials `z ^ (k i)`
to the Kauffman bracket of the cable with `k i` copies of the component `i` is the
multi-bracket. -/
theorem eq_multiBracketMap_of_monomial (D : PD)
    (M : MultilinearMap ℤ[T;T⁻¹] (fun _ : D.Component => ℤ[T;T⁻¹][X]) ℤ[T;T⁻¹])
    (h : ∀ k : D.Component → ℕ,
      M (fun i => (X : ℤ[T;T⁻¹][X]) ^ k i) = kauffmanBracket (D.cable k)) :
    M = multiBracketMap D :=
  MultilinearMap.ext fun p => eq_multiBracket_of_monomial D M h p

/-- Link with the multi-bracket of the state sums: the values of the map are those of
`LinkPoly.multiBracket`. -/
theorem multiBracketMap_apply (D : PD) (p : D.Component → ℤ[T;T⁻¹][X]) :
    multiBracketMap D p = multiBracket D p :=
  rfl

/-- A Laurent polynomial factor comes out of every argument. -/
theorem multiBracketMap_smul (D : PD) (c : D.Component → ℤ[T;T⁻¹])
    (p : D.Component → ℤ[T;T⁻¹][X]) :
    multiBracketMap D (fun i => c i • p i) = (∏ i, c i) * multiBracketMap D p := by
  rw [MultilinearMap.map_smul_univ, smul_eq_mul]

/-- For a diagram with one component the map is linear in its one argument: the value of a
combination of polynomials is the combination of the values. -/
theorem multiBracketMap_sum_of_card_component_eq_one (D : PD) (h : Fintype.card D.Component = 1)
    {κ : Type*} (s : Finset κ) (a : κ → ℤ[T;T⁻¹]) (q : κ → ℤ[T;T⁻¹][X]) :
    multiBracketMap D (fun _ => ∑ i ∈ s, Polynomial.C (a i) * q i) =
      ∑ i ∈ s, a i * multiBracketMap D fun _ => q i := by
  have : Unique D.Component := (Fintype.card_eq_one_iff_nonempty_unique.1 h).some
  exact multiBracketAt_sum_of_unique (isUnit_T (R := ℤ) 1).unit D s a q

/-! ### General values -/

/-- With the constant polynomial `1` on every component the value is `1`: every component is
removed, and the empty diagram has the bracket `1`. -/
theorem multiBracketMap_one (D : PD) : multiBracketMap D (fun _ => 1) = 1 :=
  multiBracket_one D

/-- With the variable on every component the value is the Kauffman bracket of the diagram. -/
theorem multiBracketMap_X (D : PD) : multiBracketMap D (fun _ => X) = kauffmanBracket D :=
  multiBracket_X D

/-- On a diagram without crossings the value is the product of the values of the polynomials at
`δ = -A ^ 2 - A ^ (-2)`. -/
theorem multiBracketMap_of_numCrossings_eq_zero (D : PD) (h : D.numCrossings = 0)
    (p : D.Component → ℤ[T;T⁻¹][X]) :
    multiBracketMap D p = ∏ i, (p i).eval (-T 2 - T (-2)) :=
  multiBracket_of_numCrossings_eq_zero D h p

/-! ### Values of the source's kind -/

/-- The unknot coloured by a Chebyshev polynomial: on the round circle `S_n` has the value
`(-1) ^ n * (A ^ (2 * n) + A ^ (2 * n - 4) + ⋯ + A ^ (-2 * n))`, that is `(-1) ^ n [n + 1]`. -/
theorem multiBracketMap_unknot_chebyshev (n : ℕ) :
    multiBracketMap Example.unknot (fun _ => Chebyshev.S ℤ[T;T⁻¹] (n : ℤ)) =
      (-1) ^ n * ∑ j ∈ Finset.range (n + 1), T (2 * (n : ℤ) - 4 * (j : ℤ)) :=
  multiBracket_unknot_chebyshev n

/-- The circle with one positive curl and the variable: `-A ^ 3` times the bracket of the round
circle. -/
theorem multiBracketMap_kink_X :
    multiBracketMap Example.kink (fun _ => X) = -T 3 * (-T 2 - T (-2)) :=
  multiBracket_kink_X

/-- On the circle with one positive curl, `S_2 = z ^ 2 - 1` gives `A ^ 8` times its value
`A ^ 4 + 1 + A ^ (-4)` on the round circle. -/
theorem multiBracketMap_kink_sq_sub_one :
    multiBracketMap Example.kink (fun _ => X ^ 2 - 1) = T 8 * (T 4 + 1 + T (-4)) :=
  multiBracket_kink_sq_sub_one

/-- The circle with one positive curl, that is the unknot with the framing `1`, coloured by a
Chebyshev polynomial: the curl multiplies the value
`(-1) ^ n * (A ^ (2 * n) + A ^ (2 * n - 4) + ⋯ + A ^ (-2 * n))` of `S_n` on the round circle by
`(-1) ^ n * A ^ (n ^ 2 + 2 * n)`. -/
theorem multiBracketMap_kink_chebyshev (n : ℕ) :
    multiBracketMap Example.kink (fun _ => Chebyshev.S ℤ[T;T⁻¹] (n : ℤ)) =
      (-1) ^ n * T ((n : ℤ) ^ 2 + 2 * n) *
        ((-1) ^ n * ∑ j ∈ Finset.range (n + 1), T (2 * (n : ℤ) - 4 * (j : ℤ))) :=
  multiBracket_kinkCode_chebyshevS_eq true n

/-- The unknot with the framing `1` coloured by the Kirby colour of a level `r`, before `A` is
made a root of unity: the combination `∑ Δ_n S_n` over `n < r - 1`, where `Δ_n` is the value of
`S_n` on the round circle, gets the value `∑ (-1) ^ n * A ^ (n ^ 2 + 2 * n) * Δ_n ^ 2`. -/
theorem multiBracketMap_kink_kirby (r : ℕ) :
    multiBracketMap Example.kink (fun _ => ∑ n ∈ Finset.range (r - 1),
        Polynomial.C (multiBracketMap Example.unknot fun _ => Chebyshev.S ℤ[T;T⁻¹] (n : ℤ)) *
          Chebyshev.S ℤ[T;T⁻¹] (n : ℤ)) =
      ∑ n ∈ Finset.range (r - 1), (-1) ^ n * T ((n : ℤ) ^ 2 + 2 * n) *
        (multiBracketMap Example.unknot fun _ => Chebyshev.S ℤ[T;T⁻¹] (n : ℤ)) ^ 2 := by
  rw [multiBracketMap_sum_of_card_component_eq_one Example.kink (by decide)]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [multiBracketMap_kink_chebyshev, multiBracketMap_unknot_chebyshev]
  ring

/-- The Hopf link diagram with the Chebyshev polynomials `S_2 = z ^ 2 - 1` on one component and
`S_1 = z` on the other: `-(A ^ 10 + A ^ 6 + A ^ 2 + A ^ (-2) + A ^ (-6) + A ^ (-10))`. -/
theorem multiBracketMap_hopf_chebyshev :
    multiBracketMap Example.hopf
        (fun i => if i = Example.hopf.componentOf ((0 : Fin 2), (0 : ZMod 4)) then X ^ 2 - 1
          else X) =
      -(T 10 + T 6 + T 2 + T (-2) + T (-6) + T (-10)) :=
  multiBracket_hopf_chebyshev

/-- The Hopf link diagram with a Chebyshev polynomial on one component and the variable on the
other, that is a round circle coloured by `S_n` together with a meridian: the value is
`(-1) ^ (n + 1) * (A ^ (4 * n + 2) + A ^ (4 * n - 2) + ⋯ + A ^ (-(4 * n + 2)))`. -/
theorem multiBracketMap_hopf_chebyshev_X (n : ℕ) :
    multiBracketMap Example.hopf
        (fun i => if i = Example.hopf.componentOf ((0 : Fin 2), (0 : ZMod 4))
          then Chebyshev.S ℤ[T;T⁻¹] (n : ℤ) else X) =
      (-1) ^ (n + 1) *
        ∑ j ∈ Finset.range (2 * n + 2), T (2 * (2 * (n : ℤ) + 1) - 4 * (j : ℤ)) :=
  multiBracket_hopfCode_chebyshevS_X n

/-- The same value in the source's form: the meridian of a round circle coloured by `S_n`
multiplies the value of the coloured circle by `-A ^ (2 * n + 2) - A ^ (-(2 * n + 2))`. -/
theorem multiBracketMap_hopf_chebyshev_X_eq_mul_unknot (n : ℕ) :
    multiBracketMap Example.hopf
        (fun i => if i = Example.hopf.componentOf ((0 : Fin 2), (0 : ZMod 4))
          then Chebyshev.S ℤ[T;T⁻¹] (n : ℤ) else X) =
      (-T (2 * (n : ℤ) + 2) - T (-(2 * (n : ℤ) + 2))) *
        multiBracketMap Example.unknot (fun _ => Chebyshev.S ℤ[T;T⁻¹] (n : ℤ)) := by
  rw [multiBracketMap_hopf_chebyshev_X, multiBracketMap_unknot_chebyshev]
  have h : ∑ j ∈ Finset.range (2 * n + 2),
        (T (2 * (2 * (n : ℤ) + 1) - 4 * (j : ℤ)) : ℤ[T;T⁻¹]) =
      (T (2 * (n : ℤ) + 2) + T (-(2 * (n : ℤ) + 2))) *
        ∑ j ∈ Finset.range (n + 1), T (2 * (n : ℤ) - 4 * (j : ℤ)) := by
    rw [show 2 * n + 2 = (n + 1) + (n + 1) by ring, Finset.sum_range_add, add_mul,
      Finset.mul_sum, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [← T_add]
      congr 1
      ring
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [← T_add]
      congr 1
      push_cast
      ring
  rw [h, pow_succ]
  ring

/-- The Hopf link diagram with the Chebyshev polynomial `S_2 = z ^ 2 - 1` on both components:
`A ^ 16 + A ^ 12 + ⋯ + A ^ (-16)`. -/
theorem multiBracketMap_hopf_chebyshev_two :
    multiBracketMap Example.hopf (fun _ => X ^ 2 - 1) =
      T 16 + T 12 + T 8 + T 4 + 1 + T (-4) + T (-8) + T (-12) + T (-16) :=
  multiBracket_hopf_chebyshev_two

/-! ### What the map is not -/

/-- With crossings the map is not the evaluation of the polynomials at `δ`: on the circle with
one positive curl, `z` does not get the value `δ = -A ^ 2 - A ^ (-2)`. -/
theorem multiBracketMap_kink_X_ne :
    multiBracketMap Example.kink (fun _ => X) ≠ (X : ℤ[T;T⁻¹][X]).eval (-T 2 - T (-2)) := by
  rw [multiBracketMap_kink_X, eval_X]
  intro h
  have h2 := congrArg (fun p => LaurentPolynomial.eval₂ (Int.castRingHom (ZMod 101)) two p) h
  simp only [map_sub, map_mul, map_neg, LaurentPolynomial.eval₂_T] at h2
  revert h2
  decide

/-- The map depends on the framing, that is on the diagram and not only on the link: a curl
changes the value on the circle. -/
theorem multiBracketMap_kink_X_ne_unknot_X :
    multiBracketMap Example.kink (fun _ => X) ≠ multiBracketMap Example.unknot (fun _ => X) :=
  multiBracket_kink_X_ne_unknot_X

end MultiBracketMapSanity

end LinkPoly
