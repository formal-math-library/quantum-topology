/-
Tests of the symmetrised Alexander polynomial of an oriented link diagram.
-/
import Canon.LinkPoly.SymmetrizedAlexander
import Canon.LinkPoly.Conway.Sanity
import Canon.Burau.Alexander.Sanity
import Canon.Lemmas.Homfly.Examples
import Canon.Lemmas.LaurentPolynomial.ConwayVariable
import Canon.Lemmas.LinkPoly.ConwayDescent

/-!
# Tests of the symmetrised Alexander polynomial

* Values on the standard diagrams, written in `T = t^{1/2}`: the round circle has `Δ = 1`; both
  trefoils have `Δ(t) = t - 1 + t⁻¹`; the figure-eight knot has `Δ(t) = -t + 3 - t⁻¹`; the Hopf
  link has `Δ(t) = t^{1/2} - t^{-1/2}` or its negative, according to the sign of its crossings;
  the unlinks have `Δ = 0`.
* For the trefoil and the figure-eight knot, `Δ` is the Alexander polynomial computed from the
  Burau representation of a braid closing to the knot, which is symmetric under `t ↦ t⁻¹`.
* The value at `t = 1` is the constant term of the Conway polynomial, and `t ↦ t⁻¹` amounts to
  `z ↦ -z` in the Conway polynomial: for the trefoils and the figure-eight knot `Δ(1) = 1` and
  `Δ(t⁻¹) = Δ(t)`, for the Hopf link `Δ(t⁻¹) = -Δ(t)`.
* Conway's relations, for all planar codes: `Δ` takes the same value on planar codes that differ
  by a relabelling or by a Reidemeister move, and `Δ(L₊) - Δ(L₋) = (t^{1/2} - t^{-1/2}) Δ(L₀)`
  for every skein triple; these relations and the value `1` on the round circle determine `Δ` on
  every planar code other than the empty one.
-/

namespace LinkPoly

namespace SymmetrizedAlexanderSanity

open Diagram Diagram.Example LaurentPolynomial
open Polynomial (aeval X)

/-- `t^{1/2} * t^{-1/2} = 1`. -/
theorem T_one_mul_T_neg_one : (T 1 : ℤ[T;T⁻¹]) * T (-1) = 1 := by
  rw [← T_add]
  simp

/-- `(t^{1/2} - t^{-1/2})² = t - 2 + t⁻¹`. -/
theorem sq_T_one_sub_T_neg_one : (T 1 - T (-1) : ℤ[T;T⁻¹]) ^ 2 = T 2 - 2 + T (-2) := by
  have h2 : (T 2 : ℤ[T;T⁻¹]) = T 1 * T 1 := by rw [← T_add]; rfl
  have h3 : (T (-2) : ℤ[T;T⁻¹]) = T (-1) * T (-1) := by rw [← T_add]; rfl
  rw [h2, h3]
  linear_combination (-2 : ℤ[T;T⁻¹]) * T_one_mul_T_neg_one

/-! ### Values -/

/-- The round circle has `Δ = 1`. -/
theorem symmetrizedAlexander_unknot (o : unknot.Orientation) :
    symmetrizedAlexander unknot o = 1 := by
  rw [symmetrizedAlexander, ConwaySanity.conway_unknot, map_one]

/-- The unlinks with two or more components have `Δ = 0`. -/
theorem symmetrizedAlexander_unlink (k : ℕ) (hk : 2 ≤ k) (o : (unlink k).Orientation) :
    symmetrizedAlexander (unlink k) o = 0 := by
  rw [symmetrizedAlexander, ConwaySanity.conway_unlink k hk, map_zero]

/-- The empty diagram is given `Δ = 1`, as it is given the Conway polynomial `1`. -/
theorem symmetrizedAlexander_empty (o : Example.empty.Orientation) :
    symmetrizedAlexander Example.empty o = 1 := by
  rw [symmetrizedAlexander, ConwaySanity.conway_empty, map_one]

/-- Both trefoils have `Δ(t) = t - 1 + t⁻¹`. -/
theorem symmetrizedAlexander_trefoil :
    symmetrizedAlexander trefoilLeft trefoilLeftOrientation = T 2 - 1 + T (-2) ∧
      symmetrizedAlexander trefoilRight trefoilRightOrientation = T 2 - 1 + T (-2) := by
  obtain ⟨⟨-, hL⟩, ⟨-, hR⟩, -⟩ := ConwaySanity.conway_knots
  constructor
  · rw [symmetrizedAlexander, hL, map_add, map_one, map_pow, Polynomial.aeval_X,
      sq_T_one_sub_T_neg_one]
    ring
  · rw [symmetrizedAlexander, hR, map_add, map_one, map_pow, Polynomial.aeval_X,
      sq_T_one_sub_T_neg_one]
    ring

/-- The figure-eight knot has `Δ(t) = -t + 3 - t⁻¹`. -/
theorem symmetrizedAlexander_figureEight :
    symmetrizedAlexander figureEight figureEightOrientation = -T 2 + 3 - T (-2) := by
  obtain ⟨-, -, -, -, hE, -⟩ := ConwaySanity.conway_knots
  rw [symmetrizedAlexander, hE, map_sub, map_one, map_pow, Polynomial.aeval_X,
    sq_T_one_sub_T_neg_one]
  ring

/-- The Conway polynomial of the Hopf link, on its diagram of `LinkPoly.HomflyExample`, is `z`
when the two crossings are positive and `-z` when they are negative. -/
theorem conway_hopf :
    conway HomflyExample.hopf HomflyExample.hopfPosO = X ∧
      conway HomflyExample.hopf HomflyExample.hopfNegO = -X := by
  have hP0 : conway.coeff HomflyExample.hopf HomflyExample.hopfPosO 0 = 0 := by decide
  have hP1 : conway.coeff HomflyExample.hopf HomflyExample.hopfPosO 1 = 1 := by decide
  have hP2 : conway.coeff HomflyExample.hopf HomflyExample.hopfPosO 2 = 0 := by decide
  have hN0 : conway.coeff HomflyExample.hopf HomflyExample.hopfNegO 0 = 0 := by decide
  have hN1 : conway.coeff HomflyExample.hopf HomflyExample.hopfNegO 1 = -1 := by decide
  have hN2 : conway.coeff HomflyExample.hopf HomflyExample.hopfNegO 2 = 0 := by decide
  constructor
  · rw [conway]
    change ∑ k ∈ Finset.Iic 2,
      Polynomial.monomial k (conway.coeff HomflyExample.hopf HomflyExample.hopfPosO k) = _
    rw [← Nat.range_succ_eq_Iic, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one, hP0, hP1, hP2]
    simp [Polynomial.monomial_one_one_eq_X]
  · rw [conway]
    change ∑ k ∈ Finset.Iic 2,
      Polynomial.monomial k (conway.coeff HomflyExample.hopf HomflyExample.hopfNegO k) = _
    rw [← Nat.range_succ_eq_Iic, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one, hN0, hN1, hN2]
    simp [Polynomial.monomial_neg, Polynomial.monomial_one_one_eq_X]

/-- The Hopf link with two positive crossings has `Δ(t) = t^{1/2} - t^{-1/2}`; with one component
reversed, so that its crossings are negative, it has `Δ(t) = t^{-1/2} - t^{1/2}`. -/
theorem symmetrizedAlexander_hopf :
    symmetrizedAlexander HomflyExample.hopf HomflyExample.hopfPosO = T 1 - T (-1) ∧
      symmetrizedAlexander HomflyExample.hopf HomflyExample.hopfNegO = T (-1) - T 1 := by
  obtain ⟨hP, hN⟩ := conway_hopf
  constructor
  · rw [symmetrizedAlexander, hP, Polynomial.aeval_X]
  · rw [symmetrizedAlexander, hN, map_neg, Polynomial.aeval_X, neg_sub]

/-- The symmetrised Alexander polynomial tells the figure-eight knot from the trefoils. -/
theorem symmetrizedAlexander_figureEight_ne_trefoil :
    symmetrizedAlexander figureEight figureEightOrientation ≠
      symmetrizedAlexander trefoilLeft trefoilLeftOrientation := by
  rw [symmetrizedAlexander_figureEight, symmetrizedAlexander_trefoil.1]
  intro h
  have h0 := congrArg (fun p : ℤ[T;T⁻¹] => p.coeff 0) h
  have h3 : (3 : ℤ[T;T⁻¹]) = C 3 := by simp
  have h1 : (1 : ℤ[T;T⁻¹]) = C 1 := by simp
  rw [h3, h1] at h0
  simp at h0

/-! ### Comparison with the Alexander polynomial of a closed braid -/

/-- The symmetrised Alexander polynomial of the trefoil is the Alexander polynomial
`t⁻¹ - 1 + t` that the Burau representation gives for the braid `σ₁³` on two strands, which
closes to a trefoil, written in `T = t^{1/2}`. -/
theorem symmetrizedAlexander_trefoil_eq_burau :
    symmetrizedAlexander trefoilRight trefoilRightOrientation =
      AddMonoidAlgebra.mapDomain (fun k : ℤ => 2 * k)
        (Burau.alexander ((Braid.BraidGroup.σ 0 : Braid.BraidGroup 2) ^ 3)) := by
  have e : (T (-1) - 1 + T 1 : ℤ[T;T⁻¹]) = C 1 * T (-1) + C (-1) * T 0 + C 1 * T 1 := by
    simp
    ring
  rw [Burau.alexander_trefoil, symmetrizedAlexander_trefoil.2, e, AddMonoidAlgebra.mapDomain_add,
    AddMonoidAlgebra.mapDomain_add, mapDomain_two_mul_C_mul_T, mapDomain_two_mul_C_mul_T,
    mapDomain_two_mul_C_mul_T]
  simp
  ring

/-- The symmetrised Alexander polynomial of the figure-eight knot is the Alexander polynomial
`-t⁻¹ + 3 - t` that the Burau representation gives for the braid `σ₁ σ₂⁻¹ σ₁ σ₂⁻¹` on three
strands, which closes to the figure-eight knot, written in `T = t^{1/2}`. -/
theorem symmetrizedAlexander_figureEight_eq_burau :
    symmetrizedAlexander figureEight figureEightOrientation =
      AddMonoidAlgebra.mapDomain (fun k : ℤ => 2 * k)
        (Burau.alexander (Braid.BraidGroup.σ 0 * (Braid.BraidGroup.σ 1)⁻¹ * Braid.BraidGroup.σ 0 *
          (Braid.BraidGroup.σ 1)⁻¹ : Braid.BraidGroup 3)) := by
  have e : (-T (-1) + 3 - T 1 : ℤ[T;T⁻¹]) = C (-1) * T (-1) + C 3 * T 0 + C (-1) * T 1 := by
    simp
    ring
  rw [Burau.alexander_figureEight, symmetrizedAlexander_figureEight, e,
    AddMonoidAlgebra.mapDomain_add, AddMonoidAlgebra.mapDomain_add, mapDomain_two_mul_C_mul_T,
    mapDomain_two_mul_C_mul_T, mapDomain_two_mul_C_mul_T]
  simp
  ring

/-! ### The value at `t = 1` and the substitution `t ↦ t⁻¹` -/

/-- The value of the symmetrised Alexander polynomial at `t = 1` is the constant term of the
Conway polynomial. -/
theorem eval₂_one_symmetrizedAlexander (D : PD) (o : D.Orientation) :
    eval₂ (RingHom.id ℤ) 1 (symmetrizedAlexander D o) = (conway D o).coeff 0 := by
  rw [symmetrizedAlexander, Polynomial.aeval_def, Polynomial.hom_eval₂, map_sub, eval₂_T, eval₂_T]
  simp [Polynomial.coeff_zero_eq_eval_zero]

/-- For the trefoils and the figure-eight knot `Δ(1) = 1`; for the Hopf link `Δ(1) = 0`. -/
theorem eval₂_one_symmetrizedAlexander_values :
    eval₂ (RingHom.id ℤ) 1 (symmetrizedAlexander trefoilLeft trefoilLeftOrientation) = 1 ∧
      eval₂ (RingHom.id ℤ) 1 (symmetrizedAlexander trefoilRight trefoilRightOrientation) = 1 ∧
      eval₂ (RingHom.id ℤ) 1 (symmetrizedAlexander figureEight figureEightOrientation) = 1 ∧
      eval₂ (RingHom.id ℤ) 1
        (symmetrizedAlexander HomflyExample.hopf HomflyExample.hopfPosO) = 0 := by
  obtain ⟨⟨-, hL⟩, ⟨-, hR⟩, -, -, hE, -⟩ := ConwaySanity.conway_knots
  obtain ⟨hP, -⟩ := conway_hopf
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [eval₂_one_symmetrizedAlexander, hL]; simp
  · rw [eval₂_one_symmetrizedAlexander, hR]; simp
  · rw [eval₂_one_symmetrizedAlexander, hE]; simp
  · rw [eval₂_one_symmetrizedAlexander, hP]; simp

/-- The substitution `t ↦ t⁻¹` in the symmetrised Alexander polynomial amounts to the
substitution `z ↦ -z` in the Conway polynomial. -/
theorem invert_symmetrizedAlexander (D : PD) (o : D.Orientation) :
    invert (symmetrizedAlexander D o) = aeval (T (-1) - T 1 : ℤ[T;T⁻¹]) (conway D o) := by
  rw [symmetrizedAlexander, ← Polynomial.aeval_algHom_apply, map_sub, invert_T, invert_T, neg_neg]

/-- The symmetrised Alexander polynomials of the trefoils and of the figure-eight knot are
unchanged by `t ↦ t⁻¹`; that of the Hopf link changes its sign. -/
theorem invert_symmetrizedAlexander_values :
    invert (symmetrizedAlexander trefoilLeft trefoilLeftOrientation) =
        symmetrizedAlexander trefoilLeft trefoilLeftOrientation ∧
      invert (symmetrizedAlexander figureEight figureEightOrientation) =
        symmetrizedAlexander figureEight figureEightOrientation ∧
      invert (symmetrizedAlexander HomflyExample.hopf HomflyExample.hopfPosO) =
        -symmetrizedAlexander HomflyExample.hopf HomflyExample.hopfPosO := by
  refine ⟨?_, ?_, ?_⟩
  · rw [symmetrizedAlexander_trefoil.1, map_add, map_sub, map_one, invert_T, invert_T, neg_neg]
    ring
  · rw [symmetrizedAlexander_figureEight, map_sub, map_add, map_neg, map_ofNat, invert_T,
      invert_T, neg_neg]
    ring
  · rw [symmetrizedAlexander_hopf.1, map_sub, invert_T, invert_T, neg_neg, neg_sub]

/-- The symmetrised Alexander polynomial and the Conway polynomial determine each other: two
oriented diagrams have the same symmetrised Alexander polynomial if and only if they have the same
Conway polynomial. -/
theorem symmetrizedAlexander_eq_iff (D D' : PD) (o : D.Orientation) (o' : D'.Orientation) :
    symmetrizedAlexander D o = symmetrizedAlexander D' o' ↔ conway D o = conway D' o' :=
  ⟨fun h => aeval_T_sub_T_neg_injective h, fun h => by rw [symmetrizedAlexander, h]; rfl⟩

/-! ### Conway's relations -/

/-- The symmetrised Alexander polynomial is an invariant of oriented links: planar codes that
differ by a relabelling or by one Reidemeister move, whatever the directions of the strands, have
the same polynomial. -/
theorem symmetrizedAlexander_eq_of_move (D D' : Σ D : PD, D.Orientation) (hD : D.1.IsPlanar)
    (hD' : D'.1.IsPlanar)
    (h : PD.IsoCarrying D.1 D'.1 D.2.out D'.2.out ∨
      ∃ τ, PD.IsOrientedReidemeisterMove τ D D') :
    symmetrizedAlexander D.1 D.2 = symmetrizedAlexander D'.1 D'.2 :=
  isHomflyPT_symmetrizedAlexander.invariant D D' Fact.out Fact.out h

/-- The skein relation `Δ(L₊) - Δ(L₋) = (t^{1/2} - t^{-1/2}) Δ(L₀)` for every skein triple of
planar codes. -/
theorem symmetrizedAlexander_skein (P M Z : Σ D : PD, D.Orientation) (hP : P.1.IsPlanar)
    (h : PD.IsSkeinTriple P M Z) :
    symmetrizedAlexander P.1 P.2 - symmetrizedAlexander M.1 M.2 =
      (T 1 - T (-1)) * symmetrizedAlexander Z.1 Z.2 := by
  have h1 := isHomflyPT_symmetrizedAlexander.skein P M Z Fact.out h
  simpa using h1

/-- Conway's relations determine the symmetrised Alexander polynomial: a function on oriented
diagrams with values in the Laurent polynomials that takes the same value on planar codes
differing by a relabelling or a Reidemeister move, is `1` on the round circle and satisfies the
skein relation with the coefficient `t^{1/2} - t^{-1/2}` agrees with the symmetrised Alexander
polynomial on every planar code other than the empty one. -/
theorem eq_symmetrizedAlexander_of_isHomflyPT {P : (Σ D : PD, D.Orientation) → ℤ[T;T⁻¹]}
    (hP : IsHomflyPT (1 : (ℤ[T;T⁻¹])ˣ) (T 1 - T (-1)) P) (D : PD) (o : D.Orientation)
    (hD : D.IsPlanar) (hne : 0 < D.numCrossings + D.loops) :
    P ⟨D, o⟩ = symmetrizedAlexander D o := by
  have hz : (T 1 - T (-1) : ℤ[T;T⁻¹]) ≠ 0 := by
    intro h0
    have h1 : aeval (T 1 - T (-1) : ℤ[T;T⁻¹]) (X : Polynomial ℤ) =
        aeval (T 1 - T (-1) : ℤ[T;T⁻¹]) (0 : Polynomial ℤ) := by
      rw [Polynomial.aeval_X, map_zero, h0]
    exact Polynomial.X_ne_zero (aeval_T_sub_T_neg_injective h1)
  rw [← eval₂_conway_eq (IsRegular.of_ne_zero hz).left hP D o hD hne, symmetrizedAlexander,
    Polynomial.aeval_def]
  congr 1

end SymmetrizedAlexanderSanity

end LinkPoly
