import Canon.APolynomial
import Canon.ColoredJones.KnotFunction
import Canon.Knot.PeripheralPair
import Canon.QHolonomic.CharacteristicVariety
import Canon.QHolonomic.EssentialEquality
import Canon.QHolonomic.IntegralRecurrencePolynomial
import Canon.QHolonomic.MEssentialEquality
import Canon.QHolonomic.RecurrencePolynomial
import Canon.Lemmas.APolynomial.Basic
import Canon.Lemmas.APolynomial.Knot
import Canon.Lemmas.ColoredJones.KnotUniqueness
import Canon.Lemmas.Knot.Longitude
import Canon.Lemmas.Knot.PeripheralPairInvariance
import Canon.Lemmas.QHolonomic.CharacteristicVarietyRecurrence
import Canon.Lemmas.QHolonomic.IntegralRecurrence
import Canon.Lemmas.QHolonomic.RecurrenceCriteria
import Mathlib.Algebra.Polynomial.Bivariate

/-!
# The AJ statement for a knot from a model

The AJ statement of Garoufalidis for a knot `K` of the 3-sphere compares the recurrence polynomial
of its coloured Jones function at `t = -1` with its A-polynomial, and its characteristic variety
with its deformation variety. This file reduces the statement, with all its existence clauses, to
a model of the knot: a braid word closing to `K`, one recurrence polynomial of the function of
the word, normalised over `ℂ[t, t⁻¹]`, whose specialisation is `M`-essentially a polynomial `A₀`,
and one knot isotopic to `K` with one peripheral pair whose A-polynomial is `A₀`.

The reduction uses that a knot has only one coloured Jones function
(`ColoredJones.IsJonesFunction.eq_wordFunction`), that the recurrence polynomial can be chosen
with integer coefficients (`QHolonomic.exists_isIntegralRecurrencePolynomial_wordFunction`) and is
then one normalised over `ℂ[t, t⁻¹]` (`QHolonomic.IsIntegralRecurrencePolynomial.map_laurent`),
that two recurrence polynomials normalised over `ℂ[t, t⁻¹]` differ by a unit
(`QHolonomic.IsRecurrencePolynomial.exists_unit_mul_laurent`), that the peripheral pairs of
isotopic knots correspond under isomorphisms of the groups
(`Knot.Link.IsotopicB.exists_mulEquiv_of_isPeripheralPair`), that the A-polynomials and the
closure of the deformation variety of a knot are those of any of its peripheral pairs
(`Knot.isAPolynomial_iff`, `Knot.zeroLocus_vanishingIdeal_deformationVariety`), that
A-polynomials are unique up to sign
(`APolynomial.eq_or_eq_neg_of_isAPolynomial`), and the description of the characteristic variety
by a recurrence polynomial (`QHolonomic.exists_purePart_characteristicVariety_recurrenceIdeal`).

## Main results

* `QHolonomic.zeroLocus_span_map_eq`: the zero set of an integer polynomial in `(L, M)` through
  its form as a polynomial in `L` over the polynomials in `M`.
* `QHolonomic.rightTrefoilPoly_isPrimitive_and_coeff_zero_ne_zero` and its two companions: the
  three polynomials of the trefoils and of the figure-eight knot are primitive in `L` with a
  nonzero constant coefficient.
* `QHolonomic.aj_of_isClosure`: the reduction.
-/

open scoped Manifold LaurentPolynomial

namespace QHolonomic

/-- The value of an integer polynomial in `(L, M)` at a point of `ℂ²`, through its form as a
polynomial in `L` with coefficients polynomials in `M`. -/
theorem evalEval_aeval_eq_eval (A : MvPolynomial (Fin 2) ℤ) (p : Fin 2 → ℂ) :
    Polynomial.evalEval (p 1) (p 0)
        (MvPolynomial.aeval ![(Polynomial.X : Polynomial (Polynomial ℂ)),
          Polynomial.C Polynomial.X] A) =
      MvPolynomial.eval p (MvPolynomial.map (Int.castRingHom ℂ) A) := by
  induction A using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => simp only [map_add, Polynomial.evalEval_add, hf, hg]
  | mul_X f i hf =>
    simp only [map_mul, Polynomial.evalEval_mul, hf, MvPolynomial.aeval_X, MvPolynomial.map_X,
      MvPolynomial.eval_X]
    congr 1
    fin_cases i <;> simp [Polynomial.evalEval_C]

/-- The zero set of an integer polynomial in `(L, M)`, through its form as a polynomial in `L`
with coefficients polynomials in `M`. -/
theorem zeroLocus_span_map_eq (A : MvPolynomial (Fin 2) ℤ) :
    MvPolynomial.zeroLocus ℂ (Ideal.span {MvPolynomial.map (Int.castRingHom ℂ) A}) =
      {p : Fin 2 → ℂ | Polynomial.evalEval (p 1) (p 0)
        (MvPolynomial.aeval ![(Polynomial.X : Polynomial (Polynomial ℂ)),
          Polynomial.C Polynomial.X] A) = 0} := by
  ext p
  simp only [MvPolynomial.mem_zeroLocus_iff, Set.mem_ofPred_eq, evalEval_aeval_eq_eval]
  constructor
  · intro h
    simpa using h _ (Ideal.subset_span (Set.mem_singleton _))
  · intro h q hq
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hq
    simp only [map_mul]
    have h' : (MvPolynomial.aeval p) (MvPolynomial.map (Int.castRingHom ℂ) A) = 0 := by
      simpa using h
    rw [h', mul_zero]

section Polynomials

open Polynomial

/-- The polynomial `(L - 1) (M⁶ L + 1)` of the right-handed trefoil, as a polynomial in `L` over
`ℂ[M]`, is primitive and has a nonzero constant coefficient. -/
theorem rightTrefoilPoly_isPrimitive_and_coeff_zero_ne_zero :
    ((X - 1) * (C (X ^ 6) * X + 1) : ℂ[X][X]).IsPrimitive ∧
      ((X - 1) * (C (X ^ 6) * X + 1) : ℂ[X][X]).coeff 0 ≠ 0 := by
  have h0 : ((X - 1) * (C (X ^ 6) * X + 1) : ℂ[X][X]).coeff 0 = -1 := by
    rw [mul_coeff_zero]
    simp only [coeff_sub, coeff_add, coeff_X_zero, coeff_one_zero, coeff_C_mul]
    ring
  refine ⟨fun r hr => ?_, by rw [h0]; exact neg_ne_zero.mpr one_ne_zero⟩
  have h := (C_dvd_iff_dvd_coeff r _).mp hr 0
  rw [h0] at h
  exact isUnit_of_dvd_unit h isUnit_one.neg

/-- The polynomial `(L - 1) (L + M⁶)` of the left-handed trefoil, as a polynomial in `L` over
`ℂ[M]`, is primitive and has a nonzero constant coefficient. -/
theorem leftTrefoilPoly_isPrimitive_and_coeff_zero_ne_zero :
    ((X - 1) * (X + C (X ^ 6)) : ℂ[X][X]).IsPrimitive ∧
      ((X - 1) * (X + C (X ^ 6)) : ℂ[X][X]).coeff 0 ≠ 0 := by
  have h0 : ((X - 1) * (X + C (X ^ 6)) : ℂ[X][X]).coeff 0 = -X ^ 6 := by
    rw [mul_coeff_zero]
    simp only [coeff_sub, coeff_add, coeff_X_zero, coeff_one_zero, coeff_C_zero]
    ring
  refine ⟨?_, by rw [h0]; exact neg_ne_zero.mpr (pow_ne_zero _ X_ne_zero)⟩
  exact ((monic_X_sub_C (1 : ℂ[X])).mul (monic_X_add_C (X ^ 6 : ℂ[X]))).isPrimitive

/-- The polynomial `(L - 1) (M⁴ L² - (M⁸ - M⁶ - 2 M⁴ - M² + 1) L + M⁴)` of the figure-eight knot,
as a polynomial in `L` over `ℂ[M]`, is primitive and has a nonzero constant coefficient. -/
theorem figureEightPoly_isPrimitive_and_coeff_zero_ne_zero :
    ((X - 1) * (C (X ^ 4) * X ^ 2 - C (X ^ 8 - X ^ 6 - 2 * X ^ 4 - X ^ 2 + 1) * X +
        C (X ^ 4)) : ℂ[X][X]).IsPrimitive ∧
      ((X - 1) * (C (X ^ 4) * X ^ 2 - C (X ^ 8 - X ^ 6 - 2 * X ^ 4 - X ^ 2 + 1) * X +
        C (X ^ 4)) : ℂ[X][X]).coeff 0 ≠ 0 := by
  have hexp : ((X - 1) * (C (X ^ 4) * X ^ 2 - C (X ^ 8 - X ^ 6 - 2 * X ^ 4 - X ^ 2 + 1) * X +
        C (X ^ 4)) : ℂ[X][X]) =
      C (X ^ 4) * X ^ 3 + C (-(X ^ 8 - X ^ 6 - X ^ 4 - X ^ 2 + 1)) * X ^ 2 +
        C (X ^ 8 - X ^ 6 - X ^ 4 - X ^ 2 + 1) * X + C (-X ^ 4) := by
    simp only [map_neg, map_sub, map_add, map_pow, map_one, map_mul, map_ofNat]
    ring
  rw [hexp]
  have h0 : (C (X ^ 4) * X ^ 3 + C (-(X ^ 8 - X ^ 6 - X ^ 4 - X ^ 2 + 1)) * X ^ 2 +
        C (X ^ 8 - X ^ 6 - X ^ 4 - X ^ 2 + 1) * X + C (-X ^ 4) : ℂ[X][X]).coeff 0 = -X ^ 4 := by
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
    norm_num
  have h1 : (C (X ^ 4) * X ^ 3 + C (-(X ^ 8 - X ^ 6 - X ^ 4 - X ^ 2 + 1)) * X ^ 2 +
        C (X ^ 8 - X ^ 6 - X ^ 4 - X ^ 2 + 1) * X + C (-X ^ 4) : ℂ[X][X]).coeff 1 =
      X ^ 8 - X ^ 6 - X ^ 4 - X ^ 2 + 1 := by
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
    norm_num
  refine ⟨fun r hr => ?_, by rw [h0]; exact neg_ne_zero.mpr (pow_ne_zero _ X_ne_zero)⟩
  have hd0 := (C_dvd_iff_dvd_coeff r _).mp hr 0
  have hd1 := (C_dvd_iff_dvd_coeff r _).mp hr 1
  rw [h0] at hd0
  rw [h1] at hd1
  have hd0' : r ∣ X ^ 4 := (dvd_neg).mp hd0
  -- `b (1 + M² c) + M⁴ (c² - ...) = 1`
  have hone : (X ^ 8 - X ^ 6 - X ^ 4 - X ^ 2 + 1 : ℂ[X]) *
        (1 + X ^ 2 * (1 + X ^ 2 + X ^ 4 - X ^ 6)) +
      X ^ 4 * (1 + X ^ 2 + X ^ 4 - X ^ 6) ^ 2 = 1 := by
    ring
  exact isUnit_of_dvd_one (hone ▸ dvd_add (hd1.mul_right _) (hd0'.mul_right _))

end Polynomials

open LaurentPolynomial in
/-- The AJ statement for a knot `K` from a model: a braid word closing to `K`, a recurrence
polynomial of the function of the word, normalised over `ℂ[t, t⁻¹]`, whose specialisation is
`M`-essentially the polynomial `A₀`, primitive in `L` with a nonzero constant coefficient, and a
knot isotopic to `K` with a peripheral pair whose A-polynomial is `A₀`. The recurrence polynomials
of the conclusion have coefficients in `ℤ[t, t⁻¹][M]`. -/
theorem aj_of_isClosure
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (t : ℂ[T;T⁻¹]ˣ) (ht : (t : ℂ[T;T⁻¹]) = T 1)
    {K₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} (hK : K.IsotopicB K₀.toSphere)
    {m : ℕ} {w : List (Fin (m - 1) × Bool)}
    (hw : Braid.IsClosure (Braid.BraidGroup.mk m (FreeGroup.mk w)) K₀)
    (A₀ : MvPolynomial (Fin 2) ℤ)
    (hQ : ∃ β : Polynomial (Polynomial ℂ[T;T⁻¹]),
      IsRecurrencePolynomial t (ColoredJones.wordFunction ℂ m w) β ∧
      IsMEssentiallyEqual (β.map (Polynomial.mapRingHom (eval₂ (RingHom.id ℂ) (-1))))
        (MvPolynomial.aeval ![Polynomial.X, Polynomial.C Polynomial.X] A₀))
    (hprim : (MvPolynomial.aeval ![(Polynomial.X : Polynomial (Polynomial ℂ)),
      Polynomial.C Polynomial.X] A₀).IsPrimitive)
    (hcoeff : (MvPolynomial.aeval ![(Polynomial.X : Polynomial (Polynomial ℂ)),
      Polynomial.C Polynomial.X] A₀).coeff 0 ≠ 0)
    {K' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hK' : K.IsotopicB K') {x' : K'.complement} {μ' ℓ' : FundamentalGroup K'.complement x'}
    (hp' : Knot.IsPeripheralPair K' μ' ℓ')
    (hA' : IsAPolynomial (FundamentalGroup K'.complement x') ℓ' μ' A₀) :
    (∃ J : ℤ → ℂ[T;T⁻¹], ColoredJones.IsJonesFunction K J) ∧
    (∀ J : ℤ → ℂ[T;T⁻¹], ColoredJones.IsJonesFunction K J →
      (∃ P : Skein.QuantumTorus ℂ[T;T⁻¹] t Skein.detForm, P ≠ 0 ∧ P ∈ recurrenceIdeal t J) ∧
      ∃ α : Polynomial (Polynomial ℤ[T;T⁻¹]), IsIntegralRecurrencePolynomial t J α) ∧
    (∃ (x : K.complement) (μ ℓ : FundamentalGroup K.complement x),
      Knot.IsPeripheralPair K μ ℓ) ∧
    (∃ A : MvPolynomial (Fin 2) ℤ, Knot.IsAPolynomial K A) ∧
    ∀ J : ℤ → ℂ[T;T⁻¹], ColoredJones.IsJonesFunction K J →
      (∀ α : Polynomial (Polynomial ℤ[T;T⁻¹]), IsIntegralRecurrencePolynomial t J α →
        ∀ A : MvPolynomial (Fin 2) ℤ, Knot.IsAPolynomial K A →
          IsMEssentiallyEqual
            (α.map (Polynomial.mapRingHom (eval₂ (Int.castRingHom ℂ) (-1))))
            (MvPolynomial.aeval ![Polynomial.X, Polynomial.C Polynomial.X] A)) ∧
      IsEssentiallyEqual
        (MvPolynomial.zeroLocus ℂ (MvPolynomial.vanishingIdeal ℂ
          (characteristicVariety (eval₂ (RingHom.id ℂ) (-1)) t (by simp [ht])
            (recurrenceIdeal t J))))
        (MvPolynomial.zeroLocus ℂ (MvPolynomial.vanishingIdeal ℂ (Knot.deformationVariety K))) := by
  obtain ⟨β, hβ, a, b, ha, hb, hab⟩ := hQ
  -- a peripheral pair of `K`
  obtain ⟨x, μ, ℓ, hp⟩ : ∃ (x : K.complement) (μ ℓ : FundamentalGroup K.complement x),
      Knot.IsPeripheralPair K μ ℓ := by
    obtain ⟨T, hz, ho, -⟩ :=
      Knot.Tube.exists_isZeroFramed_preservesOrientation_sphere K isOpen_univ (Set.subset_univ _)
    exact ⟨_, _, _, T, hz, ho, Path.refl _,
      FundamentalGroup.fundamentalGroupMulEquivOfPath_refl _,
      FundamentalGroup.fundamentalGroupMulEquivOfPath_refl _⟩
  -- for this pair, `A₀` is an A-polynomial
  have hA₀ : IsAPolynomial (FundamentalGroup K.complement x) ℓ μ A₀ := by
    obtain ⟨e, rfl, rfl⟩ := hK'.symm.exists_mulEquiv_of_isPeripheralPair hp' hp
    exact (IsAPolynomial.mulEquiv_iff e).mpr hA'
  refine ⟨⟨_, ColoredJones.isJonesFunction_wordFunction hK hw⟩, ?_, ⟨_, _, _, hp⟩,
    ⟨A₀, (Knot.isAPolynomial_iff hp).mpr hA₀⟩, ?_⟩
  · intro J hJ
    rw [hJ.eq_wordFunction hK hw]
    have hne := (exists_isRecurrencePolynomial_laurent_iff_ne_bot t _).mp ⟨β, hβ⟩
    obtain ⟨P, hP, hP0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    exact ⟨⟨P, hP0, hP⟩, exists_isIntegralRecurrencePolynomial_wordFunction t ht m w hne⟩
  · intro J hJ
    obtain rfl := hJ.eq_wordFunction hK hw
    refine ⟨?_, ?_⟩
    · intro α hα A hA₂
      obtain ⟨u, hα'⟩ := hβ.exists_unit_mul_laurent (hα.map_laurent ht)
      rw [← map_map_eval₂_intCast t ht (RingHom.id ℂ) (-1) α, hα']
      have hu : (eval₂ (RingHom.id ℂ) (-1) : ℂ[T;T⁻¹] →+* ℂ) (u : ℂ[T;T⁻¹]) ≠ 0 :=
        (u.isUnit.map _).ne_zero
      have hmap : (Polynomial.C (Polynomial.C (u : ℂ[T;T⁻¹])) * β).map
          (Polynomial.mapRingHom (eval₂ (RingHom.id ℂ) (-1))) =
          Polynomial.C (Polynomial.C ((eval₂ (RingHom.id ℂ) (-1) : ℂ[T;T⁻¹] →+* ℂ) u)) *
            β.map (Polynomial.mapRingHom (eval₂ (RingHom.id ℂ) (-1))) := by
        rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.coe_mapRingHom, Polynomial.map_C]
      rw [hmap]
      rcases APolynomial.eq_or_eq_neg_of_isAPolynomial hA₀
        ((Knot.isAPolynomial_iff hp).mp hA₂) with rfl | rfl
      · refine ⟨a, Polynomial.C _ * b, ha, mul_ne_zero (Polynomial.C_ne_zero.mpr hu) hb, ?_⟩
        simp only [map_mul]
        linear_combination
          Polynomial.C (Polynomial.C ((eval₂ (RingHom.id ℂ) (-1) : ℂ[T;T⁻¹] →+* ℂ) u)) * hab
      · refine ⟨a, -(Polynomial.C _ * b), ha,
          neg_ne_zero.mpr (mul_ne_zero (Polynomial.C_ne_zero.mpr hu) hb), ?_⟩
        simp only [map_neg, map_mul]
        linear_combination
          Polynomial.C (Polynomial.C ((eval₂ (RingHom.id ℂ) (-1) : ℂ[T;T⁻¹] →+* ℂ) u)) * hab
    · obtain ⟨S, hS⟩ := exists_purePart_characteristicVariety_recurrenceIdeal t ht hβ
        ⟨a, b, ha, hb, hab⟩ hprim hcoeff
      rw [Knot.zeroLocus_vanishingIdeal_deformationVariety hp]
      exact ⟨S, by
        rw [MvPolynomial.purePart_zeroLocus_vanishingIdeal, hS, ← hA₀.2.2,
          zeroLocus_span_map_eq]⟩

end QHolonomic
