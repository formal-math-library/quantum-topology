/-
The data compared in the AJ property of a knot: the coloured Jones function, a recurrence
polynomial and an A-polynomial, up to the choices, and their values on the right-handed trefoil.
-/
import Canon.APolynomial
import Canon.ColoredJones.KnotFunction
import Canon.Lemmas.APolynomial.Knot
import Canon.Lemmas.APolynomial.TrefoilKnots
import Canon.Lemmas.Braid.ClosedBraid.Closure
import Canon.Lemmas.Braid.ClosedBraid.WellDefined
import Canon.Lemmas.ColoredJones.KnotUniqueness
import Canon.Lemmas.ColoredJones.TrefoilSum
import Canon.Lemmas.Knot.TorusKnotSwap
import Canon.Lemmas.Knot.TrefoilTorusKnot
import Canon.Lemmas.QHolonomic.RecurrenceCriteria

/-!
# The choices in the comparison of a recurrence polynomial with an A-polynomial

The AJ property of a knot `K` of the 3-sphere compares a recurrence polynomial `α` of the
coloured Jones function of `K`, specialised at `t = -1`, with an A-polynomial of `K`.  The
function is determined by `K`, the polynomial `α` up to a unit `± t ^ a` of `ℤ[t, t⁻¹]` and the
A-polynomial up to sign, so the specialisations of two choices differ by nonzero constants.

## Main results

* `ColoredJones.IsJonesFunction.eq`: a knot has at most one coloured Jones function.
* `QHolonomic.exists_map_eq_mul_of_isJonesFunction`: two choices of `(J, α, A)` for the same knot
  give the same specialised recurrence polynomial and the same A-polynomial up to nonzero
  constants.
* `QHolonomic.exists_map_eq_of_isotopicB_rightTrefoil`: for the right-handed trefoil every choice
  gives `(M ^ 4 - 1) (L - 1) (L M ^ 6 + 1)` and `(L - 1) (L M ^ 6 + 1)` up to nonzero constants.
-/

open scoped Manifold

open Polynomial

open scoped LaurentPolynomial

namespace ColoredJones

/-- A knot of the 3-sphere has at most one coloured Jones function. -/
theorem IsJonesFunction.eq {R : Type*} [CommRing R]
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {J J' : ℤ → R[T;T⁻¹]} (hJ : IsJonesFunction K J) (hJ' : IsJonesFunction K J') : J = J' := by
  obtain ⟨K₀, m, w, hK, hw, rfl⟩ := hJ
  exact (hJ'.eq_wordFunction hK (Braid.ClosedBraid.isClosure_of_isClosedBraid hw)).symm

end ColoredJones

namespace QHolonomic

variable {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- Two recurrence polynomials of the same function, normalised over `ℤ[t, t⁻¹]`, differ by a
unit of `ℤ[t, t⁻¹]`. -/
theorem IsRecurrencePolynomial.exists_unit_mul_int {t : ℤ[T;T⁻¹]ˣ} {f : ℤ → ℤ[T;T⁻¹]}
    {α β : ℤ[T;T⁻¹][X][X]} (hα : IsRecurrencePolynomial t f α)
    (hβ : IsRecurrencePolynomial t f β) :
    ∃ u : ℤ[T;T⁻¹]ˣ, β = C (C (u : ℤ[T;T⁻¹])) * α := by
  have key : ∀ (A : Type) [CommRing A] [IsDomain A] [UniqueFactorizationMonoid A],
      UniqueFactorizationMonoid A[T;T⁻¹] := fun A _ _ _ =>
    UniqueFactorizationMonoid.of_isLocalization (Submonoid.powers (X : A[X])) _
  have := key ℤ
  exact hα.exists_unit_mul hβ

/-- **Independence of the choices.**  Let `(J, α, A)` and `(J', α', A')` be two choices, for the
same knot `K`, of a coloured Jones function, a recurrence polynomial of it normalised over
`ℤ[t, t⁻¹]` and an A-polynomial.  Under a ring homomorphism `φ` from `ℤ[t, t⁻¹]` to a domain,
the image of `α'` is a nonzero constant times the image of `α`, and `A'` is a nonzero constant
times `A`. -/
theorem exists_map_eq_mul_of_isJonesFunction {S : Type*} [CommRing S] [IsDomain S]
    (φ : ℤ[T;T⁻¹] →+* S) {t : ℤ[T;T⁻¹]ˣ} {J J' : ℤ → ℤ[T;T⁻¹]} {α α' : ℤ[T;T⁻¹][X][X]}
    {A A' : MvPolynomial (Fin 2) ℤ} (hJ : ColoredJones.IsJonesFunction K J)
    (hα : IsRecurrencePolynomial t J α) (hA : Knot.IsAPolynomial K A)
    (hJ' : ColoredJones.IsJonesFunction K J') (hα' : IsRecurrencePolynomial t J' α')
    (hA' : Knot.IsAPolynomial K A') :
    ∃ c d : S, c ≠ 0 ∧ d ≠ 0 ∧
      α'.map (mapRingHom φ) = C (C c) * α.map (mapRingHom φ) ∧
      (MvPolynomial.aeval ![X, C X] A' : S[X][X]) =
        C (C d) * (MvPolynomial.aeval ![X, C X] A : S[X][X]) := by
  obtain rfl := hJ.eq hJ'
  obtain ⟨u, rfl⟩ := hα.exists_unit_mul_int hα'
  have hmap : (C (C (u : ℤ[T;T⁻¹])) * α).map (mapRingHom φ) =
      C (C (φ u)) * α.map (mapRingHom φ) := by
    rw [Polynomial.map_mul, Polynomial.map_C, coe_mapRingHom, Polynomial.map_C]
  rcases hA.eq_or_eq_neg hA' with rfl | rfl
  · exact ⟨φ u, 1, (u.isUnit.map φ).ne_zero, one_ne_zero, hmap, by rw [map_one, map_one, one_mul]⟩
  · refine ⟨φ u, -1, (u.isUnit.map φ).ne_zero, neg_ne_zero.mpr one_ne_zero, hmap, ?_⟩
    rw [map_neg, C_neg, C_neg, C_1, C_1]
    exact (neg_one_mul (MvPolynomial.aeval ![X, C X] A : S[X][X])).symm

/-! ### The right-handed trefoil -/

/-- The closed braid of `σ₀³` on two strands is the right-handed trefoil. -/
theorem isClosure_rightTrefoil_word :
    Braid.IsClosure (Braid.BraidGroup.mk 2
      (FreeGroup.mk [(0, true), (0, true), (0, true)])) Knot.rightTrefoil := by
  have h1 : (FreeGroup.mk [((0 : Fin (2 - 1)), true), (0, true), (0, true)] :
      FreeGroup (Fin (2 - 1))) = FreeGroup.of 0 ^ 3 := rfl
  rw [h1, map_pow, Braid.BraidGroup.mk_of]
  exact Braid.ClosedBraid.isClosure_rightTrefoil

/-- The coloured Jones function of a right-handed trefoil, with integer coefficients, is the
sequence `trefoilSeq`, and `trefoilPoly` is a recurrence polynomial of it. -/
theorem isJonesFunction_trefoilSeq_of_isotopicB_rightTrefoil
    (hK : K.IsotopicB Knot.rightTrefoil.toSphere) (t : ℤ[T;T⁻¹]ˣ)
    (ht : (t : ℤ[T;T⁻¹]) = LaurentPolynomial.T 1) :
    ColoredJones.IsJonesFunction K (trefoilSeq t) ∧
      IsRecurrencePolynomial t (trefoilSeq t) (trefoilPoly t) := by
  refine ⟨?_, isRecurrencePolynomial_trefoilSeq t ht⟩
  rw [← ColoredJones.wordFunction_rightTrefoil t ht]
  exact ColoredJones.isJonesFunction_wordFunction hK isClosure_rightTrefoil_word

/-- The polynomial `(L - 1) (L M ^ 6 + 1)` is an A-polynomial of every right-handed trefoil. -/
theorem isAPolynomial_of_isotopicB_rightTrefoil (hK : K.IsotopicB Knot.rightTrefoil.toSphere) :
    Knot.IsAPolynomial K
      ((MvPolynomial.X 0 - 1) * (MvPolynomial.X 0 * MvPolynomial.X 1 ^ 6 + 1)) := by
  obtain ⟨x', μ', ℓ', hp', hA'⟩ := APolynomial.exists_isPeripheralPair_isAPolynomial_rightTrefoil
  exact (Knot.Link.IsotopicB.isAPolynomial_iff
    (hK.trans ((Knot.TrefoilTorus.rightTrefoil_toSphere_isotopic_torusKnot (by decide)).trans
      (Knot.torusKnot_isotopic_swap 3 2 _ _)))).mpr ⟨x', μ', ℓ', hp', hA'⟩

/-- The polynomial `(L - 1) (L M ^ 6 + 1)` in the variables `X 0 = L` and `X 1 = M`, read as a
polynomial in `L` with coefficients polynomials in `M`. -/
theorem aeval_rightTrefoil (S : Type*) [CommRing S] :
    (MvPolynomial.aeval ![(X : S[X][X]), C X]
      ((MvPolynomial.X 0 - 1) * (MvPolynomial.X 0 * MvPolynomial.X 1 ^ 6 + 1) :
        MvPolynomial (Fin 2) ℤ)) = (X - 1) * (C (X ^ 6) * X + 1) := by
  simp [mul_comm]

/-- **The right-handed trefoil.**  For every coloured Jones function `J` of a right-handed
trefoil, every recurrence polynomial `α` of `J` normalised over `ℤ[t, t⁻¹]` and every
A-polynomial `A` of the knot: under a ring homomorphism `φ` to a domain with `φ t ^ 2 = 1`, the
image of `α` is `(M ^ 4 - 1) (L - 1) (L M ^ 6 + 1)` and `A` is `(L - 1) (L M ^ 6 + 1)`, each up to
a nonzero constant. -/
theorem exists_map_eq_of_isotopicB_rightTrefoil (hK : K.IsotopicB Knot.rightTrefoil.toSphere)
    {S : Type*} [CommRing S] [IsDomain S] (φ : ℤ[T;T⁻¹] →+* S) {t : ℤ[T;T⁻¹]ˣ}
    (ht : (t : ℤ[T;T⁻¹]) = LaurentPolynomial.T 1) (h : φ t * φ t = 1)
    {J : ℤ → ℤ[T;T⁻¹]} {α : ℤ[T;T⁻¹][X][X]} {A : MvPolynomial (Fin 2) ℤ}
    (hJ : ColoredJones.IsJonesFunction K J) (hα : IsRecurrencePolynomial t J α)
    (hA : Knot.IsAPolynomial K A) :
    ∃ c d : S, c ≠ 0 ∧ d ≠ 0 ∧
      α.map (mapRingHom φ) = C (C c) * (C (X ^ 4 - 1) * (X - 1) * (C (X ^ 6) * X + 1)) ∧
      (MvPolynomial.aeval ![X, C X] A : S[X][X]) = C (C d) * ((X - 1) * (C (X ^ 6) * X + 1)) := by
  obtain ⟨h1, h2⟩ := isJonesFunction_trefoilSeq_of_isotopicB_rightTrefoil hK t ht
  obtain ⟨c, d, hc, hd, e1, e2⟩ := exists_map_eq_mul_of_isJonesFunction φ h1 h2
    (isAPolynomial_of_isotopicB_rightTrefoil hK) hJ hα hA
  exact ⟨c, d, hc, hd, by rw [e1, trefoilPoly_map t φ h], by rw [e2, aeval_rightTrefoil]⟩

/-- If `(L - 1) * A₀` is an A-polynomial of a right-handed trefoil, then `A₀` is `L M ^ 6 + 1` up
to sign. -/
theorem eq_or_eq_neg_of_isAPolynomial_rightTrefoil (hK : K.IsotopicB Knot.rightTrefoil.toSphere)
    {A₀ : MvPolynomial (Fin 2) ℤ} (hA : Knot.IsAPolynomial K ((MvPolynomial.X 0 - 1) * A₀)) :
    A₀ = MvPolynomial.X 0 * MvPolynomial.X 1 ^ 6 + 1 ∨
      A₀ = -(MvPolynomial.X 0 * MvPolynomial.X 1 ^ 6 + 1) := by
  have h1 : (MvPolynomial.X 0 - 1 : MvPolynomial (Fin 2) ℤ) ≠ 0 := fun h => by
    simpa using congrArg (MvPolynomial.eval fun _ => (0 : ℤ)) h
  rcases (isAPolynomial_of_isotopicB_rightTrefoil hK).eq_or_eq_neg hA with h | h
  · exact Or.inl (mul_left_cancel₀ h1 h)
  · exact Or.inr (mul_left_cancel₀ h1 (h.trans (mul_neg _ _).symm))

/-! ### The specialisation at `t = -1` -/

/-- Evaluation at `t = -1` sends the unit `t` of `ℤ[t, t⁻¹]` to a square root of `1`. -/
theorem eval₂_neg_one_unit_mul_self :
    LaurentPolynomial.eval₂ (Int.castRingHom ℚ) (-1)
        ((LaurentPolynomial.isUnit_T (R := ℤ) 1).unit : ℤ[T;T⁻¹]) *
      LaurentPolynomial.eval₂ (Int.castRingHom ℚ) (-1)
        ((LaurentPolynomial.isUnit_T (R := ℤ) 1).unit : ℤ[T;T⁻¹]) = 1 := by
  rw [IsUnit.unit_spec, LaurentPolynomial.eval₂_T, zpow_one]
  simp

/-- The image of `(L - 1) * A₀` among the polynomials in `L` with coefficients polynomials in
`M`. -/
theorem aeval_X_sub_one_mul (S : Type*) [CommRing S] (A₀ : MvPolynomial (Fin 2) ℤ) :
    (MvPolynomial.aeval ![(X : S[X][X]), C X] ((MvPolynomial.X 0 - 1) * A₀)) =
      (X - 1) * MvPolynomial.aeval ![(X : S[X][X]), C X] A₀ := by
  simp

/-- **The right-handed trefoil at `t = -1`.**  For every coloured Jones function `J` of a
right-handed trefoil, every recurrence polynomial `α` of `J` normalised over `ℤ[t, t⁻¹]` and
every A-polynomial `A` of the knot, the value of `α` at `t = -1` is
`(M ^ 4 - 1) (L - 1) (L M ^ 6 + 1)` and `A` is `(L - 1) (L M ^ 6 + 1)`, each up to a nonzero
rational constant. -/
theorem exists_map_eval₂_eq_of_isotopicB_rightTrefoil
    (hK : K.IsotopicB Knot.rightTrefoil.toSphere) {J : ℤ → ℤ[T;T⁻¹]} {α : ℤ[T;T⁻¹][X][X]}
    {A : MvPolynomial (Fin 2) ℤ} (hJ : ColoredJones.IsJonesFunction K J)
    (hα : IsRecurrencePolynomial (LaurentPolynomial.isUnit_T 1).unit J α)
    (hA : Knot.IsAPolynomial K A) :
    ∃ c d : ℚ, c ≠ 0 ∧ d ≠ 0 ∧
      α.map (mapRingHom (LaurentPolynomial.eval₂ (Int.castRingHom ℚ) (-1))) =
        C (C c) * (C (X ^ 4 - 1) * (X - 1) * (C (X ^ 6) * X + 1)) ∧
      (MvPolynomial.aeval ![X, C X] A : ℚ[X][X]) = C (C d) * ((X - 1) * (C (X ^ 6) * X + 1)) :=
  exists_map_eq_of_isotopicB_rightTrefoil hK _ (IsUnit.unit_spec _) eval₂_neg_one_unit_mul_self
    hJ hα hA

end QHolonomic
