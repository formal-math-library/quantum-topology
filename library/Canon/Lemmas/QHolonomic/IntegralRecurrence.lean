import Canon.QHolonomic.IntegralRecurrencePolynomial
import Canon.ColoredJones.KnotFunction
import Canon.Lemmas.QHolonomic.RecurrenceCriteria

/-!
# Recurrence polynomials with integer coefficients

The notion `QHolonomic.IsIntegralRecurrencePolynomial` normalises a recurrence polynomial of a
function `f : ℤ → R` by asking for coefficients in `ℤ[t, t⁻¹][M]` without a common divisor.  This
file relates it to the normalisation over the ground ring `R`, the notion
`QHolonomic.IsRecurrencePolynomial` with coefficients in `R[M]`, in which the recurrence
polynomials of the examples are computed.

## Main results

* `QHolonomic.isIntegralRecurrencePolynomial_of_map`: a primitive polynomial over
  `ℤ[t, t⁻¹][M]` whose image is a recurrence polynomial normalised over `R` is a recurrence
  polynomial with integer coefficients.
* `QHolonomic.IsIntegralRecurrencePolynomial.unit_mul`,
  `QHolonomic.IsIntegralRecurrencePolynomial.exists_unit_mul`: the recurrence polynomials of a
  function are the multiples of one of them by the units of `ℤ[t, t⁻¹]`, when `ℤ[t, t⁻¹]` embeds
  into `R`.
* `QHolonomic.IsIntegralRecurrencePolynomial.map_laurent`: over `K[t, t⁻¹]` for a field `K` of
  characteristic zero, the image of a recurrence polynomial with integer coefficients is a
  recurrence polynomial normalised over `K[t, t⁻¹]`.
* `QHolonomic.exists_isIntegralRecurrencePolynomial_iff_ne_bot`: a function with values in
  `ℤ[t, t⁻¹]`, read in `K[t, t⁻¹]`, has a recurrence polynomial with integer coefficients exactly
  when its recurrence ideal is not zero.
* `QHolonomic.exists_isIntegralRecurrencePolynomial_wordFunction`: the case of the function
  computed from a braid word, the coloured Jones function of its closure.
-/

namespace QHolonomic

open Polynomial

open scoped LaurentPolynomial

section ClassicalLimit

variable {R : Type*} [CommRing R]

/-- The polynomial of the unknot at the classical limit: if `φ t` is a square root of `1`, for
instance `-1`, the coefficients of `unknotPoly t` specialise to those of `(M² - 1) (L - 1)`. -/
theorem unknotPoly_map_of_mul_self_eq_one {S : Type*} [CommRing S] (t : Rˣ) (φ : R →+* S)
    (h : φ t * φ t = 1) :
    (unknotPoly t).map (Polynomial.mapRingHom φ) = C (X ^ 2 - 1) * (X - 1) := by
  have h2 : φ ((t ^ 2 : Rˣ) : R) = 1 := by
    rw [Units.val_pow_eq_pow_val, map_pow, pow_two, h]
  have h4 : φ ((t ^ 4 : Rˣ) : R) = 1 := by
    have e : (4 : ℕ) = 2 * 2 := rfl
    rw [e, pow_mul, Units.val_pow_eq_pow_val, map_pow, h2, one_pow]
  simp only [unknotPoly, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C,
    Polynomial.map_X, Polynomial.coe_mapRingHom, Polynomial.map_pow, Polynomial.map_one, h2, h4,
    C_1, one_mul]
  ring

end ClassicalLimit

section Values

open LaurentPolynomial

variable {R : Type*} [CommRing R]

/-- The ring homomorphism `ℤ[t, t⁻¹] → R` that sends `t` to a unit `t` of `R` sends the powers of
the variable to the powers of that unit. -/
theorem eval₂_intCast_val_zpow (s : ℤ[T;T⁻¹]ˣ) (hs : (s : ℤ[T;T⁻¹]) = T 1) (t : Rˣ) (k : ℤ) :
    LaurentPolynomial.eval₂ (Int.castRingHom R) t ((s ^ k : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) =
      ((t ^ k : Rˣ) : R) := by
  rw [laurent_val_zpow s hs, LaurentPolynomial.eval₂_T]

/-- The operator `t² (M² - 1) L - (t⁴ M² - 1)` of the unknot with coefficients in
`ℤ[t, t⁻¹][M]`, read in `R[M][L]` at a unit `t` of `R`. -/
theorem unknotPoly_map_eval₂_intCast (s : ℤ[T;T⁻¹]ˣ) (hs : (s : ℤ[T;T⁻¹]) = T 1) (t : Rˣ) :
    (unknotPoly s).map (mapRingHom (LaurentPolynomial.eval₂ (Int.castRingHom R) t)) =
      unknotPoly t := by
  have hk : ∀ n : ℕ, LaurentPolynomial.eval₂ (Int.castRingHom R) t
      ((s ^ n : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = ((t ^ n : Rˣ) : R) := by
    intro n
    rw [← zpow_natCast, ← zpow_natCast, eval₂_intCast_val_zpow s hs]
  simp only [unknotPoly, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C,
    Polynomial.map_X, Polynomial.coe_mapRingHom, Polynomial.map_pow, Polynomial.map_one, hk]

/-- The operator of the right-handed trefoil with coefficients in `ℤ[t, t⁻¹][M]`, read in
`R[M][L]` at a unit `t` of `R`. -/
theorem trefoilPoly_map_eval₂_intCast (s : ℤ[T;T⁻¹]ˣ) (hs : (s : ℤ[T;T⁻¹]) = T 1) (t : Rˣ) :
    (trefoilPoly s).map (mapRingHom (LaurentPolynomial.eval₂ (Int.castRingHom R) t)) =
      trefoilPoly t := by
  simp only [trefoilPoly, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul,
    Polynomial.map_C, Polynomial.map_X, Polynomial.coe_mapRingHom, Polynomial.map_pow,
    eval₂_intCast_val_zpow s hs]

end Values

section General

variable {R : Type*} [CommRing R] [IsDomain R]

/-- A polynomial over `ℤ[t, t⁻¹][M]` whose coefficients have no common divisor there and whose
image in `R[M][L]` is a recurrence polynomial of `f` normalised over the ground ring `R` is a
recurrence polynomial of `f`. -/
theorem isIntegralRecurrencePolynomial_of_map {t : Rˣ} {f : ℤ → R} {α : ℤ[T;T⁻¹][X][X]}
    (hα : α.IsPrimitive)
    (h : IsRecurrencePolynomial t f
      (α.map (mapRingHom (LaurentPolynomial.eval₂ (Int.castRingHom R) t)))) :
    IsIntegralRecurrencePolynomial t f α := by
  rw [isRecurrencePolynomial_iff_generatesRecurrence] at h
  exact ⟨h.1, hα, h.2.2⟩

/-- If the image in `R[M][L]` of a recurrence polynomial of `f` has coefficients without a common
divisor in `R[M]`, it is a recurrence polynomial of `f` normalised over the ground ring `R`. -/
theorem IsIntegralRecurrencePolynomial.map_of_isPrimitive {t : Rˣ} {f : ℤ → R} {α : ℤ[T;T⁻¹][X][X]}
    (h : IsIntegralRecurrencePolynomial t f α)
    (hprim : (α.map (mapRingHom (LaurentPolynomial.eval₂ (Int.castRingHom R) t))).IsPrimitive) :
    IsRecurrencePolynomial t f
      (α.map (mapRingHom (LaurentPolynomial.eval₂ (Int.castRingHom R) t))) :=
  (isRecurrencePolynomial_iff_generatesRecurrence t f _).mpr ⟨h.1, hprim, h.2.2⟩

/-- A multiple of a recurrence polynomial by a unit of `ℤ[t, t⁻¹]`, a power of `t` or its
negative, is a recurrence polynomial. -/
theorem IsIntegralRecurrencePolynomial.unit_mul {t : Rˣ} {f : ℤ → R} {α : ℤ[T;T⁻¹][X][X]}
    (h : IsIntegralRecurrencePolynomial t f α) (u : ℤ[T;T⁻¹]ˣ) :
    IsIntegralRecurrencePolynomial t f (C (C (u : ℤ[T;T⁻¹])) * α) := by
  have hu : (C (LaurentPolynomial.eval₂ (Int.castRingHom R) t (u : ℤ[T;T⁻¹])) : R[X]) ≠ 0 :=
    C_ne_zero.mpr (u.isUnit.map (LaurentPolynomial.eval₂ (Int.castRingHom R) t)).ne_zero
  have himg : (C (C (u : ℤ[T;T⁻¹])) * α).map
        (mapRingHom (LaurentPolynomial.eval₂ (Int.castRingHom R) t)) =
      C (C (LaurentPolynomial.eval₂ (Int.castRingHom R) t (u : ℤ[T;T⁻¹]))) *
        α.map (mapRingHom (LaurentPolynomial.eval₂ (Int.castRingHom R) t)) := by
    rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.coe_mapRingHom, Polynomial.map_C]
  refine ⟨?_, ?_, ?_⟩
  · rw [himg]
    exact (generatesRecurrence_iff_span_ofPolynomial t f _).mpr
      ((span_ofPolynomial_C_mul t hu _).trans
        ((generatesRecurrence_iff_span_ofPolynomial t f _).mp h.1))
  · have hunit : IsUnit (C (C (u : ℤ[T;T⁻¹])) : ℤ[T;T⁻¹][X][X]) :=
      Polynomial.isUnit_C.mpr (Polynomial.isUnit_C.mpr u.isUnit)
    exact fun r hr => h.2.1 r (hunit.dvd_mul_left.mp hr)
  · intro β hβ
    rw [himg, Polynomial.natDegree_C_mul hu]
    exact h.2.2 β hβ

/-- **Uniqueness of the recurrence polynomial.**  If `ℤ[t, t⁻¹]` embeds into `R`, two recurrence
polynomials of the same function differ by a unit of `ℤ[t, t⁻¹]`. -/
theorem IsIntegralRecurrencePolynomial.exists_unit_mul {t : Rˣ}
    (hinj : Function.Injective (LaurentPolynomial.eval₂ (Int.castRingHom R) t)) {f : ℤ → R}
    {α β : ℤ[T;T⁻¹][X][X]} (hα : IsIntegralRecurrencePolynomial t f α)
    (hβ : IsIntegralRecurrencePolynomial t f β) :
    ∃ u : ℤ[T;T⁻¹]ˣ, β = C (C (u : ℤ[T;T⁻¹])) * α := by
  let _ : Algebra ℤ[T;T⁻¹] R := (LaurentPolynomial.eval₂ (Int.castRingHom R) t).toAlgebra
  have : FaithfulSMul ℤ[T;T⁻¹] R := (faithfulSMul_iff_algebraMap_injective _ _).mpr hinj
  have : UniqueFactorizationMonoid ℤ[T;T⁻¹] :=
    UniqueFactorizationMonoid.of_isLocalization (Submonoid.powers (X : ℤ[X])) _
  have hα' : IsRecurrencePolynomial t f α := hα
  have hβ' : IsRecurrencePolynomial t f β := hβ
  exact hα'.exists_unit_mul hβ'

/-- If `ℤ[t, t⁻¹]` embeds into `R`, the constant coefficient of a recurrence polynomial is not
zero: a recurrence polynomial is not divisible by `L`. -/
theorem IsIntegralRecurrencePolynomial.constantCoeff_ne_zero {t : Rˣ}
    (hinj : Function.Injective (LaurentPolynomial.eval₂ (Int.castRingHom R) t)) {f : ℤ → R}
    {α : ℤ[T;T⁻¹][X][X]} (h : IsIntegralRecurrencePolynomial t f α) : α.coeff 0 ≠ 0 := by
  let _ : Algebra ℤ[T;T⁻¹] R := (LaurentPolynomial.eval₂ (Int.castRingHom R) t).toAlgebra
  have : FaithfulSMul ℤ[T;T⁻¹] R := (faithfulSMul_iff_algebraMap_injective _ _).mpr hinj
  have h' : IsRecurrencePolynomial t f α := h
  exact h'.constantCoeff_ne_zero

/-- If `ℤ[t, t⁻¹]` embeds into `R`, a recurrence polynomial of a function has the degree in `L`
of its recurrence polynomials normalised over any subring of `R`. -/
theorem IsIntegralRecurrencePolynomial.natDegree_eq_natDegree {t : Rˣ}
    (hinj : Function.Injective (LaurentPolynomial.eval₂ (Int.castRingHom R) t)) {f : ℤ → R}
    {B : Type*} [CommRing B] [Algebra B R] [FaithfulSMul B R]
    {α : ℤ[T;T⁻¹][X][X]} {β : B[X][X]} (hα : IsIntegralRecurrencePolynomial t f α)
    (hβ : IsRecurrencePolynomial t f β) : α.natDegree = β.natDegree := by
  have hA : (α.map (mapRingHom (LaurentPolynomial.eval₂ (Int.castRingHom R) t))).natDegree =
      α.natDegree :=
    Polynomial.natDegree_map_eq_of_injective (Polynomial.map_injective _ hinj) α
  have hB : (β.map (mapRingHom (algebraMap B R))).natDegree = β.natDegree :=
    Polynomial.natDegree_map_eq_of_injective
      (Polynomial.map_injective _ (FaithfulSMul.algebraMap_injective B R)) β
  rw [← hA, ← hB]
  exact le_antisymm (hα.2.2 _ hβ.1) (hβ.2.2 _ hα.1)

end General

section Laurent

open LaurentPolynomial

/-- On `ℤ[t, t⁻¹]`, the ring homomorphism to `K[t, t⁻¹]` that sends `t` to `t` is the map of
Laurent polynomials induced by the map `ℤ → K` of the coefficients. -/
theorem eval₂_intCast_eq_mapRingHom {K : Type*} [CommRing K] (t : K[T;T⁻¹]ˣ)
    (ht : (t : K[T;T⁻¹]) = T 1) :
    LaurentPolynomial.eval₂ (Int.castRingHom K[T;T⁻¹]) t =
      AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom K) := by
  apply RingHom.ext
  intro p
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq]
  | C_mul_T k a =>
    rw [map_mul, LaurentPolynomial.eval₂_C, LaurentPolynomial.eval₂_T, laurent_val_zpow t ht,
      map_mul]
    congr 1
    · change _ = AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom K) (AddMonoidAlgebra.single 0 a)
      rw [AddMonoidAlgebra.mapRingHom_single, eq_intCast, eq_intCast]
      exact (map_intCast (LaurentPolynomial.C : K →+* K[T;T⁻¹]) a).symm
    · change _ = AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom K) (AddMonoidAlgebra.single k 1)
      rw [AddMonoidAlgebra.mapRingHom_single, map_one]
      rfl

/-- Reading an integer Laurent polynomial in `K[t, t⁻¹]` and then specialising `t` to a unit `x`
of a ring `S` is specialising the integer Laurent polynomial at `x`. -/
theorem eval₂_comp_eval₂_intCast {K S : Type*} [CommRing K] [CommRing S] (t : K[T;T⁻¹]ˣ)
    (ht : (t : K[T;T⁻¹]) = T 1) (φ : K →+* S) (x : Sˣ) :
    (LaurentPolynomial.eval₂ φ x).comp (LaurentPolynomial.eval₂ (Int.castRingHom K[T;T⁻¹]) t) =
      LaurentPolynomial.eval₂ (Int.castRingHom S) x := by
  apply RingHom.ext
  intro p
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq]
  | C_mul_T k a =>
    rw [RingHom.comp_apply, LaurentPolynomial.eval₂_C_mul_T, LaurentPolynomial.eval₂_C_mul_T,
      laurent_val_zpow t ht, map_mul, LaurentPolynomial.eval₂_T, eq_intCast, eq_intCast,
      map_intCast]

/-- The specialisation at a unit `x` of a polynomial over `ℤ[t, t⁻¹][M]`, through its image over
`K[t, t⁻¹][M]`. -/
theorem map_map_eval₂_intCast {K S : Type*} [CommRing K] [CommRing S] (t : K[T;T⁻¹]ˣ)
    (ht : (t : K[T;T⁻¹]) = T 1) (φ : K →+* S) (x : Sˣ) (α : ℤ[T;T⁻¹][X][X]) :
    (α.map (mapRingHom (LaurentPolynomial.eval₂ (Int.castRingHom K[T;T⁻¹]) t))).map
        (mapRingHom (LaurentPolynomial.eval₂ φ x)) =
      α.map (mapRingHom (LaurentPolynomial.eval₂ (Int.castRingHom S) x)) := by
  rw [Polynomial.map_map, Polynomial.mapRingHom_comp, eval₂_comp_eval₂_intCast t ht]

variable {K : Type*} [Field K] [CharZero K]

/-- In characteristic zero `ℤ[t, t⁻¹]` embeds into `K[t, t⁻¹]`. -/
theorem eval₂_intCast_injective (t : K[T;T⁻¹]ˣ) (ht : (t : K[T;T⁻¹]) = T 1) :
    Function.Injective (LaurentPolynomial.eval₂ (Int.castRingHom K[T;T⁻¹]) t) := by
  rw [eval₂_intCast_eq_mapRingHom t ht, injective_iff_map_eq_zero]
  intro s hs
  ext n
  have h1 := congrArg (fun q : K[T;T⁻¹] => q.coeff n) hs
  exact (RingHom.injective_int (Int.castRingHom K))
    ((AddMonoidAlgebra.coeff_mapRingHom ..).symm.trans (h1.trans (map_zero _).symm))

/-- Over `K[t, t⁻¹]` for a field `K` of characteristic zero, the image of a recurrence polynomial
of `f` is a recurrence polynomial of `f` normalised over `K[t, t⁻¹]`: coefficients without a
common divisor in `ℤ[t, t⁻¹][M]` have none in `K[t, t⁻¹][M]`. -/
theorem IsIntegralRecurrencePolynomial.map_laurent {t : K[T;T⁻¹]ˣ} (ht : (t : K[T;T⁻¹]) = T 1)
    {f : ℤ → K[T;T⁻¹]} {α : ℤ[T;T⁻¹][X][X]} (h : IsIntegralRecurrencePolynomial t f α) :
    IsRecurrencePolynomial t f
      (α.map (mapRingHom (LaurentPolynomial.eval₂ (Int.castRingHom K[T;T⁻¹]) t))) := by
  refine h.map_of_isPrimitive ?_
  rw [eval₂_intCast_eq_mapRingHom t ht]
  exact isPrimitive_map_int_laurent h.2.1

/-- **The recurrence polynomial can be chosen with integer coefficients.**  A function with
values in `ℤ[t, t⁻¹]`, read in `K[t, t⁻¹]` for a field `K` of characteristic zero, has a
recurrence polynomial exactly when its recurrence ideal is not zero. -/
theorem exists_isIntegralRecurrencePolynomial_iff_ne_bot (t : K[T;T⁻¹]ˣ) (ht : (t : K[T;T⁻¹]) = T 1)
    (g : ℤ → ℤ[T;T⁻¹]) :
    (∃ α : ℤ[T;T⁻¹][X][X], IsIntegralRecurrencePolynomial t
        (fun n => LaurentPolynomial.eval₂ (Int.castRingHom K[T;T⁻¹]) t (g n)) α) ↔
      recurrenceIdeal t
        (fun n => LaurentPolynomial.eval₂ (Int.castRingHom K[T;T⁻¹]) t (g n)) ≠ ⊥ := by
  have hinj := eval₂_intCast_injective t ht
  constructor
  · rintro ⟨α, hα⟩
    exact (exists_isRecurrencePolynomial_laurent_iff_ne_bot t _).mp ⟨_, hα.map_laurent ht⟩
  · intro h
    obtain ⟨β, hβ⟩ := (exists_isRecurrencePolynomial_laurent_iff_ne_bot t _).mpr h
    rw [isRecurrencePolynomial_iff_generatesRecurrence] at hβ
    simp only [generatesRecurrence_iff_span_ofPolynomial] at hβ
    obtain ⟨hprim, ⟨s, hs, hmem⟩, hmin⟩ := (isLeastGenerator_iff t _ β).mp hβ
    rw [eval₂_intCast_eq_mapRingHom t ht] at hmem hmin hinj ⊢
    obtain ⟨γ, hγ0, hdeg, hγmem⟩ := exists_int_laurent_operator t ht g
      (mul_ne_zero (C_ne_zero.mpr hs) hprim.ne_zero) hmem
    rw [natDegree_C_mul hs] at hdeg
    have : UniqueFactorizationMonoid ℤ[T;T⁻¹] :=
      UniqueFactorizationMonoid.of_isLocalization (Submonoid.powers (X : ℤ[X])) _
    let _ := Classical.arbitrary (NormalizedGCDMonoid ℤ[T;T⁻¹][X])
    have hc : (γ.content.map (AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom K))) ≠ 0 :=
      (Polynomial.map_ne_zero_iff hinj).mpr fun h => hγ0 (Polynomial.content_eq_zero_iff.mp h)
    have himg : γ.map (mapRingHom (AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom K))) =
        Polynomial.C (γ.content.map (AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom K))) *
          γ.primPart.map (mapRingHom (AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom K))) := by
      conv_lhs => rw [γ.eq_C_content_mul_primPart]
      rw [Polynomial.map_mul, Polynomial.map_C, coe_mapRingHom]
    have hα0 : γ.primPart.map (mapRingHom (AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom K))) ≠
        0 :=
      (Polynomial.map_ne_zero_iff (Polynomial.map_injective _ hinj)).mpr
        γ.isPrimitive_primPart.ne_zero
    have hdeg' : (γ.primPart.map
        (mapRingHom (AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom K)))).natDegree ≤
        β.natDegree := by
      have h1 : (γ.map (mapRingHom (AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom K)))).natDegree ≤
          β.natDegree := hdeg
      rwa [himg, natDegree_C_mul hc] at h1
    have hmem' : polyOp t
        (Polynomial.C (γ.content.map (AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom K))) *
          γ.primPart.map (mapRingHom (AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom K)))) ∈
        recurrenceIdeal t fun n => AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom K) (g n) := by
      rw [← himg]
      exact hγmem
    have key := span_eq_map_of_polyOp_C_mul_mem t _ hα0 hc hmem'
      fun δ hδ hlt => hmin δ hδ (hlt.trans_le hdeg')
    refine ⟨γ.primPart, ?_, γ.isPrimitive_primPart, ?_⟩
    · rw [eval₂_intCast_eq_mapRingHom t ht]
      exact (generatesRecurrence_iff_span_ofPolynomial t _ _).mpr key.1
    · intro β' hβ'
      rw [eval₂_intCast_eq_mapRingHom t ht]
      exact key.2 β' ((generatesRecurrence_iff_span_ofPolynomial t _ β').mp hβ')

/-- Powers of the unit `T⁻¹` of a Laurent polynomial ring. -/
theorem laurent_val_inv_zpow {A : Type*} [CommRing A] (k : ℤ) :
    (((isUnit_T (R := A) (-1)).unit ^ k : A[T;T⁻¹]ˣ) : A[T;T⁻¹]) = T (-k) := by
  have hinv : (((isUnit_T (R := A) (-1)).unit⁻¹ : A[T;T⁻¹]ˣ) : A[T;T⁻¹]) = T 1 := by
    rw [Units.inv_eq_of_mul_eq_one_right]
    rw [IsUnit.unit_spec, ← T_add]
    simp
  rw [← laurent_val_zpow _ hinv (-k), inv_zpow', neg_neg]

/-- The function computed from a braid word with coefficients in `A` is the image of the function
with integer coefficients under the ring homomorphism `ℤ[t, t⁻¹] → A[t, t⁻¹]` that sends `t` to
`t`. -/
theorem wordFunction_eq_eval₂_intCast {A : Type*} [CommRing A] (t : A[T;T⁻¹]ˣ)
    (ht : (t : A[T;T⁻¹]) = T 1) (m : ℕ) (w : List (Fin (m - 1) × Bool)) (n : ℤ) :
    ColoredJones.wordFunction A m w n =
      LaurentPolynomial.eval₂ (Int.castRingHom A[T;T⁻¹]) t
        (ColoredJones.wordFunction ℤ m w n) := by
  have hcomp : ∀ p : ℤ[T;T⁻¹],
      LaurentPolynomial.eval₂ (Int.castRingHom A[T;T⁻¹]) t
        (LaurentPolynomial.eval₂ (Int.castRingHom ℤ[T;T⁻¹]) (isUnit_T (-1)).unit p) =
      LaurentPolynomial.eval₂ (Int.castRingHom A[T;T⁻¹]) (isUnit_T (-1)).unit p := by
    intro p
    induction p using LaurentPolynomial.induction_on' with
    | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
    | C_mul_T k a =>
      rw [LaurentPolynomial.eval₂_C_mul_T, LaurentPolynomial.eval₂_C_mul_T, laurent_val_inv_zpow,
        laurent_val_inv_zpow, map_mul, eq_intCast, eq_intCast, map_intCast,
        LaurentPolynomial.eval₂_T, laurent_val_zpow t ht]
  rw [ColoredJones.wordFunction, ColoredJones.wordFunction, map_zsmul, hcomp]

/-- **The recurrence polynomial of a coloured Jones function can be chosen with integer
coefficients.**  The function computed from a braid word, with coefficients in a field `K` of
characteristic zero, has a recurrence polynomial as soon as its recurrence ideal is not zero. -/
theorem exists_isIntegralRecurrencePolynomial_wordFunction (t : K[T;T⁻¹]ˣ)
    (ht : (t : K[T;T⁻¹]) = T 1) (m : ℕ) (w : List (Fin (m - 1) × Bool))
    (h : recurrenceIdeal t (ColoredJones.wordFunction K m w) ≠ ⊥) :
    ∃ α : ℤ[T;T⁻¹][X][X], IsIntegralRecurrencePolynomial t (ColoredJones.wordFunction K m w) α := by
  have hf : ColoredJones.wordFunction K m w = fun n =>
      LaurentPolynomial.eval₂ (Int.castRingHom K[T;T⁻¹]) t
        (ColoredJones.wordFunction ℤ m w n) :=
    funext (wordFunction_eq_eval₂_intCast t ht m w)
  rw [hf] at h ⊢
  exact (exists_isIntegralRecurrencePolynomial_iff_ne_bot t ht _).mpr h

end Laurent

end QHolonomic
