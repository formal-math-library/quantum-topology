import Canon.QHolonomic.RecurrencePolynomial
import Canon.QHolonomic.MEssentialEquality
import Canon.Lemmas.QHolonomic.RecurrenceGenerators

/-!
# Criteria for recurrence polynomials

The notion `QHolonomic.IsRecurrencePolynomial` is stated in the localised quantum torus.  This
file gives the forms in which it is used in proofs.

## Main results

* `QHolonomic.isRecurrencePolynomial_iff_generatesRecurrence`: the notion with coefficients
  normalised over the ground ring itself.
* `QHolonomic.isRecurrencePolynomial_iff_forall_eval`: the pointwise criterion, in terms of the
  values of the function alone.
* `QHolonomic.IsRecurrencePolynomial.exists_polyOp_C_mul_mem`: a recurrence polynomial
  annihilates the function after multiplication by a nonzero polynomial in `M`.
* `QHolonomic.IsRecurrencePolynomial.constantCoeff_ne_zero`: a recurrence polynomial is not
  divisible by `L`.
* `QHolonomic.IsRecurrencePolynomial.exists_unit_mul`,
  `QHolonomic.IsRecurrencePolynomial.exists_unit_mul_laurent`: two recurrence polynomials of a
  function differ by a unit of the ring over which their coefficients are normalised.
* `QHolonomic.exists_isRecurrencePolynomial_iff_ne_bot`,
  `QHolonomic.exists_isRecurrencePolynomial_laurent_iff_ne_bot`: a function has a recurrence
  polynomial exactly when its recurrence ideal is not zero.
* `QHolonomic.isRecurrencePolynomial_trefoilSeq`,
  `QHolonomic.isMEssentiallyEqual_map_trefoilPoly`: the recurrence polynomial of the coloured
  Jones function of the right-handed trefoil, and its value at a square root of `1`.
-/

namespace QHolonomic

open Polynomial

section General

variable {R : Type*} [CommRing R] [IsDomain R]

omit [IsDomain R] in
/-- The operator `polyOp t α` of the lemmas on generators is the operator
`polynomialOperator t α` of the definition of recurrence polynomials. -/
theorem polyOp_eq_polynomialOperator (t : Rˣ) (α : R[X][X]) :
    polyOp t α = polynomialOperator t α :=
  rfl

/-- A polynomial `α = ∑ α_j(M) L^j` generates the extended recurrence ideal of `f` if and only if
the Laurent polynomial in `L` with the coefficients `α_j` generates it in the localised torus. -/
theorem generatesRecurrence_iff_span_ofPolynomial (t : Rˣ) (f : ℤ → R) (α : R[X][X]) :
    GeneratesRecurrence t f α ↔
      Ideal.span {LocalizedTorus.ofPolynomial t α} =
        Ideal.map (LocalizedTorus.ofTorus t) (recurrenceIdeal t f) := by
  rw [← ofTorus_polyOp, polyOp_eq_polynomialOperator]
  rfl

/-- For coefficients normalised over the ground ring itself, a polynomial `α` in `L` over `R[M]`
is a recurrence polynomial of `f` if and only if it generates the extended recurrence ideal of
`f`, it is primitive, and no generator has a smaller degree in `L`. -/
theorem isRecurrencePolynomial_iff_generatesRecurrence (t : Rˣ) (f : ℤ → R) (α : R[X][X]) :
    IsRecurrencePolynomial t f α ↔
      GeneratesRecurrence t f α ∧ α.IsPrimitive ∧
        ∀ β : R[X][X], GeneratesRecurrence t f β → α.natDegree ≤ β.natDegree := by
  rw [IsRecurrencePolynomial, Algebra.algebraMap_self, Polynomial.mapRingHom_id,
    Polynomial.map_id]

/-- **The pointwise criterion for recurrence polynomials.**  A polynomial `α = ∑ α_j(M) L^j` is a
recurrence polynomial of `f`, with coefficients normalised over the ground ring, if and only if
it is primitive, the sequence `n ↦ s(t ^ (2 n)) * ∑ α_j(t ^ (2 n)) f (n + j)` vanishes for some
nonzero polynomial `s`, and no nonzero `γ = ∑ γ_j(M) L^j` of smaller degree in `L` satisfies
`∑ γ_j(t ^ (2 n)) f (n + j) = 0` for all `n`. -/
theorem isRecurrencePolynomial_iff_forall_eval (t : Rˣ) (f : ℤ → R) (α : R[X][X]) :
    IsRecurrencePolynomial t f α ↔
      α.IsPrimitive ∧
        (∃ s : R[X], s ≠ 0 ∧ ∀ n : ℤ, s.eval ((t ^ (2 * n) : Rˣ) : R) *
          (α.sum fun j a => a.eval ((t ^ (2 * n) : Rˣ) : R) * f (n + j)) = 0) ∧
        ∀ γ : R[X][X], γ ≠ 0 → γ.natDegree < α.natDegree →
          ∃ n : ℤ, (γ.sum fun j a => a.eval ((t ^ (2 * n) : Rˣ) : R) * f (n + j)) ≠ 0 := by
  have h1 : ∀ s : R[X], polyOp t (C s * α) ∈ recurrenceIdeal t f ↔
      ∀ n : ℤ, s.eval ((t ^ (2 * n) : Rˣ) : R) *
        (α.sum fun j a => a.eval ((t ^ (2 * n) : Rˣ) : R) * f (n + j)) = 0 := by
    intro s
    rw [mem_recurrenceIdeal]
    constructor
    · intro h n
      rw [← torusAction_polyOp, ← torusAction_polyOp_C_mul, h]
      rfl
    · intro h
      funext n
      rw [torusAction_polyOp_C_mul, torusAction_polyOp, h]
      rfl
  have h2 : ∀ γ : R[X][X], polyOp t γ ∉ recurrenceIdeal t f ↔
      ∃ n : ℤ, (γ.sum fun j a => a.eval ((t ^ (2 * n) : Rˣ) : R) * f (n + j)) ≠ 0 := by
    intro γ
    rw [polyOp_mem_recurrenceIdeal_iff, not_forall]
  have h3 := isLeastGenerator_iff t (recurrenceIdeal t f) α
  simp only [h1, h2] at h3
  simp only [isRecurrencePolynomial_iff_generatesRecurrence,
    generatesRecurrence_iff_span_ofPolynomial]
  exact h3

/-- A recurrence polynomial annihilates the function after multiplication by a nonzero
polynomial in `M`. -/
theorem IsRecurrencePolynomial.exists_polyOp_C_mul_mem {t : Rˣ} {f : ℤ → R} {α : R[X][X]}
    (h : IsRecurrencePolynomial t f α) :
    ∃ s : R[X], s ≠ 0 ∧ polyOp t (C s * α) ∈ recurrenceIdeal t f := by
  obtain ⟨s, hs, hs'⟩ := ((isRecurrencePolynomial_iff_forall_eval t f α).mp h).2.1
  refine ⟨s, hs, ?_⟩
  rw [mem_recurrenceIdeal]
  funext n
  rw [torusAction_polyOp_C_mul, torusAction_polyOp, hs']
  rfl

section CoefficientRing

variable {A : Type*} [CommRing A] [Algebra A R] [FaithfulSMul A R]

/-- The constant coefficient of a recurrence polynomial is not zero: a recurrence polynomial is
not divisible by `L`. -/
theorem IsRecurrencePolynomial.constantCoeff_ne_zero {t : Rˣ} {f : ℤ → R} {α : A[X][X]}
    (h : IsRecurrencePolynomial t f α) : α.coeff 0 ≠ 0 := by
  have hinj : Function.Injective (Polynomial.map (mapRingHom (algebraMap A R))) :=
    Polynomial.map_injective _ (Polynomial.map_injective _ (FaithfulSMul.algebraMap_injective A R))
  have : Nontrivial A := (algebraMap A R).domain_nontrivial
  intro h0
  have hne : α.map (mapRingHom (algebraMap A R)) ≠ 0 := fun h' =>
    h.2.1.ne_zero (hinj (h'.trans (Polynomial.map_zero _).symm))
  have h0' : (α.map (mapRingHom (algebraMap A R))).coeff 0 = 0 := by
    rw [Polynomial.coeff_map, h0, map_zero]
  obtain ⟨β, hdeg, hβ⟩ := exists_natDegree_lt_span_eq t hne h0'
  have := h.2.2 β ((generatesRecurrence_iff_span_ofPolynomial t f β).mpr
    (hβ.trans ((generatesRecurrence_iff_span_ofPolynomial t f _).mp h.1)))
  omega

/-- **Uniqueness of the recurrence polynomial.**  Two recurrence polynomials of the same
function whose coefficients are normalised over a ring `A` with greatest common divisors differ
by a unit of `A`. -/
theorem IsRecurrencePolynomial.exists_unit_mul [IsDomain A] [IsGCDMonoid A] {t : Rˣ} {f : ℤ → R}
    {α β : A[X][X]} (hα : IsRecurrencePolynomial t f α) (hβ : IsRecurrencePolynomial t f β) :
    ∃ u : Aˣ, β = C (C (u : A)) * α := by
  have hinj1 : Function.Injective (mapRingHom (algebraMap A R)) :=
    Polynomial.map_injective _ (FaithfulSMul.algebraMap_injective A R)
  have h0 : ∀ {γ : A[X][X]}, IsRecurrencePolynomial t f γ →
      (γ.map (mapRingHom (algebraMap A R))).coeff 0 ≠ 0 := by
    intro γ hγ h0
    rw [Polynomial.coeff_map] at h0
    exact hγ.constantCoeff_ne_zero (hinj1 (h0.trans (map_zero _).symm))
  have key : ∀ {α β : A[X][X]}, IsRecurrencePolynomial t f α → IsRecurrencePolynomial t f β →
      α ∣ β := by
    intro α β hα hβ
    have hspan : Ideal.span {LocalizedTorus.ofPolynomial t
          (α.map (mapRingHom (algebraMap A R)))} =
        Ideal.span {LocalizedTorus.ofPolynomial t (β.map (mapRingHom (algebraMap A R)))} :=
      ((generatesRecurrence_iff_span_ofPolynomial t f _).mp hα.1).trans
        ((generatesRecurrence_iff_span_ofPolynomial t f _).mp hβ.1).symm
    obtain ⟨c, -, hc⟩ := exists_coeff_eq_mul_of_span_eq t (h0 hα) (h0 hβ) hspan
    have hcross : ∀ j : ℕ, α.coeff 0 * β.coeff j = β.coeff 0 * α.coeff j := by
      intro j
      apply hinj1
      apply IsFractionRing.injective R[X] (ScaledField R t)
      have e0 := hc 0
      have ej := hc j
      simp only [Polynomial.coeff_map] at e0 ej
      rw [map_mul, map_mul, map_mul, map_mul, ej, e0]
      ring
    apply hα.2.1.dvd_of_fraction_map_dvd_fraction_map (K := FractionRing A[X])
    have hne : algebraMap A[X] (FractionRing A[X]) (α.coeff 0) ≠ 0 := fun h =>
      hα.constantCoeff_ne_zero
        (IsFractionRing.injective A[X] (FractionRing A[X]) (h.trans (map_zero _).symm))
    refine ⟨C (algebraMap A[X] (FractionRing A[X]) (β.coeff 0) /
      algebraMap A[X] (FractionRing A[X]) (α.coeff 0)), ?_⟩
    ext1 j
    rw [Polynomial.coeff_map, Polynomial.coeff_mul_C, Polynomial.coeff_map, ← mul_div_assoc,
      eq_div_iff hne, ← map_mul, ← map_mul, mul_comm (β.coeff j), hcross j, mul_comm]
  exact exists_unit_of_associated (associated_of_dvd_dvd (key hα hβ) (key hβ hα))

end CoefficientRing

/-- Over a domain with greatest common divisors, a function has a recurrence polynomial exactly
when its recurrence ideal is not zero. -/
theorem exists_isRecurrencePolynomial_iff_ne_bot [IsGCDMonoid R] (t : Rˣ) (f : ℤ → R) :
    (∃ α : R[X][X], IsRecurrencePolynomial t f α) ↔ recurrenceIdeal t f ≠ ⊥ := by
  constructor
  · rintro ⟨α, hα⟩ hbot
    rw [isRecurrencePolynomial_iff_generatesRecurrence] at hα
    have h1 := (generatesRecurrence_iff_span_ofPolynomial t f α).mp hα.1
    rw [hbot, Ideal.map_bot, Ideal.span_singleton_eq_bot, ofPolynomial_eq_zero_iff] at h1
    exact hα.2.1.ne_zero h1
  · intro h
    obtain ⟨α, hprim, h0, hgen⟩ := exists_primitive_generator t (recurrenceIdeal t f) h
    exact ⟨α, (isRecurrencePolynomial_iff_generatesRecurrence t f α).mpr
      ⟨(generatesRecurrence_iff_span_ofPolynomial t f α).mpr hgen, hprim, fun β hβ =>
        natDegree_le_of_span_eq t h0
          (hgen.trans ((generatesRecurrence_iff_span_ofPolynomial t f β).mp hβ).symm)⟩⟩

end General

section Laurent

open LaurentPolynomial

/-- Over the Laurent polynomials `K[t, t⁻¹]` over a field, the ground rings of the coloured Jones
functions, two recurrence polynomials of the same function differ by a unit of `K[t, t⁻¹]`. -/
theorem IsRecurrencePolynomial.exists_unit_mul_laurent {K : Type*} [Field K] {t : K[T;T⁻¹]ˣ}
    {f : ℤ → K[T;T⁻¹]} {α β : K[T;T⁻¹][X][X]} (hα : IsRecurrencePolynomial t f α)
    (hβ : IsRecurrencePolynomial t f β) :
    ∃ u : K[T;T⁻¹]ˣ, β = Polynomial.C (Polynomial.C (u : K[T;T⁻¹])) * α := by
  have : UniqueFactorizationMonoid K[T;T⁻¹] :=
    UniqueFactorizationMonoid.of_isLocalization (Submonoid.powers (X : K[X])) _
  exact hα.exists_unit_mul hβ

/-- Over `K[t, t⁻¹]` for a field `K`, a function has a recurrence polynomial exactly when its
recurrence ideal is not zero. -/
theorem exists_isRecurrencePolynomial_laurent_iff_ne_bot {K : Type*} [Field K] (t : K[T;T⁻¹]ˣ)
    (f : ℤ → K[T;T⁻¹]) :
    (∃ α : K[T;T⁻¹][X][X], IsRecurrencePolynomial t f α) ↔ recurrenceIdeal t f ≠ ⊥ := by
  have : UniqueFactorizationMonoid K[T;T⁻¹] :=
    UniqueFactorizationMonoid.of_isLocalization (Submonoid.powers (X : K[X])) _
  exact exists_isRecurrencePolynomial_iff_ne_bot t f

/-- **The recurrence polynomial of the right-handed trefoil.**  Over `K[t, t⁻¹]` for a domain
`K`, the operator
`(t⁴ M¹⁰ - M⁶) L² - (t² M¹⁰ + t⁻¹⁸ - t⁻¹⁰ M⁶ - t⁻¹⁴ M⁴) L + (t⁻¹⁶ - t⁻⁴ M⁴)` is a recurrence
polynomial of the sequence `trefoilSeq t`. -/
theorem isRecurrencePolynomial_trefoilSeq {K : Type*} [CommRing K] [IsDomain K]
    (t : K[T;T⁻¹]ˣ) (ht : (t : K[T;T⁻¹]) = T 1) :
    IsRecurrencePolynomial t (trefoilSeq t) (trefoilPoly t) :=
  (isRecurrencePolynomial_iff_generatesRecurrence t _ _).mpr
    ⟨(generatesRecurrence_iff_span_ofPolynomial t _ _).mpr (span_trefoilPoly t ht),
      trefoilPoly_isPrimitive t (fun h => by
        have := laurent_zpow_eq_one t ht (k := 8) (by exact_mod_cast h)
        omega),
      fun β hβ => natDegree_le_of_span_eq t (trefoilPoly_coeff_zero_ne_zero t)
        ((span_trefoilPoly t ht).trans
          ((generatesRecurrence_iff_span_ofPolynomial t _ β).mp hβ).symm)⟩

end Laurent

section Classical

/-- The polynomial of the right-handed trefoil at a square root of `1`: if `φ t` is a square root
of `1` in a domain, the image of `trefoilPoly t` is `M`-essentially equal to
`(L - 1) (L M⁶ + 1)`. -/
theorem isMEssentiallyEqual_map_trefoilPoly {R S : Type*} [CommRing R] [CommRing S] [IsDomain S]
    (t : Rˣ) (φ : R →+* S) (h : φ t * φ t = 1) :
    IsMEssentiallyEqual ((trefoilPoly t).map (mapRingHom φ))
      ((X - 1) * (C (X ^ 6) * X + 1)) := by
  refine ⟨1, X ^ 4 - 1, one_ne_zero, ?_, ?_⟩
  · have := X_pow_sub_C_ne_zero (R := S) (n := 4) (by norm_num) 1
    rwa [C_1] at this
  · rw [trefoilPoly_map t φ h, C_1, one_mul, mul_assoc]

open LaurentPolynomial in
/-- The recurrence polynomial of the right-handed trefoil at `t = -1`: over a field `K`, the
image of `trefoilPoly t` under the evaluation of the Laurent polynomials at `-1` is
`M`-essentially equal to `(L - 1) (L M⁶ + 1)`. -/
theorem isMEssentiallyEqual_map_trefoilPoly_neg_one {K : Type*} [Field K] (t : K[T;T⁻¹]ˣ)
    (ht : (t : K[T;T⁻¹]) = T 1) :
    IsMEssentiallyEqual
      ((trefoilPoly t).map (mapRingHom (LaurentPolynomial.eval₂ (RingHom.id K) (-1))))
      ((X - 1) * (Polynomial.C (X ^ 6) * X + 1)) :=
  isMEssentiallyEqual_map_trefoilPoly t _ (by
    rw [ht, LaurentPolynomial.eval₂_T, zpow_one]
    simp)

end Classical

end QHolonomic
