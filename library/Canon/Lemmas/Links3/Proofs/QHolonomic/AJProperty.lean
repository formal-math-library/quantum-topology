import Canon.Bridge.Proofs.QHolonomic.Common
import Canon.Lemmas.Links3.Proofs.QHolonomic.Recurrence
import Canon.Lemmas.QHolonomic.AJChoices
import Canon.QHolonomic.AJProperty

/-!
# The AJ property

`Canon.Knot.HasAJProperty` asks that the recurrence polynomial of a knot at `t = -1` and its
A-polynomial agree up to factors that depend on `M` alone.  `QHolonomic.HasAJProperty` asks that the
first is a polynomial in `M` times the second.  So the official property is the other one together
with divisibility, and the two agree for the knots whose A-polynomial has no factor in `M` alone.

## Main results

* `Published3.Links.isRecurrencePolynomial_int_iff`: the recurrence polynomials of a sequence of
  integer Laurent polynomials are the same, over `ℤ[t, t⁻¹]` and over `ℂ[t, t⁻¹]`.
* `Published3.Links.hasAJProperty_iff`: the official property for all knots.
* `Published3.Links.hasAJProperty_iff_of_isPrimitive`: the two properties agree if the A-polynomial
  has no factor in `M` alone.
-/

open scoped Manifold LaurentPolynomial
open Polynomial QHolonomic

namespace Published3.Links

open LaurentPolynomial (isUnit_T)
open Canon (laurentComplexification variableSquare laurentComplexification_injective
  laurentComplexification_eq_eval₂)

/-- Over `ℂ[t, t⁻¹]` the recurrence polynomials with integer coefficients are the same. -/
theorem isRecurrencePolynomial_complex_iff {f : ℤ → ℂ[T;T⁻¹]} {α : ℤ[T;T⁻¹][X][X]} :
    Canon.IsRecurrencePolynomial laurentComplexification variableSquare f α ↔
      IsIntegralRecurrencePolynomial (isUnit_T (R := ℂ) 1).unit f α := by
  let _ : Algebra ℤ[T;T⁻¹] ℂ[T;T⁻¹] := laurentComplexification.toAlgebra
  have : FaithfulSMul ℤ[T;T⁻¹] ℂ[T;T⁻¹] :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 laurentComplexification_injective
  have h := Recurrence.isRecurrencePolynomial_iff (isUnit_T (R := ℂ) 1).unit f α
  rw [show variableSquare = (isUnit_T (R := ℂ) 1).unit ^ 2 from
    Units.ext (by simp [variableSquare, LaurentPolynomial.T_pow])]
  refine h.trans ?_
  rw [IsIntegralRecurrencePolynomial, ← laurentComplexification_eq_eval₂ _ (IsUnit.unit_spec _)]
  rfl

/-- The unit `t` of `ℤ[t, t⁻¹]` and its powers in `ℂ[t, t⁻¹]`. -/
theorem laurentComplexification_zpow (n : ℤ) :
    laurentComplexification (((isUnit_T (R := ℤ) 1).unit ^ n : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) =
      (((isUnit_T (R := ℂ) 1).unit ^ n : ℂ[T;T⁻¹]ˣ) : ℂ[T;T⁻¹]) := by
  rw [laurentComplexification_eq_eval₂ _ (IsUnit.unit_spec (isUnit_T 1))]
  exact eval₂_intCast_val_zpow _ (IsUnit.unit_spec _) _ n

/-- The values of an operator with integer coefficients on a sequence of integer Laurent
polynomials, read in `ℂ[t, t⁻¹]`. -/
theorem laurentComplexification_sum (J : ℤ → ℤ[T;T⁻¹]) (γ : ℤ[T;T⁻¹][X][X]) (n : ℤ) :
    laurentComplexification (γ.sum fun j a =>
        a.eval (((isUnit_T (R := ℤ) 1).unit ^ (2 * n) : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) * J (n + j)) =
      (γ.map (mapRingHom laurentComplexification)).sum fun j a =>
        a.eval (((isUnit_T (R := ℂ) 1).unit ^ (2 * n) : ℂ[T;T⁻¹]ˣ) : ℂ[T;T⁻¹]) *
          laurentComplexification (J (n + j)) := by
  rw [Polynomial.sum_def, map_sum, Polynomial.sum_eq_of_subset (fun j a =>
    a.eval (((isUnit_T (R := ℂ) 1).unit ^ (2 * n) : ℂ[T;T⁻¹]ˣ) : ℂ[T;T⁻¹]) *
      laurentComplexification (J (n + j))) (fun _ => by simp)
    (Polynomial.support_map_subset (mapRingHom laurentComplexification) γ)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, coeff_map, coe_mapRingHom, eval_map, ← laurentComplexification_zpow, eval₂_at_apply]

/-- A recurrence polynomial over `ℂ[t, t⁻¹]` with integer coefficients of a sequence of integer
Laurent polynomials is one over `ℤ[t, t⁻¹]`. -/
theorem isRecurrencePolynomial_int_of_canon {J : ℤ → ℤ[T;T⁻¹]} {α : ℤ[T;T⁻¹][X][X]}
    (h : Canon.IsRecurrencePolynomial laurentComplexification variableSquare
      (fun n => laurentComplexification (J n)) α) :
    QHolonomic.IsRecurrencePolynomial (isUnit_T (R := ℤ) 1).unit J α := by
  have hinj := laurentComplexification_injective
  obtain ⟨-, ⟨r, hr, hr'⟩, hmin⟩ := (isRecurrencePolynomial_iff_forall_eval _ _ _).1
    (isRecurrencePolynomial_of_canon _ (IsUnit.unit_spec (isUnit_T 1)) h)
  refine (isRecurrencePolynomial_iff_forall_eval _ J α).2 ⟨h.isPrimitive, ?_, fun γ hγ hlt => ?_⟩
  · have hfin : {n : ℤ | r.eval
        (((isUnit_T (R := ℂ) 1).unit ^ (2 * n) : ℂ[T;T⁻¹]ˣ) : ℂ[T;T⁻¹]) = 0}.Finite := by
      refine Set.Finite.of_finite_image (f := fun n : ℤ =>
          (((isUnit_T (R := ℂ) 1).unit ^ (2 * n) : ℂ[T;T⁻¹]ˣ) : ℂ[T;T⁻¹]))
        ((r.roots.toFinset.finite_toSet).subset ?_) fun m _ n _ h => ?_
      · rintro _ ⟨n, hn, rfl⟩
        simpa [hr] using hn
      · have h' : LaurentPolynomial.T (2 * m) = (LaurentPolynomial.T (2 * n) : ℂ[T;T⁻¹]) := by
          simpa only [laurent_val_zpow _ (IsUnit.unit_spec _)] using h
        have := AddMonoidAlgebra.single_left_injective one_ne_zero h'
        omega
    refine ⟨∏ n ∈ hfin.toFinset,
        (X - C (((isUnit_T (R := ℤ) 1).unit ^ (2 * n) : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹])),
      (monic_prod_of_monic _ _ fun n _ => monic_X_sub_C _).ne_zero, fun n => ?_⟩
    by_cases hn : n ∈ hfin.toFinset
    · rw [eval_prod, Finset.prod_eq_zero hn (by simp), zero_mul]
    · have h0 := (mul_eq_zero.1 (hr' n)).resolve_left (by simpa using hn)
      rw [← laurentComplexification_sum] at h0
      rw [hinj (h0.trans (map_zero _).symm), mul_zero]
  · obtain ⟨n, hn⟩ := hmin (γ.map (mapRingHom laurentComplexification))
      ((Polynomial.map_ne_zero_iff (Polynomial.map_injective _ hinj)).2 hγ) (by
        rwa [natDegree_map_eq_of_injective (Polynomial.map_injective _ hinj),
          natDegree_map_eq_of_injective (Polynomial.map_injective _ hinj)])
    refine ⟨n, fun h0 => hn ?_⟩
    rw [← laurentComplexification_sum, h0, map_zero]

/-- The recurrence polynomials of a sequence of integer Laurent polynomials over `ℤ[t, t⁻¹]` are its
recurrence polynomials over `ℂ[t, t⁻¹]` with integer coefficients. -/
theorem isRecurrencePolynomial_int_iff {J : ℤ → ℤ[T;T⁻¹]} {α : ℤ[T;T⁻¹][X][X]} :
    Canon.IsRecurrencePolynomial laurentComplexification variableSquare
        (fun n => laurentComplexification (J n)) α ↔
      QHolonomic.IsRecurrencePolynomial (isUnit_T (R := ℤ) 1).unit J α := by
  refine ⟨isRecurrencePolynomial_int_of_canon, fun h => ?_⟩
  have hinj := laurentComplexification_injective
  -- the operator with complex coefficients annihilates the sequence
  obtain ⟨s, hs, hmem⟩ := h.exists_polyOp_C_mul_mem
  have hne : recurrenceIdeal (isUnit_T (R := ℂ) 1).unit
      (fun n => laurentComplexification (J n)) ≠ ⊥ := by
    refine (Submodule.ne_bot_iff _).2
      ⟨polyOp _ ((C s * α).map (mapRingHom laurentComplexification)), ?_, fun h0 => ?_⟩
    · refine (polyOp_mem_recurrenceIdeal_iff _ _ _).2 fun n => ?_
      rw [← laurentComplexification_sum, (polyOp_mem_recurrenceIdeal_iff _ _ _).1 hmem n, map_zero]
    · have h1 := congrArg (LocalizedTorus.ofTorus (isUnit_T (R := ℂ) 1).unit) h0
      rw [map_zero, ofTorus_polyOp, ofPolynomial_eq_zero_iff,
        Polynomial.map_eq_zero_iff (Polynomial.map_injective _ hinj)] at h1
      exact mul_ne_zero (C_ne_zero.2 hs) h.2.1.ne_zero h1
  rw [laurentComplexification_eq_eval₂ _ (IsUnit.unit_spec (isUnit_T 1))] at hne
  obtain ⟨β, hβ⟩ := (exists_isIntegralRecurrencePolynomial_iff_ne_bot _
    (IsUnit.unit_spec (isUnit_T 1)) J).2 hne
  rw [← laurentComplexification_eq_eval₂ _ (IsUnit.unit_spec (isUnit_T 1))] at hβ
  obtain ⟨u, rfl⟩ := (isRecurrencePolynomial_int_of_canon
    (isRecurrencePolynomial_complex_iff.2 hβ)).exists_unit_mul_int h
  exact isRecurrencePolynomial_complex_iff.2 (hβ.unit_mul u)

/-- `M`-essential equality does not change under an extension of the field of coefficients. -/
theorem isMEssentiallyEqual_map_iff {k l : Type*} [Field k] [Field l] (φ : k →+* l)
    {f g : k[X][X]} :
    IsMEssentiallyEqual (f.map (mapRingHom φ)) (g.map (mapRingHom φ)) ↔
      IsMEssentiallyEqual f g := by
  have hφ : Function.Injective (mapRingHom φ) := Polynomial.map_injective _ φ.injective
  have hφ' : Function.Injective (Polynomial.map (mapRingHom φ)) := Polynomial.map_injective _ hφ
  constructor
  · rintro ⟨a, b, ha, hb, h⟩
    rcases eq_or_ne g 0 with rfl | hg
    · rw [Polynomial.map_zero, mul_zero, mul_eq_zero, C_eq_zero] at h
      rw [hφ' ((h.resolve_left ha).trans (Polynomial.map_zero _).symm)]
      exact ⟨1, 1, one_ne_zero, one_ne_zero, rfl⟩
    have hf : f ≠ 0 := by
      rintro rfl
      rw [Polynomial.map_zero, mul_zero, eq_comm, mul_eq_zero, C_eq_zero] at h
      exact hg (hφ' ((h.resolve_left hb).trans (Polynomial.map_zero _).symm))
    have hdeg : f.natDegree = g.natDegree := by
      have := congrArg natDegree h
      rwa [natDegree_C_mul ha, natDegree_C_mul hb, natDegree_map_eq_of_injective hφ,
        natDegree_map_eq_of_injective hφ] at this
    have hlead : a * mapRingHom φ f.leadingCoeff = b * mapRingHom φ g.leadingCoeff := by
      have := congrArg (fun p => coeff p f.natDegree) h
      simp only [coeff_C_mul, coeff_map] at this
      rwa [leadingCoeff, leadingCoeff, ← hdeg]
    refine ⟨g.leadingCoeff, f.leadingCoeff, leadingCoeff_ne_zero.2 hg, leadingCoeff_ne_zero.2 hf,
      hφ' (mul_left_cancel₀ (C_ne_zero.2 ha) ?_)⟩
    rw [Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_C, ← mul_assoc,
      ← mul_assoc, ← C_mul, ← C_mul, hlead, C_mul, C_mul]
    linear_combination C (mapRingHom φ g.leadingCoeff) * h
  · rintro ⟨a, b, ha, hb, h⟩
    refine ⟨mapRingHom φ a, mapRingHom φ b, (map_ne_zero_iff _ hφ).2 ha,
      (map_ne_zero_iff _ hφ).2 hb, ?_⟩
    rw [← Polynomial.map_C, ← Polynomial.map_C, ← Polynomial.map_mul, ← Polynomial.map_mul, h]

variable {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} {J : ℤ → ℤ[T;T⁻¹]}
  {α : ℤ[T;T⁻¹][X][X]} {A : MvPolynomial (Fin 2) ℤ}

/-- The value of a recurrence polynomial at `t = -1`, read over the complex numbers. -/
theorem map_map_eq_reduceAtNegOne (α : ℤ[T;T⁻¹][X][X]) :
    (α.map (mapRingHom (LaurentPolynomial.eval₂ (Int.castRingHom ℚ) (-1)))).map
      (mapRingHom (algebraMap ℚ ℂ)) = Canon.reduceAtNegOne α := by
  rw [Polynomial.map_map, Polynomial.mapRingHom_comp, Canon.reduceAtNegOne, coe_mapRingHom]
  congr 2
  refine RingHom.ext fun p => ?_
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq]
  | C_mul_T n a =>
    rw [RingHom.comp_apply, Canon.atNegOne, LaurentPolynomial.eval₂_C_mul_T,
      LaurentPolynomial.eval₂_C_mul_T, map_mul]
    congr 1
    simp

/-- An A-polynomial with rational coefficients, read over the complex numbers. -/
theorem map_aeval_eq_toIterated (A : MvPolynomial (Fin 2) ℤ) :
    (MvPolynomial.aeval ![X, C X] A : ℚ[X][X]).map (mapRingHom (algebraMap ℚ ℂ)) =
      APolynomial.toIterated (MvPolynomial.map (Int.castRingHom ℂ) A) := by
  rw [← APolynomial.aeval_eq_toIterated_map]
  induction A using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, Polynomial.map_add, hp, hq, map_add]
  | mul_X p i hp =>
    rw [map_mul, Polynomial.map_mul, hp, map_mul]
    congr 1
    fin_cases i <;> simp

/-- The AJ property of the other part of the library is `M`-essential equality over the rational numbers, for
each choice of the data. -/
theorem hasAJProperty_canon_iff (hJ : ColoredJones.IsJonesFunction K.toSphere J)
    (hα : QHolonomic.IsRecurrencePolynomial (isUnit_T 1).unit J α)
    (hA : Knot.IsAPolynomial K.toSphere A) :
    K.toPeriodOneKnot.HasAJProperty ↔ IsMEssentiallyEqual
      (α.map (mapRingHom (LaurentPolynomial.eval₂ (Int.castRingHom ℚ) (-1))))
      (MvPolynomial.aeval ![X, C X] A : ℚ[X][X]) := by
  rw [← isMEssentiallyEqual_map_iff (algebraMap ℚ ℂ), map_map_eq_reduceAtNegOne,
    map_aeval_eq_toIterated]
  constructor
  · rintro ⟨B, hB, D, hD, β, hβ, -, -, a, b, ha, hb, e⟩
    obtain rfl := hJ.eq_coloredJones (.refl _) hD
    obtain ⟨u, rfl⟩ := hα.exists_unit_mul_int (isRecurrencePolynomial_int_of_canon hβ)
    obtain ⟨c, hc, hAB⟩ := exists_C_mul_toIterated_eq (.refl _) hA hB
    refine ⟨C (c * Canon.atNegOne u) * a, b, mul_ne_zero (C_ne_zero.2 (mul_ne_zero hc
      (u.isUnit.map _).ne_zero)) ha, hb, ?_⟩
    rw [map_mul, Canon.reduceAtNegOne, coe_mapRingHom, Polynomial.map_C, coe_mapRingHom,
      Polynomial.map_C] at e
    rw [hAB, C_mul, C_mul, C_mul, Canon.reduceAtNegOne, coe_mapRingHom]
    linear_combination C (C c) * e
  · rintro ⟨a, b, ha, hb, e⟩
    obtain ⟨D, hD⟩ := K.toPeriodOne.exists_represents
    obtain rfl := hJ.eq_coloredJones (.refl _) hD
    obtain ⟨B, hB⟩ := Canon.CharacterVariety.exists_isReducedKnotAPolynomial K.toPeriodOneKnot
    obtain ⟨c, hc, hAB⟩ := exists_C_mul_toIterated_eq (.refl _) hA hB
    refine ⟨_, hB, D, hD, α, isRecurrencePolynomial_int_iff.2 hα,
      Recurrence.mEssentiallyEqual_iff.2 ⟨fun h0 => ?_, a, C c * b, ha,
        mul_ne_zero (C_ne_zero.2 hc) hb, ?_⟩⟩
    · obtain ⟨x, μ, ℓ, -, -, hsq, -⟩ := hA
      rw [h0, mul_zero, eq_comm, mul_eq_zero, C_eq_zero, map_eq_zero_iff _
        APolynomial.toIterated.injective] at e
      exact e.elim hb hsq.ne_zero
    · rw [e, hAB, C_mul]
      ring

/-- The official AJ property is an equation for each choice of the data. -/
theorem hasAJProperty_iff_exists (hJ : ColoredJones.IsJonesFunction K.toSphere J)
    (hα : QHolonomic.IsRecurrencePolynomial (isUnit_T 1).unit J α)
    (hA : Knot.IsAPolynomial K.toSphere A) :
    QHolonomic.HasAJProperty K.toSphere ↔ ∃ f : ℚ[X], f ≠ 0 ∧
      α.map (mapRingHom (LaurentPolynomial.eval₂ (Int.castRingHom ℚ) (-1))) =
        C f * (MvPolynomial.aeval ![X, C X] A : ℚ[X][X]) := by
  constructor
  · rintro ⟨J', α', A₀, f, hJ', hα', hA', hf, e⟩
    obtain ⟨c, d, hc, hd, e1, e2⟩ := exists_map_eq_mul_of_isJonesFunction
      (LaurentPolynomial.eval₂ (Int.castRingHom ℚ) (-1)) hJ hα hA hJ' hα' hA'
    rw [aeval_X_sub_one_mul] at e2
    refine ⟨C (d / c) * f, mul_ne_zero (C_ne_zero.2 (div_ne_zero hd hc)) hf,
      mul_left_cancel₀ (C_ne_zero.2 (C_ne_zero.2 hc)) ?_⟩
    have hcd : (C (C c) : ℚ[X][X]) * C (C (d / c) * f) = C f * C (C d) := by
      rw [← C_mul, ← C_mul, ← mul_assoc, ← C_mul, mul_div_cancel₀ d hc, mul_comm]
    rw [← e1, e, mul_assoc (C f), e2, ← mul_assoc (C (C c)), hcd, mul_assoc]
  · rintro ⟨f, hf, e⟩
    obtain ⟨A₀, hA₀⟩ := Knot.exists_isAPolynomial_X_sub_one_mul K.toSphere
    rcases hA.eq_or_eq_neg hA₀ with h | h
    · refine ⟨J, α, A₀, f, hJ, hα, hA₀, hf, ?_⟩
      rw [e, mul_assoc, ← aeval_X_sub_one_mul, h]
    · refine ⟨J, α, A₀, -f, hJ, hα, hA₀, neg_ne_zero.2 hf, ?_⟩
      rw [e, mul_assoc, ← aeval_X_sub_one_mul, h, C_neg, map_neg]
      ring

/-- The official AJ property is that of the other part of the library together with divisibility: the
A-polynomial, with its factor `L - 1`, divides the recurrence polynomial at `t = -1`. -/
theorem hasAJProperty_iff (hJ : ColoredJones.IsJonesFunction K.toSphere J)
    (hα : QHolonomic.IsRecurrencePolynomial (isUnit_T 1).unit J α)
    (hA : Knot.IsAPolynomial K.toSphere A) :
    QHolonomic.HasAJProperty K.toSphere ↔ K.toPeriodOneKnot.HasAJProperty ∧
      (MvPolynomial.aeval ![X, C X] A : ℚ[X][X]) ∣
        α.map (mapRingHom (LaurentPolynomial.eval₂ (Int.castRingHom ℚ) (-1))) := by
  rw [hasAJProperty_iff_exists hJ hα hA, hasAJProperty_canon_iff hJ hα hA]
  constructor
  · rintro ⟨f, hf, e⟩
    exact ⟨⟨1, f, one_ne_zero, hf, by rw [C_1, one_mul, e]⟩, Dvd.intro_left _ e.symm⟩
  · rintro ⟨⟨a, b, ha, hb, e⟩, g, hg⟩
    have hA0 : (MvPolynomial.aeval ![X, C X] A : ℚ[X][X]) ≠ 0 := fun h0 => by
      have h1 := map_aeval_eq_toIterated A
      obtain ⟨x, μ, ℓ, -, -, hsq, -⟩ := hA
      rw [h0, Polynomial.map_zero, eq_comm,
        map_eq_zero_iff _ APolynomial.toIterated.injective] at h1
      exact hsq.ne_zero h1
    have hab : C a * g = C b := by
      refine mul_left_cancel₀ hA0 ?_
      rw [mul_comm _ (C b), ← e, hg]
      ring
    have hdeg : g.natDegree = 0 := by
      rw [← natDegree_C_mul ha, hab, natDegree_C]
    obtain ⟨f, rfl⟩ := natDegree_eq_zero.1 hdeg
    refine ⟨f, ?_, by rw [hg, mul_comm]⟩
    rintro rfl
    rw [C_0, mul_zero, eq_comm, C_eq_zero] at hab
    exact hb hab

/-- If the A-polynomial of a knot has no factor that depends on `M` alone, the two AJ properties
agree for this knot. -/
theorem hasAJProperty_iff_of_isPrimitive (hA : Knot.IsAPolynomial K.toSphere A)
    (h : (MvPolynomial.aeval ![X, C X] A : ℚ[X][X]).IsPrimitive) :
    K.toPeriodOneKnot.HasAJProperty ↔ QHolonomic.HasAJProperty K.toSphere := by
  obtain ⟨D, hD⟩ := K.toPeriodOne.exists_represents
  have hJ : ColoredJones.IsJonesFunction K.toSphere D.coloredJones := by
    obtain ⟨J, hJ⟩ := ColoredJones.exists_isJonesFunction ℤ K.toSphere
    rwa [hJ.eq_coloredJones (.refl _) hD] at hJ
  obtain ⟨α, hα⟩ : ∃ α : ℤ[T;T⁻¹][X][X],
      QHolonomic.IsRecurrencePolynomial (isUnit_T 1).unit D.coloredJones α := by
    obtain ⟨P, hP, hmem⟩ := ((ColoredJones.isJonesFunction_coloredJones (R := ℂ) (.refl _) hD _
      (IsUnit.unit_spec (isUnit_T 1))).exists_recurrence _ (IsUnit.unit_spec (isUnit_T 1))).1
    obtain ⟨β, hβ⟩ := (exists_isIntegralRecurrencePolynomial_iff_ne_bot _
      (IsUnit.unit_spec (isUnit_T 1)) D.coloredJones).2 ((Submodule.ne_bot_iff _).2 ⟨P, hmem, hP⟩)
    rw [← laurentComplexification_eq_eval₂ _ (IsUnit.unit_spec (isUnit_T 1))] at hβ
    exact ⟨β, isRecurrencePolynomial_int_of_canon (isRecurrencePolynomial_complex_iff.2 hβ)⟩
  rw [hasAJProperty_iff hJ hα hA, and_iff_left_of_imp]
  intro h'
  obtain ⟨a, b, ha, hb, e⟩ := (hasAJProperty_canon_iff hJ hα hA).1 h'
  have hdvd : a ∣ b := by
    have h2 := dvd_content_iff_C_dvd.2 (Dvd.intro _ e)
    rw [content_C_mul, h.content_eq_one, mul_one] at h2
    exact dvd_normalize_iff.1 h2
  obtain ⟨f, rfl⟩ := hdvd
  refine Dvd.intro_left (C f) (mul_left_cancel₀ (C_ne_zero.2 ha) ?_)
  rw [e, C_mul, mul_assoc]

end Published3.Links
