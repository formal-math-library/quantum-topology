import Canon.Other.Proofs.Lemmas.CharacterVariety.Eigenvalue.Germ
import Canon.Other.Proofs.Lemmas.KnotPolynomial.Recurrence.Reduction
import Canon.Other.Proofs.Lemmas.KnotPolynomial.TwoBridgeAJ.MonicAnnihilator

/-!
# The recurrence polynomial at `t = -1` against an irreducible A-polynomial

An annihilator that is at `t = -1` the A-polynomial makes the recurrence polynomial at `t = -1`
divide the latter. If `A`, the A-polynomial without `L - 1`, is irreducible over `ℤ`, a divisor
with the root `L = 1` and degree at least two is all of `(L - 1) A` up to a factor in `M`.

## Main results

* `Canon.KnotPolynomial.mEssentiallyEqual_of_span_localizedModule`
-/

noncomputable section

open Polynomial LaurentPolynomial Canon.CharacterVariety Canon.Skein Canon.Skein.Torus
  Canon.QuantumTorus

namespace Canon.KnotPolynomial

/-- The reduction of a recurrence polynomial with coefficients read in `ℂ(M)`. -/
lemma toLaurent_reduce_normalOrdered (α : (ℤ[T;T⁻¹])[X][X]) :
    AddMonoidAlgebra.mapRingHom ℤ laurentToRatFuncComplex
        (reduceTorusAtNegOne (normalOrdered variableSquare laurentComplexification α)) =
      toLaurent ((reduceAtNegOne α).map (algebraMap ℂ[X] (RatFunc ℂ))) := by
  induction α using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [normalOrdered, Polynomial.sum_add_index _ _ _ (by simp [term])
      (fun i a b => by simp [term]), map_add, map_add, map_add, Polynomial.map_add, map_add]
    exact congrArg₂ (· + ·) hp hq
  | monomial j a =>
    have h : ∀ p : ℂ[X], laurentToRatFuncComplex (toLaurent p) = algebraMap ℂ[X] (RatFunc ℂ) p := by
      refine RingHom.congr_fun (f := laurentToRatFuncComplex.comp toLaurent)
        (Polynomial.ringHom_ext (fun r => ?_) ?_)
      · simp [laurentToRatFuncComplex]
      · simp [laurentToRatFuncComplex]
    rw [normalOrdered, Polynomial.sum_monomial_index _ _ (by simp [term]),
      reduceTorusAtNegOne_term, mapRingHom_toLaurent, ← LaurentPolynomial.single_eq_C_mul_T,
      AddMonoidAlgebra.mapRingHom_single, h, Polynomial.map_map,
      evalNegOne_comp_laurentComplexification, reduceAtNegOne, Polynomial.coe_mapRingHom,
      Polynomial.map_monomial, Polynomial.map_monomial, ← Polynomial.C_mul_X_pow_eq_monomial,
      toLaurent_C_mul_X_pow, ← LaurentPolynomial.single_eq_C_mul_T, Polynomial.coe_mapRingHom]

/-- A Laurent polynomial without negative exponents is a polynomial. -/
lemma exists_toLaurent_eq {R : Type*} [Semiring R] (f : R[T;T⁻¹])
    (h : ∀ k, f.coeff k ≠ 0 → 0 ≤ k) : ∃ p : R[X], toLaurent p = f := by
  refine ⟨∑ k ∈ f.coeff.support, Polynomial.C (f.coeff k) * Polynomial.X ^ k.toNat, ?_⟩
  conv_rhs => rw [← AddMonoidAlgebra.sum_coeff_single f]
  rw [map_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [toLaurent_C_mul_X_pow, ← LaurentPolynomial.single_eq_C_mul_T,
    Int.toNat_of_nonneg (h k (Finsupp.mem_support_iff.1 hk))]

variable {f : ℤ → ℂ[T;T⁻¹]} {α : (ℤ[T;T⁻¹])[X][X]}

/-- An annihilator that keeps its top coefficient at `t = -1` is there a multiple of the
recurrence polynomial, whose degree does not drop. -/
theorem map_reduceAtNegOne_dvd
    (hα : IsRecurrencePolynomial laurentComplexification variableSquare f α)
    {P : QuantumTorus ℂ[T;T⁻¹] variableSquare} (hP : P ∈ recurrenceIdeal variableSquare f) {n : ℕ}
    (hwin : InWindow variableSquare (n + 1) P) {F : (RatFunc ℂ)[X]}
    (hF : AddMonoidAlgebra.mapRingHom ℤ laurentToRatFuncComplex (reduceTorusAtNegOne P) =
      toLaurent F) (htop : F.coeff n ≠ 0) :
    (reduceAtNegOne α).map (algebraMap ℂ[X] (RatFunc ℂ)) ∣ F ∧
      (reduceAtNegOne α).natDegree = α.natDegree := by
  classical
  have hinj : Function.Injective laurentComplexification := fun p q hpq => by
    ext i
    simpa [laurentComplexification] using congrArg (fun x : ℂ[T;T⁻¹] => x.coeff i) hpq
  have hdeg : (α.map (Polynomial.mapRingHom laurentComplexification)).natDegree = α.natDegree :=
    Polynomial.natDegree_map_eq_of_injective (Polynomial.map_injective _ hinj) _
  have hPn : AddMonoidAlgebra.mapRingHom ℤ evalNegOne
      (P.coeff (QShift.of variableSquare (n : ℤ))) ≠ 0 := fun h => htop <| by
    have e := congrArg (fun x : (RatFunc ℂ)[T;T⁻¹] => x.coeff (n : ℤ)) hF
    simp only [AddMonoidAlgebra.coeff_mapRingHom, coeff_reduceTorusAtNegOne, h, map_zero,
      Polynomial.toLaurent_apply, AddMonoidAlgebra.mapDomain] at e
    rw [AddMonoidAlgebra.coeff_ofCoeff, Finsupp.mapDomain_apply Nat.cast_injective] at e
    exact e.symm
  refine ⟨?_, le_antisymm Polynomial.natDegree_map_le (le_natDegree_of_ne_zero ?_)⟩
  swap
  · simpa [hdeg] using reduceAtNegOne_coeff_natDegree_ne_zero hα hP hwin hPn
  obtain ⟨g, Q, hg, hgP, hQ⟩ := exists_reduced_relation_inWindow hα hP hwin
  obtain ⟨q, hq⟩ := exists_toLaurent_eq
    (AddMonoidAlgebra.mapRingHom ℤ laurentToRatFuncComplex (reduceTorusAtNegOne Q)) fun k hk => by
    by_contra hneg
    refine hk ?_
    have h0 : Q.coeff (QShift.of variableSquare k) = 0 := by_contra fun h => hneg <| by
      simpa using (hQ _ h).1
    simp [coeff_reduceTorusAtNegOne, h0]
  have h := congrArg (fun x => AddMonoidAlgebra.mapRingHom ℤ laurentToRatFuncComplex
    (reduceTorusAtNegOne x)) hgP
  simp only [map_mul, hF, ← hq, toLaurent_reduce_normalOrdered, reduceTorusAtNegOne_term,
    mapRingHom_toLaurent, T_zero, mul_one,
    show ∀ r, AddMonoidAlgebra.mapRingHom ℤ laurentToRatFuncComplex (LaurentPolynomial.C r) =
      LaurentPolynomial.C (laurentToRatFuncComplex r) from
        fun r => AddMonoidAlgebra.mapRingHom_single _ _ _] at h
  rw [← toLaurent_C, ← map_mul, ← map_mul] at h
  have hc : laurentToRatFuncComplex (toLaurent (g.map evalNegOne)) ≠ 0 := fun h0 => hg <|
    Polynomial.toLaurent_eq_zero.1 (laurentToRatFuncComplex_injective (h0.trans (map_zero _).symm))
  exact ((Polynomial.isUnit_C.2 (isUnit_iff_ne_zero.2 hc)).dvd_mul_left).1
    (Dvd.intro_left _ (Polynomial.toLaurent_injective h).symm)

/-- The value at `t = -1` of an integral Laurent polynomial. -/
def atNegOneInt : ℤ[T;T⁻¹] →+* ℤ := LaurentPolynomial.eval₂ (RingHom.id ℤ) (-1 : ℤˣ)

/-- Putting `t = -1` gives integers. -/
lemma intCast_comp_atNegOneInt : (Int.castRingHom ℂ).comp atNegOneInt = atNegOne := by
  refine RingHom.ext fun a => ?_
  induction a using LaurentPolynomial.induction_on' with
  | add a b ha hb => simp only [map_add, ha, hb]
  | C_mul_T n r =>
    simp only [RingHom.comp_apply, atNegOneInt, atNegOne, LaurentPolynomial.eval₂_C_mul_T]
    rcases Int.even_or_odd n with h | h <;> simp [h.neg_one_zpow]

/-- A divisor of `(L - 1) A` with integral coefficients, the root `L = 1` and degree at least two
is associated to it over `ℂ(M)` if `A` is irreducible over `ℤ`. -/
theorem associated_map_of_irreducible {B E : ℤ[X][X]} (hB : Irreducible B)
    (hroot : (E.map (mapRingHom (Int.castRingHom ℂ))).eval 1 = 0)
    (hdvd : (E.map (mapRingHom (Int.castRingHom ℂ))).map (algebraMap ℂ[X] (RatFunc ℂ)) ∣
      ((Polynomial.X - 1) * B.map (mapRingHom (Int.castRingHom ℂ))).map
        (algebraMap ℂ[X] (RatFunc ℂ)))
    (hdeg : B.natDegree ≠ 0 → 2 ≤ E.natDegree) :
    Associated ((E.map (mapRingHom (Int.castRingHom ℂ))).map (algebraMap ℂ[X] (RatFunc ℂ)))
      (((Polynomial.X - 1) * B.map (mapRingHom (Int.castRingHom ℂ))).map
        (algebraMap ℂ[X] (RatFunc ℂ))) := by
  set c : ℤ[X] →+* RatFunc ℂ :=
    (algebraMap ℂ[X] (RatFunc ℂ)).comp (mapRingHom (Int.castRingHom ℂ))
  have hc : Function.Injective c :=
    (RatFunc.algebraMap_injective ℂ).comp (Polynomial.map_injective _ Int.cast_injective)
  set ι := algebraMap ℤ[X] (FractionRing ℤ[X])
  set j : FractionRing ℤ[X] →+* RatFunc ℂ := IsFractionRing.lift hc
  have hj : j.comp ι = c := RingHom.ext fun x => IsFractionRing.lift_algebraMap hc x
  have hE : (E.map (mapRingHom (Int.castRingHom ℂ))).map (algebraMap ℂ[X] (RatFunc ℂ)) =
      (E.map ι).map j := by rw [Polynomial.map_map, Polynomial.map_map, hj]
  have hT : ((Polynomial.X - 1) * B.map (mapRingHom (Int.castRingHom ℂ))).map
      (algebraMap ℂ[X] (RatFunc ℂ)) = ((Polynomial.X - 1) * B.map ι).map j := by
    simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_one,
      Polynomial.map_map, hj, c]
  rw [hE, hT] at hdvd ⊢
  rw [Polynomial.map_dvd_map' j] at hdvd
  obtain ⟨e, he⟩ : Polynomial.X - 1 ∣ E.map ι := by
    rw [← Polynomial.map_dvd_map' j, ← hE, Polynomial.map_sub, Polynomial.map_X,
      Polynomial.map_one]
    have h1 : Polynomial.X - Polynomial.C (1 : ℂ[X]) ∣ E.map (mapRingHom (Int.castRingHom ℂ)) :=
      dvd_iff_isRoot.2 hroot
    simpa using Polynomial.map_dvd (algebraMap ℂ[X] (RatFunc ℂ)) h1
  have hX1 : (Polynomial.X - 1 : (FractionRing ℤ[X])[X]) ≠ 0 := X_sub_C_ne_zero 1
  rw [he] at hdvd ⊢
  rw [mul_dvd_mul_iff_left hX1] at hdvd
  refine Associated.map (Polynomial.mapRingHom j) (Associated.mul_left _ ?_)
  have hι : Function.Injective ι := IsFractionRing.injective _ _
  rcases eq_or_ne B.natDegree 0 with hB0 | hB0
  · have hu : IsUnit (B.map ι) := by
      rw [Polynomial.isUnit_iff_degree_eq_zero, Polynomial.degree_eq_natDegree
        ((Polynomial.map_ne_zero_iff hι).2 hB.ne_zero), Polynomial.natDegree_map_eq_of_injective hι,
        hB0, Nat.cast_zero]
    exact (associated_one_iff_isUnit.2 (isUnit_of_dvd_unit hdvd hu)).trans
      (associated_one_iff_isUnit.2 hu).symm
  · have hirr : Irreducible (B.map ι) :=
      (hB.isPrimitive hB0).irreducible_iff_irreducible_map_fraction_map.1 hB
    refine (hirr.dvd_iff.1 hdvd).resolve_left (fun hu => ?_) |>.symm
    have h1 := congrArg Polynomial.natDegree he
    rw [Polynomial.natDegree_map_eq_of_injective hι, Polynomial.natDegree_mul hX1 hu.ne_zero,
      Polynomial.natDegree_eq_zero_of_isUnit hu, add_zero,
      ← Polynomial.C_1, Polynomial.natDegree_X_sub_C] at h1
    exact absurd h1 (by have := hdeg hB0; omega)

/-- Polynomials associated over `ℂ(M)` differ by factors in `M`. -/
theorem mEssentiallyEqual_of_associated {a b : ℂ[X][X]} (ha : a ≠ 0)
    (h : Associated (a.map (algebraMap ℂ[X] (RatFunc ℂ)))
      (b.map (algebraMap ℂ[X] (RatFunc ℂ)))) : MEssentiallyEqual a b := by
  have hι := RatFunc.algebraMap_injective ℂ
  have hb : b ≠ 0 := by
    rintro rfl
    rw [Polynomial.map_zero, associated_zero_iff_eq_zero, Polynomial.map_eq_zero_iff hι] at h
    exact ha h
  obtain ⟨u, hu⟩ := h
  obtain ⟨r, hr, hru⟩ := Polynomial.isUnit_iff.1 u.isUnit
  refine ⟨ha, hb, r.num, r.denom, RatFunc.num_ne_zero hr.ne_zero, r.denom_ne_zero,
    Polynomial.map_injective _ hι ?_⟩
  have hrd : algebraMap ℂ[X] (RatFunc ℂ) r.num = algebraMap ℂ[X] (RatFunc ℂ) r.denom * r :=
    (div_eq_iff ((map_ne_zero_iff _ hι).2 r.denom_ne_zero)).1 r.num_div_denom |>.trans (mul_comm _
        _)
  rw [Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_C, ← hu, ← hru,
    hrd, map_mul]
  ring

variable {G : Type*} [Group G] {μ lam : G} {K : Knot}
  {θ : SkeinAlgebra Torus.orientation ℂ[T;T⁻¹] tUnit →ₗ[ℂ[T;T⁻¹]]
    SkeinModule K.complementOrientation ℂ[T;T⁻¹] tUnit}
  {Ψ : SkeinModule K.complementOrientation ℂ[T;T⁻¹] tUnit →ₗ[ℂ[T;T⁻¹]] ℤ → ℂ[T;T⁻¹]}
  {Φ : SkeinAlgebra Torus.orientation ℂ[T;T⁻¹] tUnit →ₗ[ℂ[T;T⁻¹]] ℤ → ℂ[T;T⁻¹]}
  {ψ : K.LocalizedSkeinModule →+ EigenvalueGerm μ lam}

open scoped Manifold TensorProduct

/-- If as many classes as the degree of the A-polynomial span the localised skein module, the
A-polynomial without `L - 1` is irreducible over `ℤ`, and the recurrence polynomial has the root
`L = 1` at `t = -1` and, unless the A-polynomial is linear, degree at least two, then the
recurrence polynomial is the A-polynomial at `t = -1` up to a factor in `M`. -/
theorem mEssentiallyEqual_of_span_localizedModule {A : ℂ[X][X]}
    (hA : IsAPolynomialOf μ lam ((Polynomial.X - 1) * A))
    (hmer : ∀ L U, K.IsMeridianExtension L U → ∀ n,
      Ψ (SkeinModule.mk _ _ _ U) n =
        -(((tUnit ^ (2 * n) : ℂ[T;T⁻¹]ˣ) : ℂ[T;T⁻¹]) +
          ((tUnit ^ (-(2 * n)) : ℂ[T;T⁻¹]ˣ) : ℂ[T;T⁻¹])) * Ψ (SkeinModule.mk _ _ _ L) n)
    (hΦ : IsPeripheralPairing Φ) (hθΨ : ∀ y, Ψ (θ y) = Φ y)
    (hψ : ∀ a x, ψ (a • x) =
      algebraMap (RatFunc ℂ) _ (LocalizedMeridianRing.residue a) * ψ x)
    (hψ₀ : ∀ k : ℕ, ψ (skeinClass (θ (threaded tUnit (k : ℤ) 0))) =
      (-1) ^ k * ((longitudeGerm μ lam : EigenvalueGerm μ lam) ^ k +
        (((longitudeGerm μ lam)⁻¹ : (EigenvalueGerm μ lam)ˣ) : EigenvalueGerm μ lam) ^ k))
    (hψ₁ : ∀ k : ℕ, ψ (skeinClass (θ (threaded tUnit (k : ℤ) 1))) =
      -((longitudeGerm μ lam : EigenvalueGerm μ lam) ^ k * algebraMap (RatFunc ℂ) _ RatFunc.X +
        (((longitudeGerm μ lam)⁻¹ : (EigenvalueGerm μ lam)ˣ) : EigenvalueGerm μ lam) ^ k *
          algebraMap (RatFunc ℂ) _ RatFunc.X⁻¹))
    {d : ℕ} (hd : ((Polynomial.X - 1) * A).natDegree = d) (g : Fin d → K.LocalizedSkeinModule)
    (hg : Submodule.span LocalizedMeridianRing (Set.range g) = ⊤)
    (hirr : ∃ B : ℤ[X][X], Irreducible B ∧
      B.map (Polynomial.mapRingHom (Int.castRingHom ℂ)) = A)
    {α : (ℤ[T;T⁻¹])[X][X]}
    (hα : IsRecurrencePolynomial laurentComplexification variableSquare (Φ 1) α)
    (hroot : (reduceAtNegOne α).eval 1 = 0) (hdeg : A.natDegree ≠ 0 → 2 ≤ α.natDegree) :
    MEssentiallyEqual (reduceAtNegOne α) ((Polynomial.X - 1) * A) := by
  obtain ⟨B, hB, rfl⟩ := hirr
  set a := ((Polynomial.X - 1) * B.map (Polynomial.mapRingHom (Int.castRingHom ℂ))).map
    (algebraMap ℂ[X] (RatFunc ℂ)) with ha
  have had : a.natDegree = d := by
    rw [ha, Polynomial.natDegree_map_eq_of_injective (RatFunc.algebraMap_injective ℂ), hd]
  subst had
  have ha0 : a ≠ 0 := (Polynomial.map_ne_zero_iff (RatFunc.algebraMap_injective ℂ)).2 hA.1.ne_zero
  obtain ⟨P, hP, hwin, F, hF, hPF⟩ := exists_annihilator_minimalEquation hmer hΦ hθΨ hψ hψ₀ hψ₁
    ha0 (fun f hf => hA.dvd_of_aeval_longitudeGerm hf) g hg
  have htop : F.coeff a.natDegree ≠ 0 := by
    rw [Polynomial.natDegree_eq_of_degree_eq (Polynomial.degree_eq_degree_of_associated hF)]
    exact Polynomial.leadingCoeff_ne_zero.2 (hF.ne_zero_iff.1 ha0)
  obtain ⟨hdvd, hdeg'⟩ := map_reduceAtNegOne_dvd hα hP hwin hPF htop
  have hE : (α.map (Polynomial.mapRingHom atNegOneInt)).map
      (Polynomial.mapRingHom (Int.castRingHom ℂ)) = reduceAtNegOne α := by
    rw [Polynomial.map_map, reduceAtNegOne, Polynomial.coe_mapRingHom, ← intCast_comp_atNegOneInt]
    congr 1
    exact Polynomial.ringHom_ext (fun r => by simp) (by simp)
  refine mEssentiallyEqual_of_associated (reduceAtNegOne_ne_zero hα.isPrimitive) ?_
  rw [← hE]
  refine associated_map_of_irreducible hB (hE ▸ hroot) (hE ▸ hdvd.trans hF.symm.dvd) fun h => ?_
  have hinj : Function.Injective (Polynomial.mapRingHom (Int.castRingHom ℂ)) :=
    Polynomial.map_injective _ Int.cast_injective
  rw [← Polynomial.natDegree_map_eq_of_injective hinj, hE, hdeg']
  exact hdeg (by rwa [Polynomial.natDegree_map_eq_of_injective hinj])

end Canon.KnotPolynomial

end
