import Canon.Lemmas.ClassicalLanglands.DeRham.BaseChangeDerivation
import Canon.Lemmas.ClassicalLanglands.LocalFrame.Dimension
import Canon.Lemmas.MainEquivalence.Covectors.ModuleRules
import Canon.Lemmas.MainEquivalence.Vacuum.CleanCoefficients
import Canon.Lemmas.MainEquivalence.Vacuum.CleanExact
import Canon.Lemmas.MainEquivalence.Vacuum.HomogeneousCoefficients

/-!
# Koszul complexes of modules on which a field acts

A field acts on a module over the operators on a chart with weighted coordinates. If the operators
of these coordinates, with coefficients in the field, meet the characteristic variety cleanly, then
their Koszul complex over the constants has cohomology in at most one degree, and in this degree if
and only if the origin lies in the characteristic variety.

## Main definition

* `SatakeTheory.CoarseFunctor.Joint.weightedKoszul`: the Koszul complex of a module.

## Main result

* `SatakeTheory.CoarseFunctor.Joint.exactAt_weightedKoszul_iff`
-/

noncomputable section

universe u

open CategoryTheory TensorProduct Koszul DerivedGeometry

/-- Exactness of a Koszul complex does not depend on the scalars. -/
theorem Koszul.exactAt_koszulComplex_congr {A B M : Type*} [CommRing A] [CommRing B]
    [AddCommGroup M] [Module A M] [Module B M] {n : ℕ} {f : Fin n → Module.End A M}
    {g : Fin n → Module.End B M} (h : ∀ i x, f i x = g i x)
    (hf : ∀ i j, ModuleCat.ofHom (f i) ≫ ModuleCat.ofHom (f j) =
      ModuleCat.ofHom (f j) ≫ ModuleCat.ofHom (f i))
    (hg : ∀ i j, ModuleCat.ofHom (g i) ≫ ModuleCat.ofHom (g j) =
      ModuleCat.ofHom (g j) ≫ ModuleCat.ofHom (g i)) {m : ℤ} :
    (CochainComplex.koszulComplex n (fun i ↦ ModuleCat.ofHom (f i)) hf).ExactAt m ↔
      (CochainComplex.koszulComplex n (fun i ↦ ModuleCat.ofHom (g i)) hg).ExactAt m := by
  have h1 (a : Finset (Fin n) → M) : deriv f a = deriv g a := funext fun t ↦ by
    simp only [deriv_apply, h]
  simp only [exactAt_koszulComplex_iff _ _ rfl, mem_cocycles, h1]

namespace DifferentialFrame.WeightedCoordinates

section Origin

variable {A R D : Type*} [CommRing R] [Ring D] {n : ℕ} {Φ : DifferentialFrame R D n}

/-- **Weighted coordinates are coordinates** over the constants. -/
theorem isCoordinate [CommRing A] [Algebra A R] [Algebra A D] (W : Φ.WeightedCoordinates A) :
    Φ.IsCoordinate A where
  der_algebraMap i a := Φ.coeff_injective <| by
    have h := Φ.op_coeff i (algebraMap A R a)
    rw [W.coeff_algebraMap, Algebra.commutes] at h
    simpa using h
  span_eq_top := by
    classical
    refine eq_top_iff.2 ((Pi.basisFun R (Fin n)).span_eq.symm.le.trans (Submodule.span_mono ?_))
    rintro _ ⟨j, rfl⟩
    exact ⟨W.coord j, funext fun i ↦ by simp [W.der_coord, Pi.single_apply]⟩

/-- **The covector at the origin**, with the values of the character, gives the point where all
operators and their partners vanish. -/
theorem exists_asIdeal_eq_origin [Field A] [Algebra A R] [Algebra A D]
    (W : Φ.WeightedCoordinates A) {M L : Type*} [AddCommGroup M] [Module D M] [CommRing L]
    [IsDomain L] {q : R →+* L} {η : Fin n → L} (h : Φ.IsCharacteristic M q η)
    (hq : ∀ i, q (W.coord i) = 0) (hη : ∀ i, η i = q (algebraMap A R (W.value i))) :
    ∃ P ∈ Φ.characteristicPrimes M, P.asIdeal = W.origin := by
  have h₁ : W.origin ≤ (PrimeSpectrum.comap (MvPolynomial.eval₂Hom q η) ⊥).asIdeal := by
    refine Ideal.span_le.2 (Set.union_subset ?_ ?_) <;> rintro _ ⟨i, rfl⟩ <;>
      refine Ideal.mem_comap.2 (Ideal.mem_bot.2 ?_) <;> by_cases hi : 0 < W.weight i
    · exact (eval₂_symbol_of_pos q η hi).trans (sub_eq_zero.2 (hη i))
    · exact (eval₂_symbol_of_nonpos q η hi).trans (hq i)
    · exact (eval₂_partnerSymbol_of_pos q η hi).trans (hq i)
    · exact (eval₂_partnerSymbol_of_nonpos q η hi).trans
        ((hη i).trans (by rw [W.value_eq_zero i (by omega), map_zero, map_zero]))
  have h₂ := (PrimeSpectrum.comap (MvPolynomial.eval₂Hom q η) ⊥).isPrime.ne_top
  exact ⟨_, h, ((isMaximal_origin (ne_top_of_le_ne_top h₂ h₁)).eq_of_le h₂ h₁).symm⟩

end Origin

theorem operator_withCoefficients {k R D : Type*} [Field k] [CommRing R] [Algebra k R] [Ring D]
    [Algebra k D] {n : ℕ} {Φ : DifferentialFrame R D n} (W : Φ.WeightedCoordinates k) (A : Type*)
    [CommRing A] [Algebra k A] (i : Fin n) :
    (W.withCoefficients A).operator i = 1 ⊗ₜ W.operator i := by
  by_cases hi : 0 < W.weight i
  · rw [W.operator_of_pos hi, tmul_sub]
    refine (operator_of_pos (W := W.withCoefficients A) hi).trans (congrArg (_ - ·) ?_)
    rw [← Algebra.TensorProduct.includeRight_apply, AlgHom.commutes]
    exact (IsScalarTower.algebraMap_apply k A (A ⊗[k] D) _).symm
  · rw [W.operator_of_nonpos hi]
    exact operator_of_nonpos (W := W.withCoefficients A) hi

/-- The Euler operator with coefficients acts as that without. -/
theorem eulerEnd_withCoefficients {k R A : Type u} [Field k] [CharZero k] [CommRing R] [Algebra k R]
    [CommRing A] [Algebra k A] {n : ℕ} {c : CoordinateSystem k R (Fin n)}
    (W : c.differentialFrame.WeightedCoordinates k) {M : ModuleCat.{u} (differentialOperators k R)}
    (β : A →ₐ[k] End M) [Module ℚ M] :
    letI := coefficientModule β
    (W.withCoefficients A).eulerEnd M = W.eulerEnd M := by
  let := coefficientModule β
  refine LinearMap.ext fun x ↦ (congrArg (· • x) (W.euler_withCoefficients A)).trans ?_
  refine (tmul_smul_coefficientModule β 1 _ x).trans ?_
  rw [map_one]
  rfl

end DifferentialFrame.WeightedCoordinates

namespace SatakeTheory.CoarseFunctor.Joint

variable {k R : Type u} [Field k] [CharZero k] [CommRing R] [Algebra k R] {n : ℕ}
  {c : CoordinateSystem k R (Fin n)} (W : c.differentialFrame.WeightedCoordinates k)

open ModuleCat in
/-- The Koszul complex of the operators of weighted coordinates on a module. -/
abbrev weightedKoszul (M : ModuleCat.{u} (differentialOperators k R)) :
    CochainComplex (ModuleCat.{u} k) ℤ :=
  CochainComplex.koszulComplex n (fun i => ModuleCat.ofHom (W.toEnd M i)) W.ofHom_toEnd_comm

variable {W} {K : Type u} [Field K] [Algebra k K] [Algebra.Smooth k R]
  {M : ModuleCat.{u} (differentialOperators k R)} (β : K →ₐ[k] End M) {J : Finset (Fin n)}

open ModuleCat in
/-- **The Koszul complex of a module on which a field acts**: it is exact in all degrees but one,
and in this degree if and only if the origin does not lie in the characteristic variety. -/
theorem exactAt_weightedKoszul_iff [Module ℚ M] (hE : ⨆ μ, (W.eulerEnd M).eigenspace μ = ⊤)
    (hJ : letI := coefficientModule β; (W.withCoefficients K).IsClean J M) {m : ℤ} :
    letI := coefficientModule β
    (weightedKoszul W M).ExactAt m ↔ (m = -J.card →
      ∀ P ∈ (c.differentialFrame.withCoefficients W.coeff_algebraMap K).characteristicPrimes M,
        P.asIdeal ≠ (W.withCoefficients K).origin) := by
  let := coefficientModule β
  let : Module K M := Module.compHom M (algebraMap K (K ⊗[k] differentialOperators k R))
  have : IsScalarTower K (K ⊗[k] differentialOperators k R) M :=
    ⟨fun a b x ↦ (congrArg (· • x) (Algebra.smul_def a b)).trans (mul_smul _ b x)⟩
  let : Algebra ℚ K := ((algebraMap k K).comp (algebraMap ℚ k)).toAlgebra
  have : IsNoetherianRing (K ⊗[k] R) := Algebra.FiniteType.isNoetherianRing K _
  rw [← W.eulerEnd_withCoefficients β] at hE
  refine (exactAt_koszulComplex_congr (fun i x ↦ ?_) _
    (W.withCoefficients K).ofHom_toEnd_comm).trans ?_
  · refine ((congrArg (· • x) (W.operator_withCoefficients K i)).trans
      ((tmul_smul_coefficientModule β 1 _ x).trans ?_)).symm
    rw [map_one]
    rfl
  by_cases hm : m = -J.card
  · have : CharZero K := algebraRat.charZero K
    have : IsRegularRing (K ⊗[k] R) := (Algebra.smooth_iff_isRegularRing K _).1 inferInstance
    let : Algebra R (K ⊗[k] R) := Algebra.TensorProduct.rightAlgebra
    rw [forall_prop_of_true hm, hm]
    exact hJ.exactAt_neg_card_iff (W.withCoefficients K).isCoordinate (fun _ _ ↦ inferInstance)
      (fun P _ ↦ (c.baseChange K (K ⊗[k] R)).height_add_ringKrullDim_quotient_mvPolynomial P) hE
  · exact iff_of_true (hJ.exactAt_koszulComplex hE hm) fun h ↦ (hm h).elim

end SatakeTheory.CoarseFunctor.Joint

end
