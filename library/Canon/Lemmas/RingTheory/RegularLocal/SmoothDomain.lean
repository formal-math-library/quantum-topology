import Canon.Lemmas.RingTheory.RegularLocal.SmoothOfRegular
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.DedekindDomain.IntegralClosure

/-!
# Smooth domains through a point

A point of a domain of finite type over a field of characteristic zero lies on the image of a smooth
domain that meets a given open subset.  A closed subset of dimension one at the point that meets the
open subset is normalised.

## Main results

* `Algebra.exists_normalisation`: normalisation in characteristic zero.
* `AlgHom.exists_comp_eq_of_isIntegral`: points extend along integral extensions.
* `Algebra.exists_smooth_domain_through`
-/

universe u

open Module IsLocalRing

/-- **Normalisation**: a domain of finite type over a field of characteristic zero is contained in
an integrally closed one that is integral over it. -/
theorem Algebra.exists_normalisation (k : Type u) [Field k] [CharZero k] (B : Type u) [CommRing B]
    [IsDomain B] [Algebra k B] [Algebra.FiniteType k B] :
    ∃ (C : Type u) (_ : CommRing C) (_ : IsDomain C) (_ : Algebra k C) (_ : Algebra.FiniteType k C)
      (_ : IsIntegrallyClosed C) (φ : B →ₐ[k] C),
        Function.Injective φ ∧ φ.toRingHom.IsIntegral := by
  obtain ⟨s, f, hf, hfin⟩ := exists_finite_inj_algHom_of_fg k B
  let A := MvPolynomial (Fin s) k
  let : Algebra A B := f.toRingHom.toAlgebra
  have : IsScalarTower k A B := .of_algebraMap_eq fun r => (f.commutes r).symm
  have : Module.Finite A B := hfin
  have : FaithfulSMul A B := (faithfulSMul_iff_algebraMap_injective A B).2 hf
  let F := FractionRing B
  let K := FractionRing A
  let : Algebra K F := FractionRing.liftAlgebra A F
  have : FiniteDimensional K F := .of_isLocalization A B (nonZeroDivisors A)
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  let C := integralClosure A F
  have hC : Module.Finite A C := IsIntegralClosure.finite A K F C
  have hint : ∀ b : B, IsIntegral A (algebraMap B F b) := fun b =>
    (Algebra.IsIntegral.isIntegral (R := A) b).map (IsScalarTower.toAlgHom A B F)
  let φ : B →ₐ[A] C := (IsScalarTower.toAlgHom A B F).codRestrict C hint
  have : Algebra.FiniteType k C := Algebra.FiniteType.trans (S := A) inferInstance inferInstance
  refine ⟨C, inferInstance, inferInstance, inferInstance, inferInstance,
    integralClosure.isIntegrallyClosedOfFiniteExtension K, φ.restrictScalars k, fun a b h =>
      IsFractionRing.injective B F (congrArg Subtype.val h), fun c => ?_⟩
  have h : (algebraMap A C).IsIntegralElem c := Algebra.IsIntegral.isIntegral (R := A) c
  exact RingHom.IsIntegralElem.of_comp (f := algebraMap A B)
    ((congrArg (RingHom.IsIntegralElem · c) φ.comp_algebraMap).mpr h)

/-- A Noetherian local domain is a field or of dimension one if all primes that are not zero contain
one element. -/
theorem IsLocalRing.eq_maximalIdeal_of_forall_mem {R : Type*} [CommRing R] [IsDomain R]
    [IsNoetherianRing R] [IsLocalRing R] {g : R} (hg : g ≠ 0)
    (h : ∀ P : Ideal R, P.IsPrime → P ≠ ⊥ → g ∈ P) (P : Ideal R) (hP : P ≠ ⊥) (hP' : P.IsPrime) :
    P = maximalIdeal R := by
  have hm : g ∈ maximalIdeal R := le_maximalIdeal hP'.ne_top (h P hP' hP)
  let I := Ideal.span {g}
  have hI : I ≤ maximalIdeal R := (Ideal.span_singleton_le_iff_mem _).2 hm
  have hfin := Ideal.finite_minimalPrimes_of_isNoetherianRing R I
  suffices hmin : maximalIdeal R ∈ I.minimalPrimes from
    le_antisymm (le_maximalIdeal hP'.ne_top)
      (hmin.2 ⟨hP', (Ideal.span_singleton_le_iff_mem _).2 (h P hP' hP)⟩
        (le_maximalIdeal hP'.ne_top))
  by_contra hmin
  obtain ⟨a, ha, haN⟩ : ∃ a ∈ maximalIdeal R, ∀ N ∈ I.minimalPrimes, a ∉ N := by
    by_contra! hc
    obtain ⟨N, hN, hN'⟩ := (Ideal.subset_union_prime_finite hfin (f := id) ⊥ ⊥
      fun _ h _ _ => h.1.1).1 fun a ha => by simpa using hc a ha
    exact hmin (le_antisymm hN' (le_maximalIdeal hN.1.1.ne_top) ▸ hN)
  have ha0 : a ≠ 0 := fun h0 => by
    obtain ⟨N, hN, -⟩ := Ideal.exists_minimalPrimes_le hI
    exact haN N hN (h0 ▸ N.zero_mem)
  obtain ⟨Q, hQ, -⟩ := Ideal.exists_minimalPrimes_le
    ((Ideal.span_singleton_le_iff_mem _).2 ha : Ideal.span {a} ≤ maximalIdeal R)
  have haQ : a ∈ Q := (Ideal.span_singleton_le_iff_mem _).1 hQ.1.2
  have := hQ.1.1
  have hgQ := h Q hQ.1.1 fun h0 => ha0 ((Submodule.mem_bot R).1 (h0 ▸ haQ))
  obtain ⟨N, hN, hNQ⟩ := Ideal.exists_minimalPrimes_le
    ((Ideal.span_singleton_le_iff_mem _).2 hgQ : I ≤ Q)
  have := hN.1.1
  have h1 := Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes (Ideal.span {a}) Q hQ
  have hlt : N < Q := lt_of_le_of_ne hNQ fun h0 => haN N hN (h0 ▸ haQ)
  have hbot : (⊥ : Ideal R) < N := bot_lt_iff_ne_bot.2 fun h0 =>
    hg ((Submodule.mem_bot R).1 (h0 ▸ (Ideal.span_singleton_le_iff_mem _).1 hN.1.2))
  have h₁ := Ideal.height_strict_mono_of_isPrime hbot
  have h₂ := Ideal.height_strict_mono_of_isPrime hlt
  have h₃ := Order.lt_one_iff.1 (h₂.trans_le h1)
  exact not_lt_bot (h₁.trans_eq h₃)

/-- A point with values in an algebraically closed field extends along an integral extension. -/
theorem AlgHom.exists_comp_eq_of_isIntegral {k B C K : Type*} [CommRing k] [CommRing B] [CommRing C]
    [Algebra k B] [Algebra k C] [Field K] [IsAlgClosed K] [Algebra k K] {φ : B →ₐ[k] C}
    (hφ : Function.Injective φ) (hint : φ.toRingHom.IsIntegral) (x : B →ₐ[k] K) :
    ∃ y : C →ₐ[k] K, y.comp φ = x := by
  let p : Ideal B := RingHom.ker x
  have hp : p.IsPrime := RingHom.ker_isPrime x
  obtain ⟨q, hq⟩ := hint.comap_surjective hφ ⟨p, hp⟩
  let : Algebra B C := φ.toRingHom.toAlgebra
  have : Algebra.IsIntegral B C := ⟨hint⟩
  have : q.asIdeal.LiesOver p := ⟨(congr_arg PrimeSpectrum.asIdeal hq).symm⟩
  let : Algebra (B ⧸ p) K := (RingHom.kerLift x.toRingHom).toAlgebra
  have : FaithfulSMul (B ⧸ p) K :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (RingHom.kerLift_injective x.toRingHom)
  let z : C ⧸ q.asIdeal →ₐ[B ⧸ p] K := IsAlgClosed.lift
  have hz (b : B) : z (Ideal.Quotient.mk _ (φ b)) = x b := z.commutes (Ideal.Quotient.mk p b)
  exact ⟨⟨z.toRingHom.comp (Ideal.Quotient.mk _), fun r => by
    simpa using hz (algebraMap k B r)⟩, AlgHom.ext hz⟩

/-- **Smooth domains through a point.**  Let `B` be a domain of finite type over a field `k` of
characteristic zero, `x` a point of `B` in an algebraically closed field and `g ≠ 0` in `B`.  Then
there are a smooth domain over `B` in which `g` is not zero, and a point of it over `x`. -/
theorem Algebra.exists_smooth_domain_through {k B K : Type u} [Field k] [CharZero k] [CommRing B]
    [IsDomain B] [Algebra k B] [Algebra.FiniteType k B] [Field K] [IsAlgClosed K] [Algebra k K]
    (x : B →ₐ[k] K) {g : B} (hg : g ≠ 0) :
    ∃ (S : Type u) (_ : CommRing S) (_ : IsDomain S) (_ : Algebra k S) (_ : Algebra.Smooth k S)
      (φ : B →ₐ[k] S) (y : S →ₐ[k] K), y.comp φ = x ∧ φ g ≠ 0 := by
  have := Algebra.FiniteType.isNoetherianRing k B
  let T : Set (Ideal B) := {q | q.IsPrime ∧ q ≤ RingHom.ker x ∧ g ∉ q}
  obtain ⟨q, ⟨hq, hqx, hgq⟩, hmax⟩ := set_has_maximal_iff_noetherian.2 inferInstance T
    ⟨⊥, Ideal.isPrime_bot, bot_le, hg⟩
  obtain ⟨C, _, _, _, _, _, φ, hφ, hint⟩ := Algebra.exists_normalisation k (B ⧸ q)
  let x' : B ⧸ q →ₐ[k] K := Ideal.Quotient.liftₐ q x hqx
  obtain ⟨y, hy⟩ := AlgHom.exists_comp_eq_of_isIntegral hφ hint x'
  let P : Ideal C := RingHom.ker y
  have hP : P.IsPrime := RingHom.ker_isPrime y
  let R := Localization.AtPrime P
  have := Algebra.FiniteType.isNoetherianRing k C
  have hg' : algebraMap C R (φ (Ideal.Quotient.mk q g)) ≠ 0 := by
    rwa [Ne, (injective_iff_map_eq_zero' _).1
      (IsLocalization.injective R P.primeCompl_le_nonZeroDivisors),
      (injective_iff_map_eq_zero' _).1 hφ, Ideal.Quotient.eq_zero_iff_mem]
  have hR : IsPrincipalIdealRing R := by
    have : IsIntegrallyClosed R :=
      isIntegrallyClosed_of_isLocalization R P.primeCompl P.primeCompl_le_nonZeroDivisors
    have h := (tfae_of_isNoetherianRing_of_isLocalRing_of_isDomain R).out 0 3
    refine h.2 ⟨this, IsLocalRing.eq_maximalIdeal_of_forall_mem hg' fun Q hQ hQ0 => ?_⟩
    let f : B →+* R := (algebraMap C R).comp (φ.toRingHom.comp (Ideal.Quotient.mk q))
    have hqQ : q ≤ Q.comap f := fun b hb => by
      simp [f, Ideal.Quotient.eq_zero_iff_mem.2 hb]
    have hQx : Q.comap f ≤ RingHom.ker x := fun b hb => by
      have hb' : φ (Ideal.Quotient.mk q b) ∈ P := by
        by_contra hc
        exact hQ.ne_top (Ideal.eq_top_of_isUnit_mem _ hb
          (IsLocalization.map_units R (⟨_, hc⟩ : P.primeCompl)))
      exact (DFunLike.congr_fun hy (Ideal.Quotient.mk q b)).symm.trans hb'
    by_contra hgQ
    refine hmax (Q.comap f) ⟨hQ.comap f, hQx, hgQ⟩ (lt_of_le_of_ne hqQ fun h => hQ0 ?_)
    let : Algebra (B ⧸ q) C := φ.toRingHom.toAlgebra
    have : Algebra.IsIntegral (B ⧸ q) C := ⟨hint⟩
    have h0 : Q.under C = ⊥ := by
      refine Ideal.eq_bot_of_comap_eq_bot (R := B ⧸ q) (eq_bot_iff.2 fun b hb => ?_)
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
      exact Ideal.Quotient.eq_zero_iff_mem.2 (h.ge hb)
    rw [← IsLocalization.map_under P.primeCompl R Q, h0, Ideal.map_bot]
  have : Algebra.FinitePresentation k C := Algebra.FinitePresentation.of_finiteType.1 inferInstance
  obtain ⟨_, ⟨_, ⟨f, rfl⟩, rfl⟩, hf, hfs⟩ :=
    PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open
      (Algebra.mem_smoothLocus_of_isRegularLocalRing k ⟨P, hP⟩) Algebra.isOpen_smoothLocus
  have := Algebra.basicOpen_subset_smoothLocus_iff_smooth.1 hfs
  have hf0 : y f ≠ 0 := hf
  have hle : Submonoid.powers f ≤ nonZeroDivisors C :=
    powers_le_nonZeroDivisors_of_noZeroDivisors fun h => hf0 (by simp [h])
  let ι : C →ₐ[k] Localization.Away f := IsScalarTower.toAlgHom k C _
  refine ⟨Localization.Away f, inferInstance, IsLocalization.isDomain_localization hle,
    inferInstance, this, ι.comp (φ.comp (Ideal.Quotient.mkₐ k q)),
    IsLocalization.Away.liftAlgHom f hf0.isUnit, AlgHom.ext fun b => ?_, fun h => ?_⟩
  · exact (IsLocalization.Away.lift_eq f hf0.isUnit _).trans
      (DFunLike.congr_fun hy (Ideal.Quotient.mk q b))
  · refine hgq (Ideal.Quotient.eq_zero_iff_mem.1 (hφ ?_))
    exact (IsLocalization.injective _ hle (h.trans (map_zero _).symm)).trans (map_zero φ).symm
