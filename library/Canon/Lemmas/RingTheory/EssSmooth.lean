/-
Formally smooth algebras that are essentially of finite type.
-/
import Canon.Lemmas.RingTheory.RegularLocal.Domain
import Canon.Lemmas.RingTheory.RegularLocal.Smooth
import Mathlib.RingTheory.Smooth.Flat
import Mathlib.RingTheory.Unramified.Finite

/-!
# Formally smooth algebras essentially of finite type

* `Algebra.FormallySmooth.isRegularLocalRing`: over a field their local rings are regular;
* `Algebra.FormallySmooth.flat_of_essFiniteType`: over a noetherian ring they are flat;
* `Algebra.FormallySmooth.of_forall_exists_away`: formal smoothness is local on the algebra;
* `Algebra.FormallyEtale.range`: the image of an étale algebra in a field is étale.
-/

open IsLocalization

open scoped TensorProduct

namespace Algebra

/-- Local rings of an algebra that is formally smooth and essentially of finite type over a field
are regular. -/
theorem FormallySmooth.isRegularLocalRing (k : Type*) {A : Type*} [Field k] [CommRing A]
    [Algebra k A] [EssFiniteType k A] [FormallySmooth k A] (P : Ideal A) [P.IsPrime] :
    IsRegularLocalRing (Localization.AtPrime P) := by
  let A₀ := EssFiniteType.subalgebra k A
  let p : Ideal A₀ := P.comap (algebraMap A₀ A)
  have : IsLocalization.AtPrime (Localization.AtPrime P) p :=
    isLocalization_isLocalization_atPrime_isLocalization (EssFiniteType.submonoid k A) _ P
  let e : Localization.AtPrime p ≃ₐ[A₀] Localization.AtPrime P :=
    IsLocalization.algEquiv p.primeCompl _ _
  have : FormallySmooth A (Localization.AtPrime P) := .of_isLocalization P.primeCompl
  have : FormallySmooth k (Localization.AtPrime P) := .comp k A _
  have hp : (⟨p, inferInstance⟩ : PrimeSpectrum A₀) ∈ smoothLocus k A₀ :=
    FormallySmooth.of_equiv (e.restrictScalars k).symm
  have := isRegularLocalRing_of_mem_smoothLocus k _ hp
  exact IsRegularLocalRing.of_ringEquiv e.toRingEquiv

/-- Formally smooth algebras that are essentially of finite type over a noetherian ring are flat. -/
theorem FormallySmooth.flat_of_essFiniteType (R A : Type*) [CommRing R] [CommRing A] [Algebra R A]
    [IsNoetherianRing R] [EssFiniteType R A] [FormallySmooth R A] : Module.Flat R A := by
  let A₀ := EssFiniteType.subalgebra R A
  obtain ⟨n, f, hf⟩ := FiniteType.iff_quotient_mvPolynomial''.1 (inferInstance : FiniteType R A₀)
  let T := (EssFiniteType.submonoid R A).comap f
  let g : Localization T →ₐ[R] A := IsLocalization.liftAlgHom (M := T)
    (f := (IsScalarTower.toAlgHom R A₀ A).comp f)
    fun y => IsLocalization.map_units A (⟨f y, y.2⟩ : EssFiniteType.submonoid R A)
  have : Module.Flat R (Localization T) := .trans R (MvPolynomial (Fin n) R) _
  have : IsNoetherianRing (Localization T) := IsLocalization.isNoetherianRing T _ inferInstance
  refine FormallySmooth.flat_of_algHom_of_isNoetherianRing g fun z => ?_
  obtain ⟨a, s, rfl⟩ := IsLocalization.exists_mk'_eq (EssFiniteType.submonoid R A) z
  obtain ⟨a, rfl⟩ := hf a
  obtain ⟨s', hs'⟩ := hf s
  have hs : s' ∈ T := show f s' ∈ _ from hs' ▸ s.2
  refine ⟨IsLocalization.mk' _ a ⟨s', hs⟩, ?_⟩
  refine (IsLocalization.lift_mk'_spec _ _ _ _).2 ?_
  change algebraMap A₀ A (f a) = algebraMap A₀ A (f s') * _
  rw [hs', IsLocalization.mk'_spec']

/-- Formal smoothness is local on the algebra. -/
theorem FormallySmooth.of_forall_exists_away (R A : Type*) [CommRing R] [CommRing A] [Algebra R A]
    [IsNoetherianRing A] [EssFiniteType R A]
    (h : ∀ P : Ideal A, P.IsPrime → ∃ f ∉ P, FormallySmooth R (Localization.Away f)) :
    FormallySmooth R A := by
  have hs : smoothLocus R A = Set.univ := Set.eq_univ_of_forall fun P => by
    obtain ⟨f, hf, h⟩ := h P.asIdeal P.2
    obtain ⟨Q, rfl⟩ : P ∈ Set.range (PrimeSpectrum.comap (algebraMap A (Localization.Away f))) := by
      rw [PrimeSpectrum.localization_away_comap_range (Localization.Away f) f]
      exact hf
    change Q ∈ _ ⁻¹' smoothLocus R A
    rw [smoothLocus_comap_of_isLocalization f]
    have : FormallySmooth (Localization.Away f) (Localization.AtPrime Q.asIdeal) :=
      .of_isLocalization Q.asIdeal.primeCompl
    exact FormallySmooth.comp R (Localization.Away f) _
  rw [smoothLocus_eq_compl_support_inter] at hs
  have h₁ : Module.freeLocus A Ω[A⁄R] = Set.univ :=
    Set.eq_univ_of_univ_subset (hs ▸ Set.inter_subset_right)
  have h₂ : Module.support A (H1Cotangent R A) = ∅ :=
    Set.compl_univ_iff.1 (Set.eq_univ_of_univ_subset (hs ▸ Set.inter_subset_left))
  have : Module.FinitePresentation A (Ω[A⁄R]) := Module.finitePresentation_of_finite A _
  exact (formallySmooth_iff R A).2
    ⟨Module.freeLocus_eq_univ_iff.1 h₁, Module.support_eq_empty_iff.1 h₂⟩

/-- **The image of an étale algebra in a field** is étale. -/
theorem FormallyEtale.range (k : Type*) {A B L : Type*} [Field k] [CommRing A] [Algebra k A]
    [EssFiniteType k A] [FormallySmooth k A] [CommRing B] [Algebra A B] [EssFiniteType A B]
    [FormallyEtale A B] [Field L] [Algebra A L] [FaithfulSMul A L] (f : B →ₐ[A] L) :
    FormallyEtale A f.range := by
  have hAL : Function.Injective (algebraMap A L) := FaithfulSMul.algebraMap_injective A L
  have : IsDomain A := hAL.isDomain (algebraMap A L)
  have : IsNoetherianRing A := EssFiniteType.isNoetherianRing k A
  let _ : Algebra k B := ((algebraMap A B).comp (algebraMap k A)).toAlgebra
  have : IsScalarTower k A B := .of_algebraMap_eq' rfl
  have : EssFiniteType k B := .comp k A B
  have : FormallySmooth k B := .comp k A B
  have hf : (RingHom.ker f).IsPrime := RingHom.ker_isPrime f
  -- the kernel vanishes near each of its zeros
  have hzero (m : Ideal B) [m.IsPrime] (hm : RingHom.ker f ≤ m) (x : B) (hx : f x = 0) :
      algebraMap B (Localization.AtPrime m) x = 0 := by
    by_contra hx₀
    let D := Localization.AtPrime m
    have := FormallySmooth.isRegularLocalRing k m
    have : IsDomain D := IsRegularLocalRing.isDomain D
    have : EssFiniteType B D := .of_isLocalization D m.primeCompl
    have : FormallyEtale B D := .of_isLocalization m.primeCompl
    have : EssFiniteType A D := .comp A B D
    have : FormallyEtale A D := .comp A B D
    have : Module.Flat A D := FormallySmooth.flat_of_essFiniteType A D
    let E := FractionRing A
    have : Module.Finite E (E ⊗[A] D) := FormallyUnramified.finite_of_free E _
    let i : D →ₐ[A] E ⊗[A] D := TensorProduct.includeRight
    have hi : Function.Injective i :=
      TensorProduct.includeRight_injective (IsFractionRing.injective A E)
    have halg : IsAlgebraic A (algebraMap B D x) := by
      rw [← isAlgebraic_algHom_iff i hi, IsFractionRing.isAlgebraic_iff A E]
      exact (Algebra.IsIntegral.isIntegral _).isAlgebraic
    obtain ⟨a, ha, hxa⟩ := halg.exists_nonzero_dvd (mem_nonZeroDivisors_of_ne_zero hx₀)
    refine ha (hAL ?_)
    -- `a` is a multiple of `x` in the localisation
    obtain ⟨y, hy⟩ := hxa
    obtain ⟨b, s, rfl⟩ := IsLocalization.exists_mk'_eq m.primeCompl y
    have hne (u : m.primeCompl) : f u ≠ 0 := fun h => u.2 (hm h)
    have hy' : algebraMap B D (algebraMap A B a * s) = algebraMap B D (x * b) := by
      rw [map_mul, ← IsScalarTower.algebraMap_apply, hy, mul_assoc, IsLocalization.mk'_spec,
        map_mul]
    obtain ⟨u, hu⟩ := IsLocalization.exists_of_eq (M := m.primeCompl) hy'
    simpa [hx, hne] using congrArg f hu
  -- so it is idempotent
  have hidem : IsIdempotentElem (RingHom.ker f) := by
    refine le_antisymm Ideal.mul_le_left fun x hx => ?_
    have htop : Ideal.torsionOf B B x ⊔ RingHom.ker f = ⊤ := by
      by_contra hne
      obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hne
      have hx₀ := hzero m (le_sup_right.trans hle) x hx
      obtain ⟨u, hu⟩ := (IsLocalization.map_eq_zero_iff m.primeCompl _ x).1 hx₀
      exact u.2 (hle (le_sup_left (a := Ideal.torsionOf B B x) hu))
    obtain ⟨a, ha, p, hp, hap⟩ := Submodule.mem_sup.1 (htop ▸ Submodule.mem_top : (1 : B) ∈ _)
    rw [← one_mul x, ← hap, add_mul, show a * x = 0 from ha, zero_add]
    exact Ideal.mul_mem_mul hp hx
  let _ : Algebra B f.range := f.rangeRestrict.toAlgebra
  have : IsScalarTower A B f.range := .of_algebraMap_eq fun a => Subtype.ext (f.commutes a).symm
  have : FormallyEtale B f.range := by
    refine (FormallyEtale.iff_of_surjective f.rangeRestrict_surjective).2 ?_
    convert hidem using 1
    ext x
    exact Subtype.ext_iff
  exact .comp A B f.range

end Algebra
