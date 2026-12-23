/-
Smoothness and regularity from localisations.
-/
import Canon.Lemmas.RingTheory.EssSmooth
import Canon.Lemmas.RingTheory.RegularLocal.UniqueFactorization

/-!
# Smoothness from localisations

* `Algebra.FormallySmooth.of_forall_exists_localization`: an algebra is smooth if each prime has a
  smooth localisation.
* `Algebra.FormallySmooth.isRegularRing`: smooth algebras over a field are regular.
* `IsRegularRing.isIntegrallyClosed`: regular domains are integrally closed.
-/

namespace Algebra.FormallySmooth

/-- Formal smoothness may be checked on one localisation for each prime. -/
theorem of_forall_exists_localization (R A : Type*) [CommRing R] [CommRing A] [Algebra R A]
    [IsNoetherianRing A] [EssFiniteType R A]
    (h : ∀ (P : Ideal A) [P.IsPrime], ∃ M ≤ P.primeCompl, FormallySmooth R (Localization M)) :
    FormallySmooth R A := by
  have hs : smoothLocus R A = Set.univ := Set.eq_univ_of_forall fun P => by
    obtain ⟨M, hM, h⟩ := h P.asIdeal
    have hd : Disjoint (M : Set A) P.asIdeal := Set.disjoint_left.2 hM
    let Q := P.asIdeal.map (algebraMap A (Localization M))
    have : Q.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint M _ _ P.2 hd
    have hQ : Q.comap (algebraMap A (Localization M)) = P.asIdeal :=
      IsLocalization.under_map_of_isPrime_disjoint M _ P.2 hd
    have : FormallySmooth (Localization M) (Localization.AtPrime Q) :=
      .of_isLocalization Q.primeCompl
    have : FormallySmooth R (Localization.AtPrime Q) := .comp R (Localization M) _
    have := IsLocalization.isLocalization_isLocalization_atPrime_isLocalization M
      (Localization.AtPrime Q) Q
    have hP : P = ⟨Q.comap (algebraMap A (Localization M)), inferInstance⟩ :=
      PrimeSpectrum.ext hQ.symm
    rw [hP]
    exact FormallySmooth.of_equiv ((IsLocalization.algEquiv
      (Q.comap (algebraMap A (Localization M))).primeCompl (Localization.AtPrime Q)
      (Localization.AtPrime (Q.comap (algebraMap A (Localization M))))).restrictScalars R)
  rw [smoothLocus_eq_compl_support_inter] at hs
  have h₁ : Module.freeLocus A Ω[A⁄R] = Set.univ :=
    Set.eq_univ_of_univ_subset (hs ▸ Set.inter_subset_right)
  have h₂ : Module.support A (H1Cotangent R A) = ∅ :=
    Set.compl_univ_iff.1 (Set.eq_univ_of_univ_subset (hs ▸ Set.inter_subset_left))
  have : Module.FinitePresentation A (Ω[A⁄R]) := Module.finitePresentation_of_finite A _
  exact (formallySmooth_iff R A).2
    ⟨Module.freeLocus_eq_univ_iff.1 h₁, Module.support_eq_empty_iff.1 h₂⟩

/-- Smooth algebras over a field are regular. -/
theorem isRegularRing (k A : Type*) [Field k] [CommRing A] [Algebra k A] [EssFiniteType k A]
    [FormallySmooth k A] : IsRegularRing A :=
  have := EssFiniteType.isNoetherianRing k A
  isRegularRing_iff.2 fun P _ => FormallySmooth.isRegularLocalRing k P

end Algebra.FormallySmooth

/-- Regular domains are integrally closed. -/
theorem IsRegularRing.isIntegrallyClosed (A : Type*) [CommRing A] [IsDomain A] [IsRegularRing A] :
    IsIntegrallyClosed A :=
  .of_localization_maximal fun P _ _ => by
    have : IsRegularRing (Localization.AtPrime P) := .of_isLocalization P.primeCompl _
    have := IsRegularLocalRing.uniqueFactorizationMonoid (Localization.AtPrime P)
    exact UniqueFactorizationMonoid.instIsIntegrallyClosed
