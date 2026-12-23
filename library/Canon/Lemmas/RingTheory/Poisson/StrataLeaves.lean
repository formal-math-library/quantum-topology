/-
Symplectic leaves lie in the strata of an affine Poisson variety.
-/
import Canon.Lemmas.FurtherTheory.PoissonSubvariety
import Canon.Lemmas.RingTheory.OpenOrbit
import Canon.Lemmas.RingTheory.Poisson.Strata
import Canon.Lemmas.RingTheory.Smooth.SingularIdeal
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.LocalProperties.Reduced
import Mathlib.RingTheory.Smooth.Field

/-!
# Symplectic leaves and strata

The singular points of an affine variety are the zeros of an ideal that every derivation keeps.  So
each set that is left when the first strata of an affine Poisson variety are removed is a closed
Poisson subvariety (`PoissonAlgebra.exists_residual_eq`), and a symplectic leaf lies in one stratum
(`PoissonAlgebra.mem_stratum_iff`).  Every point lies in a stratum
(`PoissonAlgebra.exists_mem_stratum`), as a reduced algebra over a perfect field is smooth at its
minimal primes.
-/

noncomputable section

open Set FurtherTheory

/-- The radical of an ideal that a derivation keeps is an ideal that it keeps. -/
theorem Derivation.apply_mem_radical {k B : Type*} [Field k] [CharZero k] [CommRing B]
    [Algebra k B] (D : Derivation k B B) {I : Ideal B} (hI : ∀ b ∈ I, D b ∈ I) {b : B}
    (hb : b ∈ I.radical) : D b ∈ I.radical := by
  obtain ⟨n, hn⟩ := hb
  suffices h : ∀ n m : ℕ, b ^ n * D b ^ m ∈ I → ∃ m, D b ^ m ∈ I from h n 0 (by simpa using hn)
  intro n
  induction n with
  | zero => exact fun m h => ⟨m, by simpa using h⟩
  | succ n ih =>
    refine fun m h => ih (m + 2) ?_
    have h1 : D b * D (b ^ (n + 1) * D b ^ m) = (n + 1 : k) • (b ^ n * D b ^ (m + 2)) +
        (m * D (D b)) * (b ^ (n + 1) * D b ^ m) := by
      rcases m with _ | m <;>
      simp [D.leibniz_pow, Algebra.smul_def] <;> ring
    have h2 : (n + 1 : k) • (b ^ n * D b ^ (m + 2)) ∈ I := by
      rw [← I.add_mem_iff_left (I.mul_mem_left (m * D (D b)) h), ← h1]
      exact I.mul_mem_left _ (hI _ h)
    have h3 := I.smul_of_tower_mem (n + 1 : k)⁻¹ h2
    rwa [inv_smul_smul₀ (by exact_mod_cast n.succ_ne_zero)] at h3

/-- A reduced algebra over a perfect field is smooth at its minimal primes. -/
theorem Algebra.smoothLocus_nonempty (k B : Type*) [Field k] [PerfectField k] [CommRing B]
    [Algebra k B] [Algebra.EssFiniteType k B] [IsReduced B] [Nontrivial B] :
    (Algebra.smoothLocus k B).Nonempty := by
  obtain ⟨p, hp⟩ := Ideal.nonempty_minimalPrimes (bot_ne_top (α := Ideal B))
  have := hp.1.1
  have : Ring.KrullDimLE 0 (Localization.AtPrime p) := Ring.KrullDimLE.of_isLocalization p hp _
  let _ := Ring.KrullDimLE.isField_of_isReduced.toField (R := Localization.AtPrime p)
  have : Algebra.EssFiniteType B (Localization.AtPrime p) := .of_isLocalization _ p.primeCompl
  have : Algebra.EssFiniteType k (Localization.AtPrime p) := .comp _ B _
  exact ⟨⟨p, hp.1.1⟩, inferInstanceAs (Algebra.FormallySmooth k (Localization.AtPrime p))⟩

namespace PoissonAlgebra

variable {A : Type*} [CommRing A] [Algebra ℂ A]

/-- The ideal of the elements that vanish on the zero set of an ideal is its radical. -/
theorem iInf_ker_eq_radical [Algebra.FiniteType ℂ A] (K : Ideal A) :
    ⨅ φ ∈ {χ : A →ₐ[ℂ] ℂ | ∀ a ∈ K, χ a = 0}, RingHom.ker φ = K.radical := by
  have : IsJacobsonRing A := isJacobsonRing_of_finiteType (A := ℂ)
  refine le_antisymm ?_ (le_iInf₂ fun φ hφ => ?_)
  · rw [← IsJacobsonRing.out ‹_› K.radical_isRadical, Ideal.jacobson]
    refine le_sInf fun M ⟨hM, hmax⟩ => ?_
    obtain ⟨χ, rfl⟩ := OpenOrbit.exists_ker_eq (k := ℂ) M
    exact iInf₂_le χ fun a ha => hM (Ideal.le_radical ha)
  · exact (RingHom.ker_isPrime φ).radical_le_iff.2 fun a ha => hφ a ha

/-- The smooth locus by an ideal that defines the singular points. -/
theorem mem_smoothLocus_iff {Z : Set (A →ₐ[ℂ] ℂ)} {J : Ideal (A ⧸ ⨅ φ ∈ Z, RingHom.ker φ)}
    (hJ : ∀ p, p ∈ Algebra.smoothLocus ℂ (A ⧸ ⨅ φ ∈ Z, RingHom.ker φ) ↔ ¬ J ≤ p.asIdeal)
    {χ : A →ₐ[ℂ] ℂ} (hχ : χ ∈ Z) :
    χ ∈ smoothLocus Z ↔ ¬ J.comap (Ideal.Quotient.mk _) ≤ RingHom.ker χ := by
  constructor
  · rintro ⟨-, p, hp, e⟩ h
    rw [← e, Ideal.comap_le_comap_iff_of_surjective _ Ideal.Quotient.mk_surjective] at h
    exact (hJ p).1 hp h
  · intro h
    have hker : ∀ a ∈ ⨅ φ ∈ Z, RingHom.ker φ, χ a = 0 := fun a ha =>
      (iInf₂_le χ hχ : ⨅ φ ∈ Z, RingHom.ker φ ≤ _) ha
    let ψ := Ideal.Quotient.lift _ (χ : A →+* ℂ) hker
    have e : (RingHom.ker ψ).comap (Ideal.Quotient.mk _) = RingHom.ker χ := by
      ext a
      exact Iff.rfl
    refine ⟨hχ, ⟨RingHom.ker ψ, RingHom.ker_isPrime ψ⟩, (hJ _).2 fun h' => h ?_, e⟩
    rw [← e]
    exact Ideal.comap_mono h'

/-- **What is left when the first strata are removed** is a closed Poisson subvariety. -/
theorem exists_residual_eq [Algebra.FiniteType ℂ A] (P : PoissonAlgebra ℂ A) (i : ℕ) :
    ∃ K : Ideal A, (∀ a, ∀ b ∈ K, P.bracket a b ∈ K) ∧
      residual A i = {χ | ∀ a ∈ K, χ a = 0} := by
  induction i with
  | zero => exact ⟨⊥, by simp, by simp [residual]⟩
  | succ i ih =>
    obtain ⟨K, hK, hi⟩ := ih
    have hIK : ⨅ φ ∈ residual A i, RingHom.ker φ = K.radical := by rw [hi, iInf_ker_eq_radical]
    have hIP : ∀ a, ∀ b ∈ ⨅ φ ∈ residual A i, RingHom.ker φ,
        P.bracket a b ∈ ⨅ φ ∈ residual A i, RingHom.ker φ := fun a b hb => by
      rw [hIK] at hb ⊢
      exact (Derivation.mk' (P.bracket a) fun x y => by
        rw [P.leibniz, smul_eq_mul, smul_eq_mul, mul_comm _ y, add_comm]).apply_mem_radical
          (hK a) hb
    have : Algebra.FinitePresentation ℂ (A ⧸ ⨅ φ ∈ residual A i, RingHom.ker φ) :=
      Algebra.FinitePresentation.of_finiteType.1 inferInstance
    obtain ⟨J, hJ, hJD⟩ :=
      SingularIdeal.exists_singularIdeal ℂ (A ⧸ ⨅ φ ∈ residual A i, RingHom.ker φ)
    let Q := PoissonLeaf.quotient P _ hIP
    refine ⟨J.comap (Ideal.Quotient.mk _), fun a b hb => ?_, ?_⟩
    · rw [Ideal.mem_comap, ← PoissonLeaf.quotient_bracket_mk P _ hIP]
      exact hJD (Derivation.mk' (Q.bracket (Ideal.Quotient.mk _ a)) fun x y => by
        rw [Q.leibniz, smul_eq_mul, smul_eq_mul, mul_comm _ y, add_comm]) _ hb
    · ext χ
      refine ⟨fun ⟨h, h'⟩ => ?_, fun h => ?_⟩
      · rw [mem_smoothLocus_iff hJ h, not_not] at h'
        exact fun a ha => h' ha
      · have hχ : χ ∈ residual A i := by
          rw [hi]
          refine fun a ha => h a ?_
          rw [Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.2 (hIK ▸ Ideal.le_radical ha)]
          exact J.zero_mem
        exact ⟨hχ, fun h' => (mem_smoothLocus_iff hJ hχ).1 h' fun a ha => h a ha⟩

/-- **A symplectic leaf lies in one stratum.** -/
theorem mem_stratum_iff [Algebra.FiniteType ℂ A] (P : PoissonAlgebra ℂ A) {χ χ' : A →ₐ[ℂ] ℂ}
    (h : χ' ∈ P.symplecticLeaf χ) (i : ℕ) : χ ∈ stratum A i ↔ χ' ∈ stratum A i := by
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing ℂ A
  have key : ∀ j, χ ∈ residual A j ↔ χ' ∈ residual A j := fun j => by
    obtain ⟨K, hK, hj⟩ := exists_residual_eq P j
    rw [hj]
    exact PoissonLeaf.forall_apply_eq_zero_iff P hK (IsNoetherian.noetherian K) h
  have hs : ∀ φ, φ ∈ stratum A i ↔ φ ∈ residual A i ∧ φ ∉ residual A (i + 1) := fun φ =>
    ⟨fun h => ⟨h.1, fun h' => h'.2 h⟩, fun h => by_contra fun h' => h.2 ⟨h.1, h'⟩⟩
  rw [hs, hs, key, key]

/-- **Every point lies in a stratum.** -/
theorem exists_mem_stratum [Algebra.FiniteType ℂ A] (χ : A →ₐ[ℂ] ℂ) : ∃ i, χ ∈ stratum A i := by
  by_contra! hχ
  have hr : ∀ i, χ ∈ residual A i := fun i => by
    induction i with
    | zero => trivial
    | succ i ih => exact ⟨ih, hχ i⟩
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing ℂ A
  -- the ideals of what is left become constant
  obtain ⟨n, hn⟩ := monotone_stabilizes_iff_noetherian.2 this
    ⟨fun i => ⨅ φ ∈ residual A i, RingHom.ker φ, monotone_nat_of_le_succ fun i =>
      le_iInf₂ fun φ hφ => iInf₂_le φ hφ.1⟩
  have hn : ⨅ φ ∈ residual A n, RingHom.ker φ = ⨅ φ ∈ residual A (n + 1), RingHom.ker φ :=
    hn _ n.le_succ
  have : Algebra.FinitePresentation ℂ (A ⧸ ⨅ φ ∈ residual A n, RingHom.ker φ) :=
    Algebra.FinitePresentation.of_finiteType.1 inferInstance
  obtain ⟨J, hJ, -⟩ := SingularIdeal.exists_singularIdeal ℂ (A ⧸ ⨅ φ ∈ residual A n, RingHom.ker φ)
  have hJ0 : J = ⊥ := by
    refine eq_bot_iff.2 fun b hb => ?_
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
    refine Ideal.Quotient.eq_zero_iff_mem.2 (hn ▸ ?_)
    simp only [Ideal.mem_iInf]
    exact fun φ hφ => not_not.1 (mt (mem_smoothLocus_iff hJ hφ.1).2 hφ.2) hb
  have : Nontrivial (A ⧸ ⨅ φ ∈ residual A n, RingHom.ker φ) :=
    Ideal.Quotient.nontrivial_iff.2 fun h => (RingHom.ker_ne_top χ) <|
      top_le_iff.1 (h ▸ iInf₂_le χ (hr n))
  have : IsReduced (A ⧸ ⨅ φ ∈ residual A n, RingHom.ker φ) :=
    (Ideal.isRadical_iff_quotient_reduced _).1 <| Ideal.isRadical_iInf _ fun φ =>
      Ideal.isRadical_iInf _ fun _ => (RingHom.ker_isPrime φ).isRadical
  obtain ⟨p, hp⟩ := Algebra.smoothLocus_nonempty ℂ (A ⧸ ⨅ φ ∈ residual A n, RingHom.ker φ)
  exact (hJ p).1 hp (hJ0 ▸ bot_le)

end PoissonAlgebra

end
