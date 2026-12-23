/-
Smooth algebras in characteristic zero have no ideals stable under all derivations.
-/
import Mathlib.RingTheory.Smooth.Basic
import Mathlib.RingTheory.Smooth.Field
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal

/-!
# Smooth domains are differentially simple

For a domain `R` smooth over a field of characteristic zero, the only non-zero ideal stable under
all derivations is `R`. This supplies the hypothesis of
`Canon.Lemmas.SatakeCategory.DifferentiallySimple` on any smooth connected affine piece of an
orbit, so that coherent modules with connection there have no torsion and horizontal vectors
extend from a dense open subset.

A maximal proper stable ideal is prime (its saturations and its radical are stable). If it
contains `p`, then `d p` vanishes at it, because differentials are detected by derivations, so by
smoothness of the residue field `p` lies in the square of the maximal ideal of the local ring,
and Nakayama makes the ideal zero.

## Main results

* `SatakeCategory.isPrime_of_maximal_stable`: maximal stable ideals are prime.
* `SatakeCategory.eq_top_of_derivation_mem`: no stable ideals.
-/

noncomputable section

namespace SatakeCategory

open KaehlerDifferential TensorProduct

universe u

variable {k R : Type u} [Field k] [CharZero k] [CommRing R] [Algebra k R]

/-- A maximal proper ideal stable under a set of derivations is prime. -/
theorem isPrime_of_maximal_stable {ι : Type*} (d : ι → Derivation k R R) {P : Ideal R}
    (hP : P ≠ ⊤) (hst : ∀ i, ∀ a ∈ P, d i a ∈ P)
    (hmax : ∀ Q : Ideal R, P ≤ Q → (∀ i, ∀ a ∈ Q, d i a ∈ Q) → Q ≠ ⊤ → Q = P) :
    P.IsPrime := by
  have hsat : ∀ a : R, (∀ n, a ^ n ∉ P) → ∀ x, a * x ∈ P → x ∈ P := by
    intro a ha x hx
    let Q : Ideal R :=
      { carrier := {y | ∃ n : ℕ, a ^ n * y ∈ P}
        add_mem' := by
          rintro y z ⟨n, hn⟩ ⟨m, hm⟩
          refine ⟨n + m, ?_⟩
          rw [show a ^ (n + m) * (y + z) = a ^ m * (a ^ n * y) + a ^ n * (a ^ m * z) by
            rw [pow_add]; ring]
          exact P.add_mem (P.mul_mem_left _ hn) (P.mul_mem_left _ hm)
        zero_mem' := ⟨0, by simp⟩
        smul_mem' := by
          rintro c y ⟨n, hn⟩
          refine ⟨n, ?_⟩
          rw [smul_eq_mul, mul_left_comm]
          exact P.mul_mem_left _ hn }
    have hQ : Q = P := by
      refine hmax Q (fun y hy => ⟨0, by simpa using hy⟩) ?_ fun h => ?_
      · rintro i y ⟨n, hn⟩
        refine ⟨n + 1, ?_⟩
        have h1 := hst i _ (P.mul_mem_left a hn)
        rw [← mul_assoc, ← pow_succ', Derivation.leibniz, Derivation.leibniz_pow] at h1
        simp only [smul_eq_mul, nsmul_eq_mul, add_tsub_cancel_right] at h1
        have h2 : y * (((n + 1 : ℕ) : R) * (a ^ n * d i a)) ∈ P := by
          rw [show y * (((n + 1 : ℕ) : R) * (a ^ n * d i a)) =
            (((n + 1 : ℕ) : R) * d i a) * (a ^ n * y) by ring]
          exact P.mul_mem_left _ hn
        exact (Submodule.add_mem_iff_left _ h2).1 h1
      · obtain ⟨n, hn⟩ := (Ideal.eq_top_iff_one Q).1 h
        exact ha n (by simpa using hn)
    exact hQ ▸ (⟨1, by simpa using hx⟩ : x ∈ Q)
  have hrad : P.radical = P := by
    classical
    refine hmax _ Ideal.le_radical ?_ (mt Ideal.radical_eq_top.1 hP)
    intro i a ha
    by_contra hb
    have hb' : ∀ n, d i a ^ n ∉ P := fun n hn => hb ⟨n, hn⟩
    have hm := Nat.find_spec ha
    rcases hf : Nat.find ha with _ | m
    · rw [hf, pow_zero] at hm
      exact hP ((Ideal.eq_top_iff_one P).2 hm)
    · rw [hf] at hm
      have h1 := hst i _ hm
      rw [Derivation.leibniz_pow, add_tsub_cancel_right, ← Nat.cast_smul_eq_nsmul k,
        Algebra.smul_def, smul_eq_mul] at h1
      have h2 : d i a * a ^ m ∈ P := by
        have := P.mul_mem_left (algebraMap k R ((m + 1 : ℕ) : k)⁻¹) h1
        rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ (Nat.cast_ne_zero.2 m.succ_ne_zero),
          map_one, one_mul, mul_comm] at this
      exact Nat.find_min ha (hf ▸ m.lt_succ_self) (hsat _ hb' _ h2)
  refine ⟨hP, fun {a b} hab => ?_⟩
  by_contra h
  push Not at h
  exact h.2 (hsat a (fun n hn => h.1 (hrad ▸ ⟨n, hn⟩)) b hab)

variable [Algebra.Smooth k R] [IsDomain R]

/-- The only non-zero ideal of a smooth domain in characteristic zero that is stable under all
derivations is the whole ring. -/
theorem eq_top_of_derivation_mem (I : Ideal R) (hI : I ≠ ⊥)
    (hst : ∀ D : Derivation k R R, ∀ a ∈ I, D a ∈ I) : I = ⊤ := by
  classical
  by_contra htop
  have : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing k R
  obtain ⟨(P : Ideal R), ⟨hP, hIP, hPst⟩, hmax⟩ := set_has_maximal_iff_noetherian.2 inferInstance
    {J : Ideal R | J ≠ ⊤ ∧ I ≤ J ∧ ∀ D : Derivation k R R, ∀ a ∈ J, D a ∈ J}
    ⟨I, htop, le_rfl, hst⟩
  have hprime : P.IsPrime := isPrime_of_maximal_stable (fun D : Derivation k R R => D) hP hPst
    fun Q hQ hQst hQtop => by
      by_contra hne
      exact hmax Q ⟨hQtop, hIP.trans hQ, hQst⟩ (lt_of_le_of_ne hQ (Ne.symm hne))
  let S := Localization.AtPrime P
  let K := P.ResidueField
  have hres : Function.Surjective (algebraMap S K) := IsLocalRing.residue_surjective
  obtain ⟨σ, hσ⟩ := (Algebra.FormallySmooth.iff_split_injection (R := k) hres).1
    (have : Algebra.EssFiniteType k K := .comp k R K
     (inferInstance : Algebra.FormallySmooth k K))
  obtain ⟨s, hs⟩ := Module.projective_def'.1 (inferInstance : Module.Projective R Ω[R⁄k])
  let L : Ω[R⁄k] →ₗ[R] K ⊗[S] Ω[S⁄k] :=
    ((TensorProduct.mk S K Ω[S⁄k] 1).restrictScalars R) ∘ₗ KaehlerDifferential.map k k R S
  have hL : ∀ p ∈ P, L (D k R p) = 0 := by
    intro p hp
    have hc : ∀ y, s (D k R p) y ∈ P := fun y =>
      hPst (((Finsupp.lapply y).comp s).compDer (D k R)) p hp
    rw [show D k R p = Finsupp.linearCombination R id (s (D k R p)) from
      (LinearMap.congr_fun hs _).symm, Finsupp.apply_linearCombination,
      Finsupp.linearCombination_apply]
    refine Finset.sum_eq_zero fun y _ => ?_
    change s (D k R p) y • L y = 0
    rw [← IsScalarTower.algebraMap_smul K, Ideal.algebraMap_residueField_eq_zero.2 (hc y),
      zero_smul]
  have hsq : IsLocalRing.maximalIdeal S ≤ IsLocalRing.maximalIdeal S ^ 2 := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_le_iff_le_comap]
    intro p hp
    have hy : algebraMap R S p ∈ RingHom.ker (algebraMap S K) := by
      rw [RingHom.mem_ker, ← IsScalarTower.algebraMap_apply]
      exact Ideal.algebraMap_residueField_eq_zero.2 hp
    have hzero : kerCotangentToTensor k S K ((RingHom.ker (algebraMap S K)).toCotangent
        ⟨_, hy⟩) = 0 := by
      rw [kerCotangentToTensor_toCotangent, ← KaehlerDifferential.map_D k k R S]
      exact hL p hp
    have h0 := congrArg σ hzero
    rw [map_zero, show σ (kerCotangentToTensor k S K _) = _ from LinearMap.congr_fun hσ _,
      LinearMap.id_apply, Ideal.toCotangent_eq_zero] at h0
    rw [Ideal.mem_comap, Localization.AtPrime.map_eq_maximalIdeal, ← IsLocalRing.ker_residue]
    exact h0
  have hbot : IsLocalRing.maximalIdeal S = ⊥ :=
    Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (IsLocalRing.maximalIdeal S) _
      (IsNoetherian.noetherian _) (by rwa [smul_eq_mul, ← pow_two])
      (IsLocalRing.maximalIdeal_le_jacobson ⊥)
  refine hI (eq_bot_iff.2 fun p hp => Ideal.mem_bot.2 ?_)
  have h := Ideal.mem_map_of_mem (algebraMap R S) (hIP hp)
  rw [Localization.AtPrime.map_eq_maximalIdeal, hbot, Ideal.mem_bot] at h
  exact IsLocalization.injective S P.primeCompl_le_nonZeroDivisors (by rw [h, map_zero])

end SatakeCategory
