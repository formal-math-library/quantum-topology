import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.LinearAlgebra.TensorProduct.Quotient
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Spectrum.Prime.RingHom

/-!
# Flat algebras that detect zero modules

A module is zero if its extensions of scalars to flat algebras are zero and the images of their
spectra cover the spectrum of the ring.

## Main results

* `MainEquivalence.subsingleton_of_forall_tensorProduct`
-/

open TensorProduct

namespace MainEquivalence

/-- **Flat algebras that reach all primes detect zero modules.** -/
theorem subsingleton_of_forall_tensorProduct {R M ι : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] (S : ι → Type*) [∀ i, CommRing (S i)] [∀ i, Algebra R (S i)]
    [∀ i, Module.Flat R (S i)]
    (hS : ∀ p : PrimeSpectrum R, ∃ i, p ∈ Set.range (PrimeSpectrum.comap (algebraMap R (S i))))
    (h : ∀ i, Subsingleton (S i ⊗[R] M)) : Subsingleton M := by
  refine subsingleton_of_forall_eq 0 fun m => ?_
  by_contra hm
  let I := Ideal.torsionOf R M m
  obtain ⟨p, hp, hmp⟩ := Ideal.exists_le_maximal I fun h =>
    hm (by simpa [I] using (Ideal.eq_top_iff_one _).1 h)
  obtain ⟨i, q, hq⟩ := hS ⟨p, hp.isPrime⟩
  let j : (R ⧸ I) →ₗ[R] M :=
    (Submodule.subtype _).comp (Ideal.quotTorsionOfEquivSpanSingleton R M m).toLinearMap
  have hj : Function.Injective j := Subtype.val_injective.comp (LinearEquiv.injective _)
  have : Subsingleton (S i ⊗[R] (R ⧸ I)) :=
    (Module.Flat.lTensor_preserves_injective_linearMap (M := S i) j hj).subsingleton
  have h₁ := (tensorQuotEquivQuotSMul (S i) I).symm.injective.subsingleton
  rw [Submodule.Quotient.subsingleton_iff] at h₁
  have h₂ : (I • ⊤ : Submodule R (S i)) ≤ q.asIdeal.restrictScalars R :=
    Submodule.smul_le.2 fun r hr s _ => by
      rw [Submodule.restrictScalars_mem, Algebra.smul_def]
      refine q.asIdeal.mul_mem_right _ (?_ : r ∈ (PrimeSpectrum.comap (algebraMap R _) q).asIdeal)
      rw [hq]
      exact hmp hr
  exact q.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 (h₂ (h₁.ge Submodule.mem_top)))

end MainEquivalence
