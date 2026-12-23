/-
Descent of elements along a finite flat covering family.
-/
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.RingTheory.Flat.Basic
import Canon.Lemmas.RingTheory.AmitsurUnits

/-!
# Elements along a finite flat covering family

For finitely many flat algebras `Sᵢ` over `R` whose spectra cover that of `R`, an element of `R`
is the same as elements of the `Sᵢ` that agree in all `Sᵢ ⊗ Sⱼ`.

## Main results

* `Algebra.TensorProduct.exists_algebraMap_eq_of_forall_tmul_eq`: compatible elements come from
  the base.
* `Algebra.TensorProduct.eq_of_forall_algebraMap_eq`: an element is determined by its images.
-/

open TensorProduct

namespace Algebra.TensorProduct

variable {R : Type*} [CommRing R] {ι : Type*} [Finite ι] {S : ι → Type*} [∀ i, CommRing (S i)]
  [∀ i, Algebra R (S i)] [∀ i, Module.Flat R (S i)]

/-- The product of a finite flat covering family is faithfully flat. -/
theorem faithfullyFlat_pi
    (hsurj : ∀ p : PrimeSpectrum R, ∃ i q, PrimeSpectrum.comap (algebraMap R (S i)) q = p) :
    Module.FaithfullyFlat R (∀ i, S i) := by
  classical
  cases nonempty_fintype ι
  have : Module.Flat R (∀ i, S i) :=
    Module.Flat.of_linearEquiv (DirectSum.linearEquivFunOnFintype R ι S).symm
  refine Module.FaithfullyFlat.of_comap_surjective fun p => ?_
  obtain ⟨i, q, hq⟩ := hsurj p
  refine ⟨PrimeSpectrum.comap (Pi.evalRingHom S i) q, ?_⟩
  rw [← hq]
  rfl

/-- An element of the base is determined by its images in a finite flat covering family. -/
theorem eq_of_forall_algebraMap_eq
    (hsurj : ∀ p : PrimeSpectrum R, ∃ i q, PrimeSpectrum.comap (algebraMap R (S i)) q = p)
    {a b : R} (h : ∀ i, algebraMap R (S i) a = algebraMap R (S i) b) : a = b := by
  have := faithfullyFlat_pi hsurj
  exact FaithfulSMul.algebraMap_injective R (∀ i, S i) (funext h)

/-- Elements of a finite flat covering family that agree on the overlaps come from the base. -/
theorem exists_algebraMap_eq_of_forall_tmul_eq
    (hsurj : ∀ p : PrimeSpectrum R, ∃ i q, PrimeSpectrum.comap (algebraMap R (S i)) q = p)
    (c : ∀ i, S i) (hc : ∀ i j, c i ⊗ₜ[R] (1 : S j) = (1 : S i) ⊗ₜ[R] c j) :
    ∃ r : R, ∀ i, algebraMap R (S i) r = c i := by
  classical
  cases nonempty_fintype ι
  have := faithfullyFlat_pi hsurj
  have h : c ⊗ₜ[R] (1 : ∀ i, S i) = 1 ⊗ₜ c := by
    apply (TensorProduct.piRight R R (∀ i, S i) S).injective
    funext j
    apply (TensorProduct.piLeft R (S j) S).injective
    funext i
    simpa using hc i j
  obtain ⟨r, hr⟩ := mem_range_algebraMap_of_tmul_one_eq h
  exact ⟨r, congrFun hr⟩

end Algebra.TensorProduct
