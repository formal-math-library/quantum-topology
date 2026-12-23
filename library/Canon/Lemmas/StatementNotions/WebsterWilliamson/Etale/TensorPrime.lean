import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import Mathlib.RingTheory.Spectrum.Prime.RingHom

/-!
# Prime ideals of a tensor product

Two prime ideals of algebras over a ring, with the same restriction to the ring, come from one prime
ideal of the tensor product.
-/

open TensorProduct

/-- A prime ideal of `A` and a prime ideal of `B` over the same prime ideal of `R` come from a prime
ideal of the tensor product. -/
theorem WebsterWilliamson.exists_primeSpectrum_tensorProduct {R A B : Type*} [CommRing R]
    [CommRing A] [CommRing B] [Algebra R A] [Algebra R B] (P : PrimeSpectrum A)
    (Q : PrimeSpectrum B) (h : P.comap (algebraMap R A) = Q.comap (algebraMap R B)) :
    ∃ T : PrimeSpectrum (A ⊗[R] B), T.comap (algebraMap A (A ⊗[R] B)) = P ∧
      T.comap (Algebra.TensorProduct.includeRight (R := R) (A := A) (B := B)).toRingHom = Q := by
  let p : Ideal R := P.asIdeal.comap (algebraMap R A)
  have hQ : p = Q.asIdeal.comap (algebraMap R B) := congrArg PrimeSpectrum.asIdeal h
  let : Algebra p.ResidueField P.asIdeal.ResidueField :=
    (Ideal.ResidueField.map p P.asIdeal (algebraMap R A) rfl).toAlgebra
  let : Algebra p.ResidueField Q.asIdeal.ResidueField :=
    (Ideal.ResidueField.map p Q.asIdeal (algebraMap R B) hQ).toAlgebra
  obtain ⟨m, hm⟩ := Ideal.exists_maximal
    (P.asIdeal.ResidueField ⊗[p.ResidueField] Q.asIdeal.ResidueField)
  let f' : P.asIdeal.ResidueField →+*
      (P.asIdeal.ResidueField ⊗[p.ResidueField] Q.asIdeal.ResidueField) ⧸ m :=
    (Ideal.Quotient.mk m).comp Algebra.TensorProduct.includeLeftRingHom
  let g' : Q.asIdeal.ResidueField →+*
      (P.asIdeal.ResidueField ⊗[p.ResidueField] Q.asIdeal.ResidueField) ⧸ m :=
    (Ideal.Quotient.mk m).comp (Algebra.TensorProduct.includeRight (R := p.ResidueField)).toRingHom
  let f := f'.comp (algebraMap A P.asIdeal.ResidueField)
  let g := g'.comp (algebraMap B Q.asIdeal.ResidueField)
  have hfg : f.comp (algebraMap R A) = g.comp (algebraMap R B) := by
    ext r
    have h₁ : algebraMap A P.asIdeal.ResidueField (algebraMap R A r) =
        algebraMap p.ResidueField P.asIdeal.ResidueField (algebraMap R p.ResidueField r) :=
      (Ideal.ResidueField.map_algebraMap ..).symm
    have h₂ : algebraMap B Q.asIdeal.ResidueField (algebraMap R B r) =
        algebraMap p.ResidueField Q.asIdeal.ResidueField (algebraMap R p.ResidueField r) :=
      (Ideal.ResidueField.map_algebraMap ..).symm
    simp [f, g, f', g', h₁, h₂]
  let : Algebra R ((P.asIdeal.ResidueField ⊗[p.ResidueField] Q.asIdeal.ResidueField) ⧸ m) :=
    (f.comp (algebraMap R A)).toAlgebra
  let F : A ⊗[R] B →ₐ[R]
      (P.asIdeal.ResidueField ⊗[p.ResidueField] Q.asIdeal.ResidueField) ⧸ m :=
    Algebra.TensorProduct.productMap ⟨f, fun _ ↦ rfl⟩ ⟨g, fun r ↦ (congr($hfg r)).symm⟩
  have : (⊥ : Ideal ((P.asIdeal.ResidueField ⊗[p.ResidueField]
      Q.asIdeal.ResidueField) ⧸ m)).IsPrime := Ideal.isPrime_bot
  refine ⟨⟨RingHom.ker F.toRingHom, RingHom.ker_isPrime _⟩, ?_, ?_⟩
  · ext a
    have : F (a ⊗ₜ 1) = f' (algebraMap A P.asIdeal.ResidueField a) := by simp [F, f]
    simp [RingHom.mem_ker, this, Algebra.TensorProduct.algebraMap_apply]
  · ext b
    have : F (1 ⊗ₜ b) = g' (algebraMap B Q.asIdeal.ResidueField b) := by simp [F, g]
    simp [RingHom.mem_ker, this]
