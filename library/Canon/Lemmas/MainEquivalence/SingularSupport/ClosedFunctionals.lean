import Canon.Lemmas.LanglandsSpectral.LS.NilpotentLocus
import Canon.Lemmas.MainEquivalence.SingularSupport.ClosedPoints

/-!
# Closed points of the singularities are functionals

Over an algebraically closed field a closed point of the singularities of a quasi-smooth affine
derived scheme of finite type is a functional on the classes of degree two at a rational point.

## Main results

* `SatakeTheory.MainEquivalence.exists_functionalPoint_eq_of_isMaximal`
-/

universe u

open DerivedGeometry DerivedGeometry.DG CommDGAlgCat LanglandsSpectral

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {R : {R : CommDGAlgCat.{u} k // IsSemifree R}} [Algebra.FiniteType k (zeroHomology R.1)]

/-- **Closed points of the singularities are functionals** at rational points, with values in any
domain over the ground field. -/
theorem exists_functionalPoint_eq_of_isMaximal
    (hR : (differentials R.1).IsPerfectOfTorAmplitude 0 1) {P : PrimeSpectrum (SingularityRing R.1)}
    (hP : P.asIdeal.IsMaximal) :
    ∃ θ : zeroHomology R.1 →ₐ[k] k, ∀ {K : Type u} [CommRing K] [IsDomain K] [Algebra k K]
      (γ : k →ₐ[k] K), ∃ Λ : singularityFunctionals (γ.comp θ : zeroHomology R.1 →+* K),
        functionalPoint (γ.comp θ : zeroHomology R.1 →+* K) Λ = P := by
  classical
  have : IsNoetherianRing (zeroHomology R.1) := Algebra.FiniteType.isNoetherianRing k _
  obtain ⟨G⟩ := FreeGenerators.nonempty_of_isSemifree R.2
  have := finite_degreeTwoClass G hR
  have : Algebra.FiniteType (zeroHomology R.1) (SingularityRing R.1) := by
    obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := zeroHomology R.1) (M := DegreeTwoClass R.1)
    exact ⟨⟨s.image (SymmetricAlgebra.ι _ _), by
      rw [Finset.coe_image]
      exact SymmetricAlgebra.adjoin_image_eq_top hs⟩⟩
  let : Algebra k (SingularityRing R.1) :=
    ((algebraMap (zeroHomology R.1) (SingularityRing R.1)).comp (algebraMap k _)).toAlgebra
  have : IsScalarTower k (zeroHomology R.1) (SingularityRing R.1) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Algebra.FiniteType k (SingularityRing R.1) :=
    Algebra.FiniteType.trans (S := zeroHomology R.1) ‹_› ‹_›
  let := Ideal.Quotient.field P.asIdeal
  have := finite_of_finite_type_of_isJacobsonRing k (SingularityRing R.1 ⧸ P.asIdeal)
  let e : k ≃ₐ[k] SingularityRing R.1 ⧸ P.asIdeal := AlgEquiv.ofBijective (Algebra.ofId _ _)
    (IsAlgClosed.algebraMap_bijective_of_isIntegral)
  let φ : SingularityRing R.1 →ₐ[k] k := e.symm.toAlgHom.comp (Ideal.Quotient.mkₐ k P.asIdeal)
  refine ⟨φ.comp (IsScalarTower.toAlgHom k _ _), fun {K} _ _ _ γ ↦ ?_⟩
  obtain ⟨Λ, -, hΛ⟩ := exists_functionalPoint_eq (γ.comp φ).toRingHom
  refine ⟨Λ, hΛ.trans (PrimeSpectrum.ext (Ideal.ext fun x ↦ ?_))⟩
  refine (map_eq_zero_iff γ γ.toRingHom.injective).trans ?_
  exact (map_eq_zero_iff e.symm e.symm.injective).trans Ideal.Quotient.eq_zero_iff_mem

end SatakeTheory.MainEquivalence
