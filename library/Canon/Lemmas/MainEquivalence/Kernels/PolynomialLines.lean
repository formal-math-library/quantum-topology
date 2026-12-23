import Mathlib.Algebra.Module.FinitePresentation
import Mathlib.RingTheory.MvPolynomial.Localization
import Mathlib.RingTheory.PicardGroup
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# Lines over polynomial rings

An invertible module over the polynomials over a domain `S` becomes free after one function of `S`
is inverted: over the fractions of `S` the polynomials are factorial.

## Main results

* `Module.Invertible.exists_dual_apply_eq_C`: a form with a constant value.
* `Module.Invertible.exists_dual_apply_eq_map_C`: the same for a ring isomorphic to polynomials.
-/

universe u

open MvPolynomial TensorProduct

namespace Module.Invertible

variable {S I M : Type u} [CommRing S] [IsDomain S] [AddCommGroup M]

attribute [local instance] MvPolynomial.algebraMvPolynomial in
/-- **Lines over polynomials are free** after a localisation of the coefficients: a form on an
invertible module has a constant value that is not zero. -/
theorem exists_dual_apply_eq_C [Module (MvPolynomial I S) M]
    [Module.Invertible (MvPolynomial I S) M] :
    ∃ (ψ : Module.Dual (MvPolynomial I S) M) (m : M) (r : S), r ≠ 0 ∧ ψ m = C r := by
  let T := (nonZeroDivisors S).map (C (σ := I))
  have : IsLocalization T (MvPolynomial I (FractionRing S)) := MvPolynomial.isLocalization _ _
  obtain ⟨φ⟩ := (free_iff_linearEquiv (R := MvPolynomial I (FractionRing S))
    (M := MvPolynomial I (FractionRing S) ⊗[MvPolynomial I S] M)).1 inferInstance
  let f := TensorProduct.mk (MvPolynomial I S) (MvPolynomial I (FractionRing S)) M 1
  obtain ⟨⟨m, s⟩, hs⟩ := IsLocalizedModule.surj T f (φ.symm 1)
  have := Module.finitePresentation_of_projective (MvPolynomial I S) M
  obtain ⟨ψ, t, ht⟩ := FinitePresentation.exists_lift_of_isLocalizedModule T
    (Algebra.linearMap (MvPolynomial I S) (MvPolynomial I (FractionRing S)))
    (φ.toLinearMap.restrictScalars _ ∘ₗ f)
  obtain ⟨_, a, ha, rfl⟩ := s
  obtain ⟨_, b, hb, rfl⟩ := t
  refine ⟨ψ, m, b * a, mul_ne_zero (nonZeroDivisors.ne_zero hb) (nonZeroDivisors.ne_zero ha), ?_⟩
  have hT : T ≤ nonZeroDivisors (MvPolynomial I S) :=
    map_le_nonZeroDivisors_of_injective _ (C_injective I S) le_rfl
  refine IsLocalization.injective (MvPolynomial I (FractionRing S)) hT ?_
  have h₁ : φ (f m) = algebraMap _ _ (C (σ := I) a) := by
    rw [← hs]
    exact ((φ.restrictScalars (MvPolynomial I S)).map_smul (C a) _).trans (by
      rw [LinearEquiv.restrictScalars_apply, φ.apply_symm_apply, Algebra.algebraMap_eq_smul_one])
  refine (LinearMap.congr_fun ht m).trans ?_
  rw [C_mul, map_mul, ← h₁]
  exact Algebra.smul_def (C b : MvPolynomial I S) (φ (f m))

/-- Lines over a ring isomorphic to polynomials have a form with a constant value that is not
zero. -/
theorem exists_dual_apply_eq_map_C {R : Type u} [CommRing R] (e : MvPolynomial I S ≃+* R)
    [Module R M] [Module.Invertible R M] :
    ∃ (ψ : Module.Dual R M) (m : M) (r : S), r ≠ 0 ∧ ψ m = e (C r) := by
  let := e.symm.toRingHom.toAlgebra
  obtain ⟨ψ, m, r, hr, h⟩ := exists_dual_apply_eq_C (S := S) (I := I)
    (M := MvPolynomial I S ⊗[R] M)
  obtain ⟨m, rfl⟩ := TensorProduct.mk_surjective R M (MvPolynomial I S) e.symm.surjective m
  let i : MvPolynomial I S →ₗ[R] R := { e.toAddMonoidHom with
    map_smul' := fun a x => (e.map_mul _ _).trans (congrArg (· * e x) (e.apply_symm_apply a)) }
  exact ⟨i ∘ₗ ψ.restrictScalars R ∘ₗ TensorProduct.mk R _ M 1, m, r, hr, congrArg e h⟩

end Module.Invertible
