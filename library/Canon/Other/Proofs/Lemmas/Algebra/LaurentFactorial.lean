import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.GroupTheory.MonoidLocalization.UniqueFactorization
import Mathlib.RingTheory.Int.Basic
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# Laurent polynomials in several variables form a factorial ring

Laurent polynomials in one variable over a factorial domain are a localisation of the polynomials,
hence factorial, and Laurent polynomials in `n + 1` variables are Laurent polynomials in one
variable over those in `n`.

## Main results

* `Canon.uniqueFactorizationMonoid_laurentPolynomial`
* `Canon.uniqueFactorizationMonoid_multiLaurent`
-/

noncomputable section

open scoped LaurentPolynomial

namespace Canon

/-- Laurent polynomials over a factorial domain are factorial. -/
theorem uniqueFactorizationMonoid_laurentPolynomial (R : Type*) [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] : UniqueFactorizationMonoid R[T;T⁻¹] :=
  UniqueFactorizationMonoid.of_isLocalization (Submonoid.powers (Polynomial.X : Polynomial R)) _

/-- Laurent polynomials in finitely many variables over the integers are factorial. -/
theorem uniqueFactorizationMonoid_multiLaurent :
    ∀ n : ℕ, UniqueFactorizationMonoid (AddMonoidAlgebra ℤ (Fin n → ℤ))
  | 0 => (AddMonoidAlgebra.uniqueRingEquiv (Fin 0 → ℤ) (R := ℤ)).symm.toMulEquiv
      |>.uniqueFactorizationMonoid inferInstance
  | n + 1 => by
    have : IsDomain (AddMonoidAlgebra ℤ (Fin n → ℤ)) := NoZeroDivisors.to_isDomain _
    have := uniqueFactorizationMonoid_multiLaurent n
    let e : ℤ × (Fin n → ℤ) ≃+ (Fin (n + 1) → ℤ) :=
      { Fin.consEquiv fun _ => ℤ with
        map_add' := fun p q => funext fun i => by
          cases i using Fin.cases <;> simp [Fin.consEquiv] }
    exact ((AddMonoidAlgebra.curryRingEquiv (R := ℤ) (M := ℤ) (N := Fin n → ℤ)).symm.trans
      (AddMonoidAlgebra.mapDomainRingEquiv ℤ e)).toMulEquiv.uniqueFactorizationMonoid
        (uniqueFactorizationMonoid_laurentPolynomial _)

end Canon

end
