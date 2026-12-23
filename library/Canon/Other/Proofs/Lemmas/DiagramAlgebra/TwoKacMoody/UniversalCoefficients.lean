import Canon.Other.Proofs.Lemmas.Algebra.FiniteFreeResolution
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TwoKacMoody.UniversalParameters
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# The ring of universal coefficients of quiver Hecke algebras

The ring of universal coefficients is a domain, and its finitely generated projective modules are
stably free.
-/

noncomputable section

namespace Canon.UniversalParameters

universe u w

variable {I : Type u} [LinearOrder I] (C : GeneralizedCartanMatrix I)
  (ok : I → I → (Fin 2 →₀ ℕ) → Bool)

lemma extremes_le_nonZeroDivisors :
    extremes C ok ≤ nonZeroDivisors (MvPolynomial (Coefficient C ok) ℤ) := by
  refine Submonoid.closure_le.2 ?_
  rintro _ ⟨v, -, rfl⟩
  exact mem_nonZeroDivisors_of_ne_zero (MvPolynomial.X_ne_zero v)

instance : IsDomain (CoefficientRing C ok) :=
  IsLocalization.isDomain_localization (extremes_le_nonZeroDivisors C ok)

/-- Finitely generated projective modules over the universal coefficients are stably free, for
any set of colours. -/
theorem isStablyFree (M : Type w) [AddCommGroup M] [Module (CoefficientRing C ok) M]
    [Module.Finite (CoefficientRing C ok) M] [Module.Projective (CoefficientRing C ok) M] :
    Module.IsStablyFree (CoefficientRing C ok) M :=
  FreeResolution.isStablyFree_localization_mvPolynomial ℤ (extremes C ok) _ M

end Canon.UniversalParameters
