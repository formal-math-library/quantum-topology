import Canon.MatrixFactorization.Hmf
import Canon.Lemmas.MatrixFactorization.Computations
import Canon.Lemmas.MatrixFactorization.KoszulSum

/-!
# The cohomology of graded factorizations with zero differential

A graded factorization of the zero potential with zero differential has its basis elements for
a basis of its cohomology: the cohomology is finite-dimensional exactly when the basis is finite,
and it is not zero when there is a basis element.
-/

namespace MatrixFactorization

namespace Weighted

open GradedFactorization

variable (ι : Type) (n : ℕ) (G : Type) (p : G → ZMod 2) (d : G → ℤ)

/-- The differential of a factorization with zero differential induces the zero map modulo the
variables. -/
theorem dBar_zeroDifferential : (of (zeroDifferential ι n G p d)).dBar = 0 :=
  GradedFactorization.dBar_eq_zero _ fun g h => by
    have h0 : (of (zeroDifferential ι n G p d)).fac.d = 0 := rfl
    rw [h0]
    simp

/-- A factorization with zero differential and a finite basis has finite-dimensional
cohomology. -/
theorem finiteDimensional_cohomology_zeroDifferential [Finite G] :
    FiniteDimensional ℚ (of (zeroDifferential ι n G p d)).cohomology :=
  finiteDimensional_quot_of_finite (G := G) _

/-- A factorization with zero differential and an infinite basis does not have
finite-dimensional cohomology. -/
theorem not_finiteDimensional_cohomology_zeroDifferential [Infinite G] :
    ¬ FiniteDimensional ℚ (of (zeroDifferential ι n G p d)).cohomology :=
  not_finiteDimensional_quot_of_infinite (G := G) _ (dBar_zeroDifferential ι n G p d)

/-- A factorization with zero differential and a basis element has non-zero cohomology. -/
theorem nontrivial_cohomology_zeroDifferential [Nonempty G] :
    Nontrivial (of (zeroDifferential ι n G p d)).cohomology :=
  have : Nontrivial (G →₀ ℚ) := inferInstance
  (quotEquivOfEqZero (V := G →₀ ℚ) _ (dBar_zeroDifferential ι n G p d)).toEquiv.nontrivial

end Weighted

end MatrixFactorization
