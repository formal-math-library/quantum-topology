import Canon.Other.Proofs.CharacterVariety.KnotAPolynomial
import Canon.Other.Proofs.Manifold.Hyperbolic.DeformedVolume
import Mathlib.Algebra.Algebra.Spectrum.Basic
import Mathlib.Algebra.Polynomial.Bivariate
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# The branch of an A-polynomial curve through the complete structure

Over meridian eigenvalues `M = exp (π i (a - 1))` the branch of the curve `A(L, M) = 0` of a knot
that starts at the point `(L, M) = (-1, 1)` of the complete hyperbolic structure and follows the
incomplete structures near it. Several branches may start at that point. On that of the incomplete
structures `L` is the eigenvalue of their longitude holonomy; between it and its inverse the
variation of the volume decides, equation (5.6) of Gukov.
-/

noncomputable section

open Polynomial
open scoped MatrixGroups unitInterval

namespace Canon.CharacterVariety

open UpperHalfSpace3

/-- The number `z` is an eigenvalue of a matrix in `SL(2, ℂ)` which acts as the holonomy of the
preferred longitude of the knot `K` in a structure, deformed from the complete one, in which the
meridian turns about a geodesic by `2 π b`. -/
def IsLongitudeEigenvalueOfDeformedStructure (K : Set SphereThree) (b : ℝ) (z : ℂ) : Prop :=
  ∃ (τ : SolidTorus → SphereThree) (hτ : IsTube τ), IsSeifertFramed τ ∧ tubeCore τ = K ∧
    ∃ Γ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3),
      IsUniformizingGroup Γ (manifoldInterior 3 ↥(knotExterior τ)) ∧
      ∃ (φ : manifoldInterior 3 ↥(knotExterior τ) ≃ₜ MulAction.orbitRel.Quotient Γ UpperHalfSpace3)
        (F : I → HyperbolicDevelopingPair Γ) (m n : Γ),
        IsConeDeformation (fun _ : Unit => ⇑hτ.exteriorTorusMap) φ F m n b ∧
        ∃ A : SL(2, ℂ), (∀ p, (F 1).holonomy n p = A • p) ∧
          z ∈ spectrum ℂ (A : Matrix (Fin 2) (Fin 2) ℂ)

/-- For the knot `K` with reduced A-polynomial `A`, the function `l` is, over the nondegenerate
interval `U` of parameters, which may end at `1`, the eigenvalue of the longitude along a branch of
the curve `A (l, m) = 0` (5.5) through the point `(l, m) = (-1, 1)` of the complete hyperbolic
structure, the branch of the incomplete structures near it: `l` is continuous, `l 1 = -1`, `l a` is
an eigenvalue of the longitude's holonomy in a structure deformed to the parameter `a`,
`(l a, exp (π i (a - 1)))` lies on the curve, and the volume `V a` of these structures varies by
(5.6), `dV / da = -2π log |l a|`.

-/
def IsBranchThroughCompleteStructure (K : Set SphereThree) (A : ℂ[X][X]) (U : Set ℝ)
    (l : ℝ → ℂ) : Prop :=
  IsReducedKnotAPolynomial K A ∧
    1 ∈ U ∧ U.Nontrivial ∧ IsPreconnected U ∧ ContinuousOn l U ∧ l 1 = -1 ∧
    (∀ a ∈ U, IsLongitudeEigenvalueOfDeformedStructure K (a - 1) (l a) ∧
      A.evalEval (Complex.exp (Real.pi * Complex.I * (a - 1))) (l a) = 0) ∧
    ∃ V : ℝ → ℝ, ∀ a ∈ U, HasDeformedKnotVolume K (a - 1) (V a) ∧
      HasDerivWithinAt V (-(2 * Real.pi * Real.log ‖l a‖)) U a

end Canon.CharacterVariety

end
