import Canon.Lemmas.Links3.Proofs.NormalSurface.FundamentalSolution
import Canon.Lemmas.NormalSurfaces.Knottedness.CarrierEquations

/-!
# Indecomposable weights of a carrier

The conditions on a weight of a carrier are homogeneous linear equations. The indecomposable weights
are the minimal Hilbert basis of any system of such equations.
-/

open Matrix NormalSurfaces.Knottedness.PatternedComplex

namespace Published3.Links.CarrierWeight

variable {C : NormalSurfaces.Knottedness.PatternedComplex} (R : C.Carrier)

/-- The equations of a carrier, as a matrix, have the weights of the carrier as their solutions. -/
theorem mulVec_equations_eq_zero_iff (w : Point R.count → ℕ) :
    of R.equations.get *ᵥ (fun x => (w x : ℤ)) = 0 ↔ R.SolvesMatching w :=
  (FundamentalSolution.solvesAll_iff w).symm.trans (Carrier.solvesAll_equations_iff w)

/-- **Indecomposable weights** are the minimal Hilbert basis of every system of linear equations
whose solutions are the weights of the carrier. -/
theorem isIndecomposable_iff {m : Type*} (A : Matrix m (Point R.count) ℤ)
    (hA : ∀ w : Point R.count → ℕ, A *ᵥ (fun x => (w x : ℤ)) = 0 ↔ R.SolvesMatching w)
    (w : Point R.count → ℕ) :
    R.IsIndecomposable w ↔ Published3.NormalSurface.IsHilbertBasisElement A w := by
  refine (FundamentalSolution.isIndecomposableSolution_iff w).trans ?_
  simp only [Published3.NormalSurface.IsHilbertBasisElement, hA, mulVec_equations_eq_zero_iff]

end Published3.Links.CarrierWeight
