/-
The linear equations of a carrier are the matching equations.
-/
import Canon.Lemmas.Links3.Proofs.PolyhedralGluing.Carrier
import Canon.Lemmas.NormalSurfaces.Knottedness.CarrierEquations

/-!
# The linear equations of a carrier

For the bound on indecomposable weights the certificate of knottedness writes the conditions on a
weight of a carrier as a list of linear equations.  Their solutions are the official solutions of
the matching equations.

## Main result

* `Published3.Links.Carrier.solvesAll_equations_iff`
-/

namespace Published3.Links.Carrier

open NormalSurfaces.Knottedness PatternedComplex

/-- **The equations of a carrier.** Numbers for the points of the carrier solve the listed linear
equations exactly when they come from numbers for the discs which solve the official matching
equations. -/
theorem solvesAll_equations_iff {C : PatternedComplex} {R : C.Carrier} (w : Point R.count → ℕ) :
    NormalSurface.SolvesAll R.equations w ↔
      ∃ x ∈ (discSystem R).matchingSolutions ℕ, w = fun p => x ((discSystem R).disc p) :=
  (PatternedComplex.Carrier.solvesAll_equations_iff w).trans (solvesMatching_iff w)

end Published3.Links.Carrier
