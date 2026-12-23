/-
The relations between the brackets of the gauged translations of the plane.
-/
import Canon.Lemmas.RefinedNotions.LocalConstancy.GaugedTable

/-!
# The relations of the gauged translations of the plane

The composites of the brackets with one, two and three arguments are tables of second derivatives
whose coefficients cancel.
-/

namespace RefinedNotions.LocalConstancy

set_option maxRecDepth 100000 in
/-- The linear bracket squares to zero. -/
theorem derivativesCancel_one : ∀ a, derivativesCancel (squareTerms (k := 1) (l := 0) degree [1]
    linearTable linearTable a) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The linear bracket is a derivation of the binary one. -/
theorem derivativesCancel_two : ∀ a, derivativesCancel (squareTerms (k := 2) (l := 0) degree [1]
    linearTable binaryTable a ++ squareTerms (k := 1) (l := 1) degree [1, Equiv.swap 0 1]
      binaryTable linearTable a) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The binary bracket satisfies the Jacobi identity. -/
theorem derivativesCancel_three : ∀ a, derivativesCancel (squareTerms (k := 2) (l := 1) degree
    [1, Equiv.swap 1 2, Equiv.swap 0 2 * Equiv.swap 1 2] binaryTable binaryTable a) = true := by
  decide +kernel

end RefinedNotions.LocalConstancy
