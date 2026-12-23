/-
The equation of a line in the torus, for examples of zero loci.
-/
import Mathlib.Algebra.MvPolynomial.Basic

/-!
# The line `m = 1`

* `StandardForms.NewtonPolygon.lineEq`: the polynomial `m - 1`, whose zero locus in the torus is
  the standard example of a curve with ideal points.
-/

namespace StandardForms.NewtonPolygon

/-- The polynomial `m - 1`. -/
noncomputable def lineEq : MvPolynomial (Fin 2) ℤ := MvPolynomial.X 1 - 1

end StandardForms.NewtonPolygon
