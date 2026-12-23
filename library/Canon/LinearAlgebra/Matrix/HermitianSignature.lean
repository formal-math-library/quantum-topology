/-
The signature of a hermitian complex matrix.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Algebra.Polynomial.Roots

/-!
# The signature of a hermitian matrix

For a hermitian complex matrix all eigenvalues are real; the signature is the number of positive
eigenvalues minus the number of negative ones, counted with multiplicity.  It is the complex
counterpart of `Matrix.signature`, which is for real matrices.

## Main definitions

* `Matrix.hermitianSignature A`: the signature of the hermitian matrix `A`.
-/

namespace Matrix

/-- The **signature** of a hermitian complex matrix `A`: the number of its positive eigenvalues
minus the number of its negative eigenvalues, counted with multiplicity, the eigenvalues being
the roots of the characteristic polynomial.  The eigenvalue `0` is not counted.

See more: standard notion (signature of a hermitian form, Sylvester's law of inertia)
Convention: meant for hermitian matrices, whose eigenvalues are real; the formula, through the real parts of the roots of the characteristic polynomial, is defined for every complex square matrix, a default outside that domain; the empty matrix has signature `0`. -/
noncomputable def hermitianSignature {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) : ℤ :=
  ((A.charpoly.roots.filter fun x => 0 < x.re).card : ℤ) -
    (A.charpoly.roots.filter fun x => x.re < 0).card

end Matrix
