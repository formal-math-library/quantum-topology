import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.ZMod.Basic

/-!
# Forms attached to a Seifert matrix

An integer square matrix `V`, thought of as the matrix of a Seifert pairing, gives a symmetric
form `V + Vᵀ` and a quadratic form modulo two, whose Arf invariant is an invariant of the knot.
This file holds the quadratic form and the Arf invariant; Seifert surfaces and the determinant
enter in `Canon.KnotPolynomial.SeifertMatrix`.

Signs follow the convention `V a b = lk(a, b⁺)`, under which the right-handed trefoil has the
matrix `!![-1, 1; 0, -1]`.
-/

noncomputable section

namespace Canon

open Matrix

namespace SeifertForm

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The quadratic form modulo two of a Seifert matrix `V`, `x ↦ x V xᵀ` on `(ℤ/2)ⁿ`; its polar
form is given by `V + Vᵀ`.
-/
def mod2Form (V : Matrix n n ℤ) : QuadraticForm (ZMod 2) (n → ZMod 2) :=
  (V.map fun a : ℤ => (a : ZMod 2)).toQuadraticForm'

end SeifertForm

/-- `a` is the Arf invariant of the quadratic form `q` on a finite module over `ℤ/2`: the value
`a` is taken by a majority of the vectors. A form that takes both values equally often, which
happens when it is non-zero somewhere on its radical, has none.

-/
def IsArfOfForm {W : Type*} [AddCommGroup W] [Module (ZMod 2) W] [Fintype W]
    (q : QuadraticForm (ZMod 2) W) (a : ZMod 2) : Prop :=
  Fintype.card {x // q x ≠ a} < Fintype.card {x // q x = a}

end Canon
