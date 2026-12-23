import Canon.LinearAlgebra.CliffordAlgebra.TenfoldWay
import Mathlib.LinearAlgebra.CliffordAlgebra.Grading
import Mathlib.LinearAlgebra.Complex.Module

/-!
# The complex superalgebra `Cliff(1)`

`Cliff(1)` is the complex superalgebra on one odd generator `x` with `x * x = -1`. It is the
Clifford algebra of the quadratic form `z ↦ -z²` on the complex line, with the grading of a
Clifford algebra by even and odd parts.

## Main definitions

* `CliffordAlgebra.cliffOneForm`: the quadratic form `z ↦ -z²` on `ℂ`.
* `CliffordAlgebra.cliffOneSuperAlgebra`: the complex superalgebra `Cliff(1)`.
-/

noncomputable section

namespace CliffordAlgebra

/-- The quadratic form `z ↦ -z²` on the complex line. -/
def cliffOneForm : QuadraticForm ℂ ℂ :=
  -QuadraticMap.sq

/-- The complex superalgebra `Cliff(1)`: the complex algebra on one generator `x` with the one
relation `x * x = -1`, graded by `ZMod 2` with `x` odd. The algebra is the Clifford algebra of
the form `z ↦ -z²` on the complex line, in which `x = ι cliffOneForm 1`; the even part is
`grading 0` and the odd part is `grading 1`.

Convention: the quotient `ℂ⟨x⟩/(x² = -1)` is given as the Clifford algebra of the quadratic form
`z ↦ -z²` on `ℂ`, with `x` the image of `1`, and the grading by the even and the odd products of
`x`.

See more: johnson-freyd-classification-topological-orders p.22 -/
abbrev cliffOneSuperAlgebra : TenfoldWay.SuperAlgebra ℂ where
  carrier := CliffordAlgebra cliffOneForm
  grading := evenOdd cliffOneForm

end CliffordAlgebra

end
