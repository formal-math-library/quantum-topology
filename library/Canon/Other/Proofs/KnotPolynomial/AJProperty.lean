import Canon.Other.Proofs.CharacterVariety.KnotAPolynomial
import Canon.Other.Proofs.Knot.Diagram.Projection
import Canon.Other.Proofs.KnotPolynomial.ColoredJones
import Canon.Other.Proofs.KnotPolynomial.RecurrencePolynomial
import Mathlib.Analysis.Complex.Basic

/-!
# The AJ property

A knot has the AJ property if the recurrence polynomial of its coloured Jones function, at
`t = -1`, agrees with its A-polynomial up to factors in `M` alone.
-/

noncomputable section

open Polynomial LaurentPolynomial

namespace Canon

/-- The inclusion of `ℤ[t^±1]` in `ℂ[t^±1]`. -/
def laurentComplexification : ℤ[T;T⁻¹] →+* ℂ[T;T⁻¹] :=
  AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℂ)

/-- The unit `t²` of `ℂ[t^±1]`, the parameter in `L M = t² M L`. -/
def variableSquare : ℂ[T;T⁻¹]ˣ := (isUnit_T 2).unit

/-- The recurrence polynomial of a two-sided sequence `J` in `ℤ[t^±1]` becomes `M`-essentially
equal to `A` at `t = -1`: over `ℂ[t^±1]`, with `(M f)(n) = t^(2n) f(n)` and `(L f)(n) = f(n + 1)`,
the sequence has a recurrence polynomial with coefficients in `ℤ[t^±1, M]` with that value. -/
def IsAJPair (J : ℤ → ℤ[T;T⁻¹]) (A : ℂ[X][X]) : Prop :=
  ∃ α : (ℤ[T;T⁻¹])[X][X],
    IsRecurrencePolynomial laurentComplexification variableSquare
        (fun n => laurentComplexification (J n)) α ∧
      MEssentiallyEqual (reduceAtNegOne α) A

/-- `A` is the A-polynomial of the knot and forms an AJ pair with its coloured Jones function. -/
def Knot.HasAJPropertyWith (K : Knot) (A : ℂ[X][X]) : Prop :=
  CharacterVariety.IsKnotAPolynomial K.1.sphereImage A ∧
    ∃ D : LinkDiagram, D.Represents K.1 ∧ IsAJPair D.coloredJones A

/-- The AJ property of a knot: at `t = -1` the recurrence polynomial of its coloured Jones
function becomes its A-polynomial, up to a factor that depends on `M` only.


-/
def Knot.HasAJProperty (K : Knot) : Prop :=
  ∃ A : ℂ[X][X], K.HasAJPropertyWith A

end Canon
