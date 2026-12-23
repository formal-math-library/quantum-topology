/-
The Conway potential function of an oriented link diagram as a state sum.
-/
import Canon.Diagram.Component
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Laurent

/-!
# The Conway potential function

The Conway potential function of an oriented link with numbered components is a rational function
of one variable for each component.  It is computed here from an oriented link diagram by state
sums: for a base arc, a state matches the crossings with the faces that do not touch the base
arc, every crossing being matched with a face at one of its four corners, and the weight of a
state is the product of the weights of the corners it uses.  The sum of the weights of the states
is the potential function times `t - t⁻¹`, where `t` is the variable of the base arc, and the
potential function is defined as the number that fits these equations for all base arcs; at
the points where all variables are `1` or `-1` it is found by the same equations along the
line through the point.

## Main definitions

* `LinkPoly.conwayPotential`: the value of the potential function of a diagram at a point with
  coordinates in a field.
* `LinkPoly.potentialSum`: the sum over the states relative to a base arc, with the variables
  units of any commutative ring.
-/

namespace LinkPoly

open Diagram

/-- The darts `d` and `e` see the same face of the diagram, where a dart `(c, i)` sees the face
that lies to the right of the arc leaving the crossing `c` at this dart: the face whose corner at
`c` lies between the darts `(c, i - 1)` and `(c, i)`. -/
def SameFace (D : PD) (d e : D.Dart) : Prop := (D.rotPerm * D.edgePerm).SameCycle d e

instance (D : PD) : DecidableRel (SameFace D) := fun d e =>
  inferInstanceAs (Decidable ((D.rotPerm * D.edgePerm).SameCycle d e))

/-- A state of a diagram relative to the base dart `b`: the choice at every crossing `c` of a
dart `(c, s c)`, hence of the corner at `c` of the face seen by this dart, such that the chosen
faces are different from the two faces along the arc of `b`, different crossings choose different
faces, and every face other than the two along the arc of `b` is chosen. -/
def IsPotentialState (D : PD) (b : D.Dart) (s : D.Crossing → ZMod 4) : Prop :=
  (∀ c, ¬ SameFace D (c, s c) b ∧ ¬ SameFace D (c, s c) (D.edge b)) ∧
    (∀ c c', SameFace D (c, s c) (c', s c') → c = c') ∧
    ∀ d, SameFace D d b ∨ SameFace D d (D.edge b) ∨ ∃ c, SameFace D d (c, s c)

instance (D : PD) (b : D.Dart) (s : D.Crossing → ZMod 4) : Decidable (IsPotentialState D b s) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

variable {R : Type*} [CommRing R]

/-- The weight of the corner seen by the dart `d = (c, i)` at its crossing `c`, the corner between
the darts `(c, i - 1)` and `(c, i)`.  Write `u` for the variable of the overcrossing strand at
`c` and `v` for the variable of the undercrossing strand.  At a positive crossing the weight is
`u` if both darts arrive at `c`, `u * v⁻¹` if the first arrives and the second leaves, `-v⁻¹` if
both leave, and `1` if the first leaves and the second arrives.  At a negative crossing the four
weights are `u⁻¹`, `1`, `-v` and `u⁻¹ * v`. -/
def potentialWeight (D : PD) (o : D.Orientation) (x : D.Dart → Rˣ) (d : D.Dart) : R :=
  let u : Rˣ := x (d.1, if D.oddOver d.1 then 1 else 0)
  let v : Rˣ := x (d.1, if D.oddOver d.1 then 0 else 1)
  if D.sign o d.1 = 1 then
    match o.out (d.1, d.2 - 1), o.out d with
    | false, false => (u : R)
    | false, true => (u : R) * ((v⁻¹ : Rˣ) : R)
    | true, true => -((v⁻¹ : Rˣ) : R)
    | true, false => 1
  else
    match o.out (d.1, d.2 - 1), o.out d with
    | false, false => ((u⁻¹ : Rˣ) : R)
    | false, true => 1
    | true, true => -(v : R)
    | true, false => ((u⁻¹ : Rˣ) : R) * (v : R)

/-- The state sum of an oriented diagram `D` relative to a base arc `b`, where `x d` is the
variable of the component through the dart `d`, a unit of a commutative ring.  The base arc is
either the arc that leaves a crossing at a dart, or a component without crossings.  In the first
case the sum runs over the states relative to the dart, and a state contributes the product of
the weights of its corners; it is `0` if the diagram has a component without crossings.  In the
second case the sum is `1` if the base component is the whole diagram, and `0` otherwise. -/
def potentialSum (D : PD) (o : D.Orientation) (x : D.Dart → Rˣ) : D.Dart ⊕ Fin D.loops → R
  | Sum.inl b =>
    if D.loops = 0 then
      ∑ s : D.Crossing → ZMod 4,
        if IsPotentialState D b s then ∏ c, potentialWeight D o x (c, s c) else 0
    else 0
  | Sum.inr _ => if D.numCrossings = 0 ∧ D.loops = 1 then 1 else 0

/-- The variable `t` of a component multiplied by the indeterminate `T` of the Laurent
polynomials: the unit `t T`, with inverse `t⁻¹ T⁻¹`. -/
noncomputable def scaledVariable {K : Type*} [Field K] (t : Kˣ) : (LaurentPolynomial K)ˣ where
  val := LaurentPolynomial.C (t : K) * LaurentPolynomial.T 1
  inv := LaurentPolynomial.C ((t⁻¹ : Kˣ) : K) * LaurentPolynomial.T (-1)
  val_inv := by
    rw [mul_mul_mul_comm, ← map_mul, ← LaurentPolynomial.T_add]
    simp
  inv_val := by
    rw [mul_mul_mul_comm, ← map_mul, ← LaurentPolynomial.T_add]
    simp

/-- The Conway potential function `∇` of an oriented link diagram `D`, evaluated at the point
with coordinates `x`, one for each component of the link: the number `v` such that, for every
base arc `b`, the state sum of `D` relative to `b`, with the variable `x a` on the component `a`,
is `v * (t - t⁻¹)`, where `t` is the variable of the component of `b`.  A base arc is the arc that
leaves a crossing at a given dart, or a component without crossings.

These equations fix no number at a point where every coordinate is `1` or `-1`.  There the
variables `x a` are replaced by `x a * T`, and the value is `Q(1)` for the Laurent polynomial
`Q` in `T` such that the state sum relative to every base arc is `Q * (t T - t⁻¹ T⁻¹)`: the
potential function of a link with several components is a Laurent polynomial, which has a
value at such a point.  The value is `0` if no number and no Laurent polynomial is fixed in
this way, as at the poles `t = 1` and `t = -1` of the potential function of a knot.

See more: bcgp-non-semisimple-tqft p.51
See more: standard textbooks
Convention: normalised so that the unknot has potential `1 / (t - t⁻¹)` and the Hopf link with linking number `1` has potential `1`; evaluated in a field at nonzero coordinates; `0` by default where the state sums fix no value, as at the poles `t = ±1` of the potential of a knot. -/
noncomputable def conwayPotential {K : Type*} [Field K] (D : PD) (o : D.Orientation)
    (x : D.Component → Kˣ) : K :=
  open Classical in
  if h : ∃! v : K, ∀ b : D.Dart ⊕ Fin D.loops,
      potentialSum D o (fun d => x (D.componentOf d)) b =
        v * ((x (Sum.elim D.componentOf D.loopComponent b) : K) -
          ((x (Sum.elim D.componentOf D.loopComponent b))⁻¹ : Kˣ))
  then h.choose
  else if h' : ∃! Q : LaurentPolynomial K, ∀ b : D.Dart ⊕ Fin D.loops,
      potentialSum D o (fun d => scaledVariable (x (D.componentOf d))) b =
        Q * ((scaledVariable (x (Sum.elim D.componentOf D.loopComponent b)) :
            LaurentPolynomial K) -
          ((scaledVariable (x (Sum.elim D.componentOf D.loopComponent b)))⁻¹ :
            (LaurentPolynomial K)ˣ))
  then LaurentPolynomial.eval₂ (RingHom.id K) 1 h'.choose
  else 0

end LinkPoly
