/-
Metrized Lie superalgebras.
-/
import Canon.LieSuper.Form
import Mathlib.LinearAlgebra.BilinearForm.Properties

/-!
# Metrized Lie superalgebras

A metrized Lie superalgebra is a Lie superalgebra with a non-degenerate invariant bilinear form
that is symmetric in the sense of super vector spaces: the even and the odd part are orthogonal,
the form is symmetric on the even part and antisymmetric on the odd part.  A metrized Lie algebra
is the purely even case.

## Main definitions

* `LieSuperalgebraB.IsMetrized g B`: the bilinear form `B` makes `g` a metrized Lie superalgebra.
-/

namespace LieSuperalgebraB

variable {R : Type*} {L : Type*} [CommRing R] [AddCommGroup L] [Module R L]

/-- A bilinear form `B` makes the Lie superalgebra `g` a **metrized** Lie superalgebra if `B` is
non-degenerate, invariant (`B [x, y] z = B x [y, z]`) and symmetric in the graded sense: even and
odd elements are orthogonal, and `B x y = (-1)^(|x| |y|) B y x` for homogeneous `x`, `y`.  For a
purely even `g` this is a Lie algebra with a non-degenerate invariant symmetric bilinear form.

See more: cdm-vassiliev-book p.198
See more: bar-natan-le-thurston-wheels p.22
Convention: in the super case the form is even and supersymmetric, the symmetric forms of the category of super vector spaces. -/
structure IsMetrized (g : LieSuperalgebraB R L) (B : LinearMap.BilinForm R L) : Prop where
  /-- The form is non-degenerate. -/
  nondegenerate : B.Nondegenerate
  /-- The even and the odd part are orthogonal. -/
  even : g.IsEvenForm B
  /-- The form is symmetric in the graded sense. -/
  supersymmetric : g.IsSupersymmetricForm B
  /-- The form is invariant. -/
  invariant : g.IsInvariantForm B

end LieSuperalgebraB
