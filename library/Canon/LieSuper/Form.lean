import Canon.LieSuper.Basic
import Mathlib.LinearAlgebra.BilinearForm.Basic

/-!
# Bilinear forms on Lie superalgebras

Three properties of a bilinear form `B` on a Lie superalgebra `g`:

* `LieSuperalgebraB.IsEvenForm`: the even and the odd part are orthogonal;
* `LieSuperalgebraB.IsSupersymmetricForm`: `B x y = (-1)^(|x| |y|) B y x`;
* `LieSuperalgebraB.IsInvariantForm`: `B [x, y] z = B x [y, z]`.

Non-degeneracy is Mathlib's `LinearMap.BilinForm.Nondegenerate`.
-/

namespace LieSuperalgebraB

variable {R : Type*} {L : Type*} [CommRing R] [AddCommGroup L] [Module R L]

/-- A bilinear form on a Lie superalgebra is **even** (or consistent) if the even part and the odd
part are orthogonal to each other.

See more: standard textbooks -/
def IsEvenForm (g : LieSuperalgebraB R L) (B : LinearMap.BilinForm R L) : Prop :=
  ∀ x ∈ g.part 0, ∀ y ∈ g.part 1, B x y = 0 ∧ B y x = 0

/-- A bilinear form on a Lie superalgebra is **supersymmetric** if
`B x y = (-1)^(i j) B y x` for homogeneous `x`, `y` of degrees `i`, `j`.

See more: standard textbooks -/
def IsSupersymmetricForm (g : LieSuperalgebraB R L) (B : LinearMap.BilinForm R L) : Prop :=
  ∀ (i j : ZMod 2) (x y : L), x ∈ g.part i → y ∈ g.part j →
    B x y = (-1 : R) ^ (i.val * j.val) * B y x

/-- A bilinear form on a Lie superalgebra is **invariant** if `B [x, y] z = B x [y, z]` for all
`x`, `y`, `z`.

See more: cdm-vassiliev-book p.464 ; cdm-vassiliev-book p.471 -/
def IsInvariantForm (g : LieSuperalgebraB R L) (B : LinearMap.BilinForm R L) : Prop :=
  ∀ x y z : L, B (g.bracket x y) z = B x (g.bracket y z)

end LieSuperalgebraB
