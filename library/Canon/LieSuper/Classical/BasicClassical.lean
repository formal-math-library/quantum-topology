import Canon.Lemmas.LieSuper.Kac.EvenPart
import Canon.LieSuper.Metrized
import Mathlib.Algebra.Lie.Semisimple.Defs
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Basic classical Lie superalgebras

Kac singles out the basic classical Lie superalgebras by three properties of a finite-dimensional
Lie superalgebra `g` over an algebraically closed field of characteristic zero: `g` is simple, its
even part is a reductive Lie algebra, and `g` carries a non-degenerate even supersymmetric
invariant bilinear form.

## Main definitions

* `ComparisonTheorems.BasicClassical.IsBasicClassical g`: the three properties.
-/

namespace ComparisonTheorems.BasicClassical

universe u v

variable {K : Type u} [Field K] {L : Type v} [AddCommGroup L] [Module K L]

/-- A Lie superalgebra `g` over an algebraically closed field of characteristic zero is **basic
classical** if it is finite-dimensional and

* `g` is simple: its bracket is not identically zero and its only graded ideals are zero and `g`;
* the even part of `g`, a Lie algebra under the bracket, is reductive: its radical is its centre;
* `g` carries a non-degenerate bilinear form `B` that is even, supersymmetric and invariant:
  the even and the odd part are orthogonal, `B x y = (-1)^(|x| |y|) B y x` for homogeneous `x`,
  `y`, and `B [x, y] z = B x [y, z]`.

See more: Kac, Lie superalgebras (Adv. Math. 26, 1977), 1.1 and 2.3
Convention: a simple Lie algebra, that is a simple Lie superalgebra with zero odd part, counts as basic classical. -/
structure IsBasicClassical [IsAlgClosed K] [CharZero K] (g : LieSuperalgebraB K L) : Prop where
  /-- The Lie superalgebra is finite-dimensional. -/
  finite : Module.Finite K L
  /-- The Lie superalgebra is simple. -/
  isSimple : g.IsSimple
  /-- The even part is reductive. -/
  hasCentralRadical : LieAlgebra.HasCentralRadical K (g.part 0)
  /-- There is a non-degenerate even supersymmetric invariant form. -/
  exists_isMetrized : ∃ B : LinearMap.BilinForm K L, g.IsMetrized B

end ComparisonTheorems.BasicClassical
