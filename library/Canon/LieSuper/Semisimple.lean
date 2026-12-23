/-
Semisimple Lie superalgebras.
-/
import Canon.LieSuper.Basic
import Mathlib.LinearAlgebra.Span.Defs

/-!
# Semisimple Lie superalgebras

The derived series of a subspace `a` of a Lie superalgebra starts with `a`, and each further term
is spanned by the brackets of two elements of the term before it.  The subspace is solvable when
the series reaches zero, and the Lie superalgebra is semisimple when zero is its only solvable
graded ideal.

## Main definitions

* `LieSuperalgebraB.derivedSeries g a`: the derived series of a submodule.
* `LieSuperalgebraB.IsSolvable g a`: some term of the derived series of `a` is zero.
* `LieSuperalgebraB.IsSemisimple g`: zero is the only solvable graded ideal.
-/

namespace LieSuperalgebraB

variable {R : Type*} {L : Type*} [CommRing R] [AddCommGroup L] [Module R L]

/-- The derived series of a submodule `a` of a Lie superalgebra: its term `0` is `a`, and its
term `j + 1` is the linear span of the brackets `[x, y]` of two elements `x`, `y` of its term
`j`. -/
def derivedSeries (g : LieSuperalgebraB R L) (a : Submodule R L) : ℕ → Submodule R L
  | 0 => a
  | j + 1 => Submodule.span R
      {z | ∃ x ∈ derivedSeries g a j, ∃ y ∈ derivedSeries g a j, g.bracket x y = z}

/-- A submodule of a Lie superalgebra is **solvable** if some term of its derived series is
zero. -/
def IsSolvable (g : LieSuperalgebraB R L) (a : Submodule R L) : Prop :=
  ∃ j : ℕ, g.derivedSeries a j = ⊥

/-- A Lie superalgebra is **semisimple** if zero is its only solvable graded ideal: a graded
ideal is zero as soon as some term of its derived series is zero.

See more: standard textbooks
Convention: the scalars form any commutative ring and no finiteness is asked; for a finite-dimensional Lie superalgebra over a field the condition says that the radical, the largest solvable graded ideal, is zero. -/
def IsSemisimple (g : LieSuperalgebraB R L) : Prop :=
  ∀ a : Submodule R L, g.IsIdeal a → g.IsSolvable a → a = ⊥

end LieSuperalgebraB
