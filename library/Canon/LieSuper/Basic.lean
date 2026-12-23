import Mathlib.Algebra.Module.Submodule.Lattice
import Mathlib.Algebra.Module.Equiv.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.BilinearMap

/-!
# Lie superalgebras

A *super vector space* is a module `L` written as the direct sum of an even part `L₀` and an odd
part `L₁`; an element of `Lᵢ` is homogeneous of degree `i ∈ ℤ/2`.  A *Lie superalgebra* is a super
vector space with a bilinear bracket that adds degrees, is super-antisymmetric and satisfies the
super Jacobi identity, both read on homogeneous elements.

The structure `LieSuperalgebraB R L` records this on a fixed `R`-module `L`: the two parts are
submodules indexed by `ZMod 2`, and the bracket is a bilinear map defined on all of `L`.

## Main definitions

* `LieSuperalgebraB R L`: a Lie superalgebra structure on the `R`-module `L`.
* `LieSuperalgebraB.IsIdeal`: graded ideals.
* `LieSuperalgebraB.IsSimple`: simple Lie superalgebras.
* `LieSuperalgebraB.IsIsomorphic`: existence of an isomorphism between two Lie superalgebras.
-/

/-- A **Lie superalgebra** structure on an `R`-module `L`.

The module is the direct sum of its even part `part 0` and its odd part `part 1`; an element of
`part i` is homogeneous of degree `i`.  The bracket is bilinear and, for homogeneous `x`, `y`, `z`
of degrees `i`, `j`, `k`,
* `[x, y]` is homogeneous of degree `i + j`;
* `[x, y] = -(-1)^(i j) [y, x]`;
* `(-1)^(k i) [x, [y, z]] + (-1)^(j k) [z, [x, y]] + (-1)^(i j) [y, [z, x]] = 0`.

See more: cdm-vassiliev-book p.470 ; cdm-vassiliev-book p.471
Convention: over any commutative ring the three identities are imposed as they stand, with no further axiom where 2 or 3 is not invertible. -/
structure LieSuperalgebraB (R : Type*) (L : Type*) [CommRing R] [AddCommGroup L] [Module R L] where
  /-- The homogeneous parts: `part 0` is the even part and `part 1` is the odd part. -/
  part : ZMod 2 → Submodule R L
  /-- The module is the direct sum of its even and its odd part. -/
  isCompl : IsCompl (part 0) (part 1)
  /-- The bracket, a bilinear map on the whole module. -/
  bracket : L →ₗ[R] L →ₗ[R] L
  /-- The bracket adds degrees. -/
  bracket_mem : ∀ (i j : ZMod 2) (x y : L), x ∈ part i → y ∈ part j → bracket x y ∈ part (i + j)
  /-- Super-antisymmetry. -/
  bracket_skew : ∀ (i j : ZMod 2) (x y : L), x ∈ part i → y ∈ part j →
    bracket x y = -((-1 : R) ^ (i.val * j.val) • bracket y x)
  /-- The super Jacobi identity. -/
  jacobi : ∀ (i j k : ZMod 2) (x y z : L), x ∈ part i → y ∈ part j → z ∈ part k →
    (-1 : R) ^ (k.val * i.val) • bracket x (bracket y z) +
      (-1 : R) ^ (j.val * k.val) • bracket z (bracket x y) +
      (-1 : R) ^ (i.val * j.val) • bracket y (bracket z x) = 0

namespace LieSuperalgebraB

variable {R : Type*} {L : Type*} {L' : Type*} [CommRing R] [AddCommGroup L] [Module R L]
  [AddCommGroup L'] [Module R L']

/-- A submodule `I` is an **ideal** of the Lie superalgebra `g` if it is graded, that is, the sum
of its intersections with the even and the odd part, and `[x, y] ∈ I` for every `x` and every
`y ∈ I`.

See more: standard textbooks -/
def IsIdeal (g : LieSuperalgebraB R L) (I : Submodule R L) : Prop :=
  I ≤ (I ⊓ g.part 0) ⊔ (I ⊓ g.part 1) ∧ ∀ x y : L, y ∈ I → g.bracket x y ∈ I

/-- A Lie superalgebra is **simple** if its bracket is not identically zero and its only ideals
are zero and the whole algebra.

See more: standard textbooks -/
def IsSimple (g : LieSuperalgebraB R L) : Prop :=
  (∃ x y : L, g.bracket x y ≠ 0) ∧ ∀ I : Submodule R L, g.IsIdeal I → I = ⊥ ∨ I = ⊤

/-- Two Lie superalgebras are **isomorphic** if there is a linear equivalence between them that
preserves the degree of homogeneous elements and the bracket.

See more: standard textbooks -/
def IsIsomorphic (g : LieSuperalgebraB R L) (g' : LieSuperalgebraB R L') : Prop :=
  ∃ e : L ≃ₗ[R] L', (∀ (i : ZMod 2) (x : L), x ∈ g.part i → e x ∈ g'.part i) ∧
    ∀ x y : L, e (g.bracket x y) = g'.bracket (e x) (e y)

end LieSuperalgebraB
