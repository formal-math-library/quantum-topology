import Canon.LieSuper.Basic
import Mathlib.LinearAlgebra.Basis.Defs

/-!
# Homogeneous bases of a Lie superalgebra

A homogeneous basis of a Lie superalgebra is a basis of the underlying module that consists of
even and of odd vectors. Tensors over a Lie superalgebra are written in the coordinates of such a
basis, and the signs of the super vector space are read from the degrees of its vectors.

## Main definitions

* `LieSuperalgebraB.HomogeneousBasis g ι`: a basis of `g` indexed by `ι` whose vectors are
  homogeneous, together with their degrees.
-/

namespace LieSuperalgebraB

variable {R : Type*} [CommRing R] {L : Type*} [AddCommGroup L] [Module R L]

/-- A **homogeneous basis** of the Lie superalgebra `g` indexed by `ι`: a basis of the module of
`g` together with a degree in `ℤ/2` for each index, such that the basis vector `basis i` lies in
the part of `g` of degree `degree i`. So each vector of the basis is even or odd, and the degrees
say which.

See more: standard textbooks
Convention: the degrees of the vectors are part of the data; over a ring with 0 ≠ 1 they are determined by the basis. -/
structure HomogeneousBasis (g : LieSuperalgebraB R L) (ι : Type*) where
  /-- The basis of the underlying module. -/
  basis : Module.Basis ι R L
  /-- The degree of each vector of the basis. -/
  degree : ι → ZMod 2
  /-- Each vector of the basis is homogeneous, of the given degree. -/
  mem_part : ∀ i, basis i ∈ g.part (degree i)

end LieSuperalgebraB
