/-
The algebra of the Floer complexes of a manifold with boundary, as monopole Floer theory uses
them: the matrices of the “to” and “from” differentials and of the map `U`.
-/
import Canon.HeegaardFloer.Holomorphic.Flavour
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Complexes of a flow on a manifold with boundary

The critical points are of three kinds, given by sets `O`, `S` and `U` (irreducible, boundary
stable, boundary unstable).  A matrix `n` counts the trajectories with an interior point and a
matrix `nb` those in the boundary.  The “to” complex is spanned by `O` and `S`, the “from”
complex by `O` and `U`; a boundary obstructed trajectory, from `S` to `U`, enters composed with a
trajectory next to it.

## Main definitions

* `MonopoleFloer.checkMatrix O S U n nb`: the matrix of the “to” differential.
* `MonopoleFloer.hatMatrix O S U n nb`: the matrix of the “from” differential.
* `MonopoleFloer.checkMapMatrix O S U n nb m mb`: the matrix of the map of the “to” complex from
  the counts `m`, `mb` of a cobordism.
* `MonopoleFloer.matrixHomology`, `MonopoleFloer.matrixModuleHomology`: homology of a matrix, and
  with the action of a second one as a module over the polynomial ring.
-/

open scoped Polynomial

noncomputable section

namespace MonopoleFloer

variable {R : Type*} [CommRing R] {A : Type*} (O S U : Set A) (n nb m mb : A → A → R)

open Classical in
/-- The matrix of the *“to” differential* `∂̌ = [∂oo, -∂uo ∂̄su; ∂os, ∂̄ss - ∂us ∂̄su]` on the
generators in `O ∪ S`: the entry at `(x, y)` is the coefficient of `y` in the image of `x`.

See more: kmos-monopoles-lens-space-surgeries p.24
Convention: the signs are those of integral monopole homology, which agree with the source's matrix modulo two; entries not summable by finitely many terms are zero. -/
def checkMatrix (x y : ↥(O ∪ S)) : R :=
  if (x : A) ∈ O then n x y
  else (if (y : A) ∈ S then nb x y else 0) - ∑ᶠ c ∈ U, nb x c * n c y

open Classical in
/-- The matrix of the *“from” differential* `∂̂ = [∂oo, ∂uo; -∂̄su ∂os, -∂̄uu - ∂̄su ∂us]` on the
generators in `O ∪ U`: the entry at `(x, y)` is the coefficient of `y` in the image of `x`.

See more: kmos-monopoles-lens-space-surgeries p.24
Convention: the signs are those of integral monopole homology, which agree with the source's matrix modulo two; entries not summable by finitely many terms are zero. -/
def hatMatrix (x y : ↥(O ∪ U)) : R :=
  if (y : A) ∈ O then n x y
  else -(if (x : A) ∈ U then nb x y else 0) - ∑ᶠ c ∈ S, n x c * nb c y

open Classical in
/-- The matrix on `O ∪ S` of the map `m̌ = [moo, -muo ∂̄su - ∂uo m̄su; mos, m̄ss - mus ∂̄su - ∂us m̄su]`
of the counts `m` and `mb`.

See more: kmos-monopoles-lens-space-surgeries p.25
Convention: one set of classes serves both ends, for the endomorphisms of one complex as `U` needs, a special case of the source's map; signs as in integral monopole homology, agreeing with the source modulo two; entries not summable by finitely many terms are zero. -/
def checkMapMatrix (x y : ↥(O ∪ S)) : R :=
  if (x : A) ∈ O then m x y
  else (if (y : A) ∈ S then mb x y else 0) - ∑ᶠ c ∈ U, (nb x c * m c y + mb x c * n c y)

variable {G : Type*}

/-- The endomorphism of the free module on `G` with the matrix `k`: `x` goes to `∑ y, k x y • y`,
to zero where infinitely many entries are not zero. -/
def matrixEndomorphism (k : G → G → R) : Module.End R (G →₀ R) :=
  Finsupp.linearCombination R fun x => ∑ᶠ y, Finsupp.single y (k x y)

/-- The homology of the matrix `k`: the cycles modulo the boundaries among them. -/
def matrixHomology (k : G → G → R) : ModuleCat R :=
  letI : AddCommGroup ↥(LinearMap.ker (matrixEndomorphism k)) := Submodule.addCommGroup _
  ModuleCat.of R
    (↥(LinearMap.ker (matrixEndomorphism k)) ⧸
      (LinearMap.range (matrixEndomorphism k)).submoduleOf
        (LinearMap.ker (matrixEndomorphism k)))

/-- The homology of the matrix `k` as a module over the polynomial ring, the variable acting by
the matrix `v`. -/
def matrixModuleHomology (k v : G → G → R) : ModuleCat R[X] :=
  HeegaardFloer.polynomialHomology (matrixEndomorphism v) (matrixEndomorphism k)

end MonopoleFloer
