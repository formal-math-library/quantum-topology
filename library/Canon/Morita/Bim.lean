/-
The bicategory of rings, bimodules and maps of bimodules.
-/
import Canon.Morita.Bicategory

/-!
# The bicategory `Bim` of rings and bimodules

The bicategory `Bim` has the rings as objects, the bimodules as 1-morphisms and the maps of
bimodules as 2-morphisms: a 1-morphism from a ring `A` to a ring `B` is an abelian group with a
left action of `A` and a right action of `B` that commute, and a 2-morphism is an additive map
commuting with both actions.  It is the Morita bicategory `Morita.Alg2` of the algebras over
the ring of integers, a ring being an algebra over the integers in exactly one way.

## Main definitions

* `Morita.Bim`: the type of objects, the rings.
* `Morita.Bim.of R`: the ring `R` as an object.
* `Morita.Bim.bicategory`: the bicategory structure.
-/

open CategoryTheory

namespace Morita

/-- The type of objects of the bicategory `Bim`: the rings, each bundled with its structure of
an algebra over the ring of integers. -/
abbrev Bim : Type 1 :=
  Alg2 ℤ

namespace Bim

/-- The ring `R` as an object of `Bim`. -/
abbrev of (R : Type) [Ring R] : Bim :=
  Alg2.of ℤ R

/-- The bicategory `Bim` of rings, bimodules and maps of bimodules.  Its objects are the rings.
A 1-morphism from a ring `A` to a ring `B` is an `(A, B)`-bimodule: an abelian group with a left
action of `A` and a right action of `B`, each by additive endomorphisms, that commute.  A
2-morphism between two `(A, B)`-bimodules is a map of bimodules: an additive map that commutes
with the left actions of `A` and with the right actions of `B`.  The composite of an
`(A, B)`-bimodule `M` and a `(B, C)`-bimodule `N` is the tensor product `M ⊗_B N`, the identity
1-morphism of `A` is `A` with its two actions by multiplication, and the associativity and unit
constraints are the canonical isomorphisms of tensor products.

It is the Morita bicategory of the algebras over the ring of integers.

Convention: a 1-morphism `A ⟶ B` has `A` acting on the left and `B` on the right, and composition is in diagrammatic order, `M ≫ N = M ⊗_B N`; the rings lie in the lowest universe.

See more: lauda-categorification-quantum-sl2 p.8 -/
instance bicategory : Bicategory.{0, 1} Bim :=
  Alg2.bicategory

end Bim

end Morita
