import Canon.QuantumGroup.CartanDatum
import Mathlib.Algebra.Lie.Basis.Basic
import Mathlib.Algebra.Lie.Killing
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.RingTheory.Finiteness.Defs

/-!
# Split semisimple Lie algebras with Chevalley generators

A semisimple Lie algebra `g` is split by a Cartan subalgebra `H` when every element of `H` acts
on `g` by a triangularizable endomorphism.  Chevalley generators for `(g, H)` are elements `h i`,
`e i`, `f i`, indexed by the simple roots, that satisfy the Chevalley–Serre relations of the
Cartan matrix of `g`; Mathlib packages them as a `LieAlgebra.Basis`.

## Main definitions

* `LieAlgebra.IsSplitSemisimpleWith b C`: the pair `(g, H)` is split semisimple and `b` consists
  of Chevalley generators of it with the Cartan matrix of the datum `C`.
-/

namespace LieAlgebra

/-- The Lie algebra `g` over `R` is **split semisimple with Chevalley generators** `b` for the
Cartan subalgebra `H` and with the **Cartan matrix** of the datum `C`:

* the Killing form of `g` is nondegenerate, which over a field of characteristic zero says that
  `g` is semisimple;
* `H` is a Cartan subalgebra and all its elements act on `g` by triangularizable endomorphisms,
  so that it is splitting;
* the generators `h i`, `e i`, `f i` of `b`, which are `sl₂`-triples with the Chevalley–Serre
  relations, with the `h i` a basis of `H` and the `e i`, `f i` generating `g`, have the Cartan
  numbers `a i j` of `C`: `⁅h i, e j⁆ = a i j • e j`, that is `a i j = α_j (h_i)`.

See more: standard notion (Wikipedia, Split Lie algebra; Etingof, Lie groups and Lie algebras,
arXiv:2201.09397)
Convention: `b` is Mathlib's `LieAlgebra.Basis`: `sl₂`-triples `h i, e i, f i` (so `e i ≠ 0`) with `⁅e i, f j⁆ = 0` for `i ≠ j`, `h` a basis of `H`, `e, f` generating `g`; `g` finite free over a ℚ-algebra, semisimple: Killing form nondegenerate; `a i j = α_j (h i)`, with symmetrizers. -/
structure IsSplitSemisimpleWith {ι R g : Type*} [Finite ι] [CommRing R] [Algebra ℚ R] [LieRing g]
    [LieAlgebra R g] [Module.Finite R g] [Module.Free R g] {H : LieSubalgebra R g}
    (b : Basis ι H) (C : QuantumGroup.CartanDatum ι) : Prop where
  /-- The Killing form is nondegenerate. -/
  isKilling : IsKilling R g
  /-- `H` is a Cartan subalgebra. -/
  isCartanSubalgebra : H.IsCartanSubalgebra
  /-- The elements of `H` act on `g` by triangularizable endomorphisms. -/
  isTriangularizable : LieModule.IsTriangularizable R H g
  /-- The Cartan numbers of the generators are those of the datum. -/
  lie_h_e : ∀ i j, ⁅b.h i, b.e j⁆ = C.cartan i j • b.e j

end LieAlgebra
