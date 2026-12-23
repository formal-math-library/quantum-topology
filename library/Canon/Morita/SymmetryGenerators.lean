/-
The symmetry generators of a Morita context between an algebra and its opposite.
-/
import Canon.Morita.Conjugate

/-!
# Symmetry generators of a Morita context

Let `A` be an algebra over a commutative ring `k`, with opposite algebra `Aᵒᵖ`, and let `s` be a
Morita context between `A` and `Aᵒᵖ`.

`Morita.Context.SymmetryGenerators s`: four maps of bimodules between the two bimodules of `s`
and their conjugates, two in each direction.  A field theory on unoriented surfaces with values
in algebras, which has such a Morita context, assigns them to the symmetry generators of the
presentation of the unoriented bordism bicategory.
-/

universe u

open CategoryTheory

namespace Morita

namespace Context

variable {k : Type u} [CommRing k] {A : Alg2.{u} k}

/-- *Symmetry generators* for a Morita context `s` between an algebra `A` and its opposite
algebra `Aᵒᵖ`: four maps of bimodules between the bimodules of `s` and their conjugates.  Write
`P = s.N` for the `(A, Aᵒᵖ)`-bimodule and `Q = s.M` for the `(Aᵒᵖ, A)`-bimodule of `s`, and
`P̄`, `Q̄` for their conjugates, the same modules with both actions reversed.  The four maps are
`P̄ ⟶ P`, `P ⟶ P̄`, `Q ⟶ Q̄` and `Q̄ ⟶ Q`.  No relation between the four maps is required.

See more: schommer-pries-thesis-2d-extended-tqft p.270
See more: schommer-pries-thesis-2d-extended-tqft p.271
See more: schommer-pries-thesis-2d-extended-tqft p.233
See more: schommer-pries-thesis-2d-extended-tqft p.271
See more: schommer-pries-thesis-2d-extended-tqft p.270
Convention: the `(A, Aᵒᵖ)`-bimodule, which the page calls `M`, is the field `N` of `Morita.Context A A.op`, and the `(Aᵒᵖ, A)`-bimodule, which the page calls `N`, is its field `M`; the relations which accompany the symmetry generators are not part of this notion. -/
structure SymmetryGenerators (s : Context A A.op) where
  /-- The map from the conjugate of the `(A, Aᵒᵖ)`-bimodule to the bimodule. -/
  ofConj : Alg2.conj s.N ⟶ s.N
  /-- The map from the `(A, Aᵒᵖ)`-bimodule to its conjugate. -/
  toConj : s.N ⟶ Alg2.conj s.N
  /-- The map from the `(Aᵒᵖ, A)`-bimodule to its conjugate. -/
  toConjOp : s.M ⟶ Alg2.conjOp s.M
  /-- The map from the conjugate of the `(Aᵒᵖ, A)`-bimodule to the bimodule. -/
  ofConjOp : Alg2.conjOp s.M ⟶ s.M

end Context

end Morita
