/-
The Kauffman multi-bracket of a link diagram as a multilinear map.
-/
import Canon.LinkPoly.KauffmanBracket
import Canon.Diagram.Cable
import Canon.Lemmas.LinkPoly.PolynomialExpansion
import Mathlib.LinearAlgebra.Multilinear.Basic

/-!
# The Kauffman multi-bracket as a multilinear map

The Kauffman bracket skein module of the solid torus is the module of polynomials in one variable
`z` over the Laurent polynomials in `A`, the power `z ^ i` standing for `i` parallel copies of the
core.  The Kauffman multi-bracket of a framed link with `n` components is the multilinear map from
`n` copies of this module to the Laurent polynomials which sends monomials to the Kauffman bracket
of the cabled link.

## Main definitions

* `LinkPoly.multiBracketMap D`: the multi-bracket of the link diagram `D`, with its blackboard
  framing, as a multilinear map over `ℤ[A, A⁻¹]` with one argument for each component of `D`.
-/

namespace LinkPoly

open Diagram LaurentPolynomial

/-- The Kauffman multi-bracket `⟨ , …, ⟩_D` of a link diagram `D`, taken with its blackboard
framing, as a multilinear map over the Laurent polynomials `ℤ[A, A⁻¹]`.  It takes one polynomial
`p i` in `z` with Laurent polynomial coefficients, an element of the skein module of the solid
torus, for each component `i` of `D`.  Its value is the sum, over the families `m` of exponents
`m i` that occur in `p i`, of the product of the coefficients of `z ^ (m i)` in `p i` times the
Kauffman bracket of the cable of `D` in which the component `i` is replaced by `m i` parallel
copies.  So `⟨z ^ m_1, …, z ^ m_k⟩_D` is the Kauffman bracket of the cable with the
multiplicities `m`, and the map is the multilinear extension of these values.

See more: detcherry-kalfagianni-yang-tv-volume p.5
See more: detcherry-kalfagianni-sikora-small-manifolds p.9
Convention: the framed link is given by a diagram with its blackboard framing and its components are those of the diagram; the skein module of the solid torus is taken as the polynomials in `z` over the integer Laurent polynomials in `A`; the bracket of the empty diagram is 1, of a circle -A ^ 2 - A ^ (-2). -/
noncomputable def multiBracketMap (D : PD) :
    MultilinearMap ℤ[T;T⁻¹] (fun _ : D.Component => Polynomial ℤ[T;T⁻¹]) ℤ[T;T⁻¹] where
  toFun p := ∑ m ∈ Fintype.piFinset fun i => (p i).support,
    (∏ i, (p i).coeff (m i)) * kauffmanBracket (D.cable m)
  map_update_add' := by
    intro inst p j a b
    obtain rfl : inst = D.instDecidableEqComponent := Subsingleton.elim _ _
    exact sum_piFinset_prod_coeff_mul_update_add p _ j a b
  map_update_smul' := by
    intro inst p j c a
    obtain rfl : inst = D.instDecidableEqComponent := Subsingleton.elim _ _
    exact sum_piFinset_prod_coeff_mul_update_smul p _ j c a

end LinkPoly
