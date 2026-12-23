/-
The quadratic Casimir tensor of a perfect bilinear form.
-/
import Mathlib.LinearAlgebra.BilinearForm.Basic
import Mathlib.LinearAlgebra.Contraction

/-!
# The quadratic Casimir tensor

A bilinear form `B` on a finitely generated projective module `g` which induces a bijection
of `g` onto its dual (over a field: a nondegenerate form on a finite-dimensional space)
identifies `g` with its dual, so the identity of `g`, an element of `g* ⊗ g`, becomes an
element of `g ⊗ g`.  For a metrized Lie algebra (a Lie algebra with an invariant symmetric
nondegenerate form) this element is the quadratic Casimir tensor: the `t` of the
Knizhnik–Zamolodchikov equations and of the braiding `exp(ħ t / 2)`.

## Main definition

* `LieAlgebra.casimirTensor B : g ⊗[K] g`, equal to `∑ i, e i ⊗ e' i` for every basis `e`
  with `B`-dual basis `e'` (proved in the tests, together with the contraction identities
  that characterise it).
-/

open TensorProduct

namespace LieAlgebra

variable {K g : Type*} [CommRing K] [AddCommGroup g] [Module K g] [Module.Finite K g]
  [Module.Projective K g]

open Classical in
/-- The quadratic Casimir tensor of a bilinear form `B` on a finitely generated projective
module `g`.  When `x ↦ B x ·` is a bijection of `g` onto its dual, it is the image of the
canonical element of `g* ⊗ g` (the one corresponding to the identity map of `g`) under the
inverse bijection applied to the first factor: for a basis `e i` of `g` and the dual basis
`e' i` with respect to the form, `B (e i) (e' j) = δ i j`, it is `∑ i, e i ⊗ e' i`.  For all
other forms it is `0`.  No Lie bracket enters the definition; for an invariant form on a Lie
algebra the tensor is invariant.

See more: cdm-vassiliev-book p.465
Convention: the value is `0` when `B` does not induce a bijection of `g` onto its dual; over a field that is when `B` is degenerate, and the source only considers nondegenerate forms. -/
noncomputable def casimirTensor (B : LinearMap.BilinForm K g) : g ⊗[K] g :=
  if hB : Function.Bijective B then
    LinearMap.rTensor g (LinearEquiv.ofBijective B hB).symm.toLinearMap
      ((dualTensorHomEquiv K g g).symm LinearMap.id)
  else 0

end LieAlgebra
