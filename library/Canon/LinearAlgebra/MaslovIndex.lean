/-
The Maslov index of three subspaces of a real vector space with a bilinear form.
-/
import Mathlib.LinearAlgebra.QuadraticForm.Signature
import Mathlib.LinearAlgebra.Prod
import Mathlib.Data.Real.Basic

/-!
# The Maslov index of a triple of subspaces

Let `B` be a bilinear form on a real vector space `V` and let `L₁`, `L₂`, `L₃` be subspaces of
`V`.  On the space of pairs `(x₁, x₂)` with `x₁ ∈ L₁`, `x₂ ∈ L₂` and `x₁ + x₂ ∈ L₃` there is the
quadratic form `(x₁, x₂) ↦ B x₂ (x₁ + x₂)`, and the Maslov index of the triple is its signature.

When `B` is a symplectic form and the three subspaces are Lagrangian, the value of this quadratic
form depends only on the sum `v = x₁ + x₂`, a vector of `L₃ ∩ (L₁ + L₂)`, and it is the quadratic
form of the symmetric bilinear form `⟨v, w⟩ = B x₂ w` on `L₃ ∩ (L₁ + L₂)` used by Turaev to define
the Maslov index `μ(L₁, L₂, L₃)`; so both have the same signature.

## Main definitions

* `LinearMap.BilinForm.maslovDomain L₁ L₂ L₃`: the pairs `(x₁, x₂)` in `L₁ × L₂` whose sum lies
  in `L₃`.
* `LinearMap.BilinForm.maslovForm B L₁ L₂ L₃`: the quadratic form `(x₁, x₂) ↦ B x₂ (x₁ + x₂)` on
  these pairs.
* `LinearMap.BilinForm.maslovIndexB B L₁ L₂ L₃`: the Maslov index, an integer.
-/

noncomputable section

namespace LinearMap.BilinForm

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The pairs `(x₁, x₂)` of vectors with `x₁ ∈ L₁`, `x₂ ∈ L₂` and `x₁ + x₂ ∈ L₃`, a subspace of
`V × V`. -/
def maslovDomain (L₁ L₂ L₃ : Submodule ℝ V) : Submodule ℝ (V × V) :=
  L₁.prod L₂ ⊓ L₃.comap (LinearMap.fst ℝ V V + LinearMap.snd ℝ V V)

/-- The quadratic form `(x₁, x₂) ↦ B x₂ (x₁ + x₂)` on the pairs `(x₁, x₂)` with `x₁ ∈ L₁`,
`x₂ ∈ L₂` and `x₁ + x₂ ∈ L₃`. -/
def maslovForm (B : LinearMap.BilinForm ℝ V) (L₁ L₂ L₃ : Submodule ℝ V) :
    QuadraticForm ℝ (maslovDomain L₁ L₂ L₃) :=
  (LinearMap.BilinMap.toQuadraticMap
    (B.compl₁₂ (LinearMap.snd ℝ V V) (LinearMap.fst ℝ V V + LinearMap.snd ℝ V V))).restrict _

/-- The **Maslov index** `μ(L₁, L₂, L₃)` of three subspaces of a real vector space `V` with a
bilinear form `B`: the signature of the quadratic form `(x₁, x₂) ↦ B x₂ (x₁ + x₂)` on the space
of pairs with `x₁ ∈ L₁`, `x₂ ∈ L₂` and `x₁ + x₂ ∈ L₃`, that is, the largest dimension of a
subspace on which this form is positive definite minus the largest dimension of a subspace on
which it is negative definite.

For a symplectic form `B` and Lagrangian subspaces, the form only depends on `v = x₁ + x₂` and is
the quadratic form of the symmetric bilinear form `⟨v, w⟩ = B x₂ w` on `L₃ ∩ (L₁ + L₂)`, where
`v = x₁ + x₂` with `x₁ ∈ L₁` and `x₂ ∈ L₂`; the Maslov index is the signature of that form.

See more: bcgp-non-semisimple-tqft p.12
Convention: defined for every bilinear form and every three subspaces; the source's form on `L₃ ∩ (L₁ + L₂)` is pulled back to the pairs `(x₁, x₂)` with sum in `L₃`, which does not change the signature; the signature is Mathlib's `sigPos - sigNeg`, zero when the space of pairs has infinite dimension. -/
def maslovIndexB (B : LinearMap.BilinForm ℝ V) (L₁ L₂ L₃ : Submodule ℝ V) : ℤ :=
  (sigPos (maslovForm B L₁ L₂ L₃) : ℤ) - (sigNeg (maslovForm B L₁ L₂ L₃) : ℤ)

end LinearMap.BilinForm
