/-
The Maslov index of an ordered triple of Lagrangian subspaces of a symplectic vector space.
-/
import Canon.LinearAlgebra.Lagrangian
import Mathlib.LinearAlgebra.QuadraticForm.Signature
import Mathlib.Data.Real.Basic

/-!
# The Maslov index of three Lagrangian subspaces

Let `ρ` be a symplectic form on a real vector space `V` of finite dimension and let `L₁`, `L₂`,
`L₃` be Lagrangian subspaces of `V`.  On `W = L₃ ∩ (L₁ + L₂)` there is the symmetric bilinear
form `⟨v, w⟩ = ρ(v₂, w)`, where `v = v₁ + v₂` with `v₁` in `L₁` and `v₂` in `L₂`, and the Maslov
index `μ(L₁, L₂, L₃)` is its signature.

## Main definitions

* `LinearMap.BilinForm.IsMaslovIndex ρ L₁ L₂ L₃ μ`: the integer `μ` is the Maslov index of the
  ordered triple `(L₁, L₂, L₃)` of Lagrangian subspaces.
-/

namespace LinearMap.BilinForm

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The integer `μ` is the **Maslov index** `μ(L₁, L₂, L₃)` of the ordered triple of Lagrangian
subspaces `L₁`, `L₂`, `L₃` of the real vector space `V` of finite dimension with the symplectic
form `ρ`: there is a bilinear form `⟨·, ·⟩` on `W = L₃ ∩ (L₁ + L₂)` with

`⟨v, w⟩ = ρ(v₂, w)` whenever `v = v₁ + v₂` with `v₁ ∈ L₁` and `v₂ ∈ L₂`,

and `μ` is its signature: the largest dimension of a subspace of `W` on which the form is
positive definite minus the largest dimension of a subspace on which it is negative definite,
which is the number of positive entries minus the number of negative entries of a
diagonalisation.

See more: bcgp-non-semisimple-tqft p.12
See more: bcgp-non-semisimple-tqft p.12
Convention: a relation between the triple and the integer, which holds for one integer exactly when the form is symplectic (alternating and non-degenerate) and the three subspaces are Lagrangian, and for none otherwise; the sources write `L₋`, `L`, `L₊` for `L₁`, `L₂`, `L₃`. -/
def IsMaslovIndex [FiniteDimensional ℝ V] (ρ : LinearMap.BilinForm ℝ V)
    (L₁ L₂ L₃ : Submodule ℝ V) (μ : ℤ) : Prop :=
  ρ.IsAlt ∧ ρ.Nondegenerate ∧ ρ.IsLagrangianB L₁ ∧ ρ.IsLagrangianB L₂ ∧ ρ.IsLagrangianB L₃ ∧
    ∃ β : LinearMap.BilinForm ℝ ↥(L₃ ⊓ (L₁ ⊔ L₂)),
      (∀ (v w : ↥(L₃ ⊓ (L₁ ⊔ L₂))) (v₁ v₂ : V), v₁ ∈ L₁ → v₂ ∈ L₂ → (v : V) = v₁ + v₂ →
        β v w = ρ v₂ w) ∧
      μ = (sigPos β.toQuadraticMap : ℤ) - (sigNeg β.toQuadraticMap : ℤ)

end LinearMap.BilinForm
