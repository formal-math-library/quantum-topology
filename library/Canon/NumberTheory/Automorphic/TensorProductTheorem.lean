import Canon.LinearAlgebra.TensorProduct.Restricted
import Canon.RepresentationTheory.Smooth.Admissible
import Mathlib.Topology.Algebra.RestrictedProduct.TopologicalSpace

open Filter
open scoped RestrictedProduct

universe u w w'

namespace Representation

variable {ι : Type*} {G : ι → Type u} [∀ v, Group (G v)] [∀ v, TopologicalSpace (G v)]
  {K : ∀ v, Subgroup (G v)} {V : Type w'} [AddCommGroup V] [Module ℂ V]

/-- A restricted tensor product decomposition `π ≅ ⊗'_v π_v` of a representation `ρ` of the
restricted product `∏'_v G(F_v)` (with respect to the subgroups `K v`). It consists of
representations `σ v` of `G v` on spaces `W v` and vectors `e v`, nonzero and `K v`-fixed
(spherical) for all but finitely many `v`. It also carries a linear isomorphism `equiv` from the
restricted tensor product `⊗'_{e_v} W_v` to `V`, under which `g = (g_v)` acts on a pure tensor
`⊗ x_v` as `⊗ σ v (g_v) x_v`. The field `σ v` is the datum's local factor `π_v` at `v`.
Catalogue: nt-def-local-component-of-automorphic-representation. -/
structure RestrictedTensorDecomposition (ρ : Representation ℂ (Πʳ v, [G v, K v]) V) where
  /-- The space `W_v` of the local factor at `v`. -/
  W : ι → Type w
  /-- The additive group of each `W_v`. -/
  [addCommGroup : ∀ v, AddCommGroup (W v)]
  /-- The complex vector space structure of each `W_v`. -/
  [module : ∀ v, Module ℂ (W v)]
  /-- The local factor `π_v`: a representation of `G v` on `W v`. -/
  σ : ∀ v, Representation ℂ (G v) (W v)
  /-- The distinguished vectors `e_v` of the restricted tensor product. -/
  e : ∀ v, W v
  /-- At all but finitely many `v`, `e_v` is a nonzero `K v`-fixed (spherical) vector. -/
  spherical : ∀ᶠ v in cofinite, e v ≠ 0 ∧ ∀ k ∈ K v, σ v k (e v) = e v
  /-- The isomorphism `⊗'_{e_v} W_v ≃ V`. -/
  equiv : RestrictedTensorProduct ℂ W e ≃ₗ[ℂ] V
  /-- `equiv` intertwines: `ρ(g)(⊗ x_v) = ⊗ σ v (g_v) x_v` on pure tensors. -/
  map_tprod : ∀ (g : Πʳ v, [G v, K v]) (x : RestrictedTensorProduct.Tuple e),
    ρ g (equiv (RestrictedTensorProduct.tprod ℂ e x)) =
      equiv (RestrictedTensorProduct.tprod ℂ e
        ⟨fun v => σ v (g v) (x.1 v), (spherical.and (g.2.and x.2)).mono fun v h => by
          dsimp only
          rw [h.2.2]
          exact h.1.2 _ h.2.1⟩)

attribute [instance] RestrictedTensorDecomposition.addCommGroup
  RestrictedTensorDecomposition.module

/-- `σ` is the local component `π_v` of `π = ρ` at the place `v`. Both `ρ` (a representation of
the restricted product `∏'_v G(F_v)`) and `σ` (a representation of `G v`) are irreducible
admissible, and `σ` is isomorphic to the local factor at `v` of some restricted tensor product
decomposition `π ≅ ⊗'_w π_w` of `ρ` with respect to spherical vectors, the datum's factor spaces
taken in the universe of `V` (so the predicate depends on `σ` only up to isomorphism, whatever the
universe of `σ`'s space). A representation that is not irreducible admissible has no local
components. That the factor at `v` does not depend on the decomposition (so that `π_v` is unique
up to isomorphism) is Flath's theorem, stated separately.
Catalogue: nt-def-local-component-of-automorphic-representation. -/
def IsLocalComponent (ρ : Representation ℂ (Πʳ v, [G v, K v]) V) (v : ι) {E : Type w}
    [AddCommGroup E] [Module ℂ E] (σ : Representation ℂ (G v) E) : Prop :=
  (ρ.IsIrreducible ∧ ρ.IsAdmissible) ∧ (σ.IsIrreducible ∧ σ.IsAdmissible) ∧
    ∃ D : RestrictedTensorDecomposition.{u, w'} ρ, Nonempty ((D.σ v).Equiv σ)

end Representation
