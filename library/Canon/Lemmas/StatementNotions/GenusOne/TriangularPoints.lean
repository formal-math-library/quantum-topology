/-
Triangular points of a classical group.
-/
import Canon.Lemmas.ShortProofs.GoodLocus.ClassicalFiniteType

/-!
# Triangular points of a classical group

The functions on the connected reductive group of a root datum are the matrix coefficients of the
representations of its enveloping algebra with weights in the lattice.

## Main definitions

* `StatementNotions.GenusOne.IsWeightTorus`: the torus of the weights.
* `StatementNotions.GenusOne.IsTriangular`: points that move the weights in one direction only.
-/

open AffineGroup ChainFactorization QuantumGroup ReductiveDatum.envelopingAlgebra
open ShortProofs.GoodLocus

namespace StatementNotions.GenusOne

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {G : ReductiveDatum I Λ} {S : Type*} [CommRing S] [Algebra ℂ S]

variable (G) in
/-- The torus of the weights, as a subgroup of the group. -/
def IsWeightTorus (φ₀ : ClassicalFunctions G →ₐc[ℂ] AddMonoidAlgebra ℂ Λ) : Prop :=
  ∀ M (hM : isGroupRep G M) (ψ : Module.Dual ℂ M.V) (x : Λ), ∀ v ∈ weightSpace G ℂ M.ρ x,
    φ₀ (coeffAt hM ψ v) = AddMonoidAlgebra.single x (ψ v)

/-- A point of the group is **triangular** with diagonal `t`: it moves the weights by members of `N`
only, and it multiplies the part that keeps the weight `x` by `t x`. -/
def IsTriangular (N : AddSubmonoid Λ) (t : Λ → S) (u : Points ℂ (ClassicalFunctions G) S) : Prop :=
  ∀ M (hM : isGroupRep G M) (x y : Λ), ∀ v ∈ weightSpace G ℂ M.ρ x, ∀ ψ : Module.Dual ℂ M.V,
    (∀ z ≠ y, ∀ w ∈ weightSpace G ℂ M.ρ z, ψ w = 0) →
    (x = y → u.hom (coeffAt hM ψ v) = ψ v • t x) ∧ (y - x ∉ N → u.hom (coeffAt hM ψ v) = 0)

end StatementNotions.GenusOne
