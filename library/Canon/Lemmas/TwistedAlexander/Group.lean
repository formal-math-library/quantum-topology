/-
Twisted Alexander modules and polynomials of a group.
-/
import Canon.TwistedAlexander.Basic

/-!
# Twisted Alexander polynomials of a group

Let `π` be a group, `φ : π → ℤ` a homomorphism, `R` a commutative ring and `α : π → Aut_R(V)` a
representation of `π` on an `R`-module `V`.  The group `π` acts on `V[t^{±1}] = R[t^{±1}] ⊗_R V`
through `TwistedAlexanderB.coefficientRep φ α`, and the homology `H_i(π; V[t^{±1}])` of the group
is a module over `R[t^{±1}]`.

* `TwistedAlexanderB.groupModule φ α i`: the module `H_i(π; V[t^{±1}])`.
* `TwistedAlexanderB.IsGroupPolynomial φ α i Δ`: `Δ` is an order of that module.

These are the twisted Alexander modules and polynomials of the space `K(π, 1)`.  For a pointed
space `N` and `π = π₁(N)` they are the twisted Alexander modules and polynomials of `N`
(`TwistedAlexanderB.module`, `IsTwistedAlexanderPolynomial`) in the degrees `0` and `1` when `N`
is path connected, and in every degree when the universal cover of `N` is contractible; the
files that compute with groups are stated for them.
-/

open scoped LaurentPolynomial TensorProduct

namespace TwistedAlexanderB

/-- The action of `α ⊗ φ` on a pure tensor: `g • (p ⊗ v) = t^{φ(g)} p ⊗ α(g) v`. -/
theorem coefficientRep_apply_tmul {π R V : Type} [Group π] [CommRing R] [AddCommGroup V]
    [Module R V] (φ : π →* Multiplicative ℤ) (α : Representation R π V) (g : π) (p : R[T;T⁻¹])
    (v : V) :
    coefficientRep φ α g (p ⊗ₜ[R] v) = (LaurentPolynomial.T (φ g).toAdd * p) ⊗ₜ[R] α g v := by
  change (LaurentPolynomial.T (φ g).toAdd : R[T;T⁻¹]) • (α g).baseChange R[T;T⁻¹] (p ⊗ₜ[R] v) = _
  rw [LinearMap.baseChange_tmul, TensorProduct.smul_tmul', smul_eq_mul]

/-- The homology `H_i(π; V[t^{±1}])` of the group `π` with coefficients in the representation
`α ⊗ φ` on `V[t^{±1}] = R[t^{±1}] ⊗_R V`, a module over `R[t^{±1}]`. -/
noncomputable def groupModule {π R V : Type} [Group π] [CommRing R] [AddCommGroup V] [Module R V]
    (φ : π →* Multiplicative ℤ) (α : Representation R π V) (i : ℕ) : ModuleCat R[T;T⁻¹] :=
  groupHomology (Rep.of (coefficientRep φ α)) i

/-- The Laurent polynomial `Δ` is an order of the `R[t^{±1}]`-module `H_i(π; V[t^{±1}])`, the
`i`-th homology of the group `π` with coefficients in the representation `α ⊗ φ`. -/
def IsGroupPolynomial {π R V : Type} [Group π] [CommRing R] [AddCommGroup V] [Module R V]
    (φ : π →* Multiplicative ℤ) (α : Representation R π V) (i : ℕ) (Δ : R[T;T⁻¹]) : Prop :=
  Module.IsOrderB R[T;T⁻¹] (groupModule φ α i) Δ

section Space

variable {N : Type} [TopologicalSpace N] {x₀ : N} {R V : Type} [CommRing R] [AddCommGroup V]
  [Module R V]

/-- The Laurent polynomial `Δ` is an order of the `R[t^{±1}]`-module
`TwistedAlexanderB.module φ α i`, the `i`-th homology of the space `N` with coefficients in the
representation `α ⊗ φ`: a twisted Alexander polynomial of `(N, φ, α)`, under the name that goes with
`TwistedAlexanderB.IsGroupPolynomial`. -/
def IsModuleOrder (φ : FundamentalGroup N x₀ →* Multiplicative ℤ)
    (α : Representation R (FundamentalGroup N x₀) V) (i : ℕ) (Δ : R[T;T⁻¹]) : Prop :=
  IsTwistedAlexanderPolynomial φ α i Δ

end Space

end TwistedAlexanderB
