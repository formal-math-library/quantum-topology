/-
Base changes of lattice modules of the restricted quantum group.
-/
import Canon.QuantumGroup.RestrictedBraiding
import Canon.Lemmas.QuantumGroup.RestrictedBaseChange
import Mathlib.Algebra.Polynomial.Laurent

/-!
# Base changes of lattice modules

Let `k` be a field of characteristic zero and `s` a unit of `k`.  A module of the restricted
quantum group at `q = s ^ D` over `k` is a *base change of a lattice module* when it comes, by
the evaluation `T ↦ s`, from a module of type 1 of the restricted quantum group over the ring
`ℚ[T, T⁻¹]` of Laurent polynomials, at the parameter `T ^ D`, on a free module of finite rank.

* `QuantumGroup.RestrictedUq.laurentT`: the variable `T`, a unit of `ℚ[T, T⁻¹]`.
* `QuantumGroup.RestrictedUq.laurentEvalAt s`: the evaluation `ℚ[T, T⁻¹] → k`, `T ↦ s`.
* `QuantumGroup.RestrictedUq.IsLatticeBaseChange C s ρ`: the module `ρ` is a base change of a
  lattice module.
-/

namespace QuantumGroup.RestrictedUq

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I) {k : Type*} [Field k]
  [Algebra ℚ k] (s : kˣ)

/-- The variable `T` of the ring `ℚ[T, T⁻¹]` of Laurent polynomials, as a unit. -/
noncomputable def laurentT : (LaurentPolynomial ℚ)ˣ :=
  (LaurentPolynomial.isUnit_T (R := ℚ) 1).unit

/-- The evaluation `ℚ[T, T⁻¹] → k`, `T ↦ s`. -/
noncomputable def laurentEvalAt : LaurentPolynomial ℚ →+* k :=
  LaurentPolynomial.eval₂ (algebraMap ℚ k) s

variable {U : Type*} [AddCommGroup U] [Module k U]

/-- The module `ρ` of the restricted quantum group at `q = s ^ D` is a base change of a lattice
module: there are a module `ρ₀` of type 1 of the restricted quantum group over `ℚ[T, T⁻¹]` at
`T ^ D`, on the coordinate vectors of length `n`, and a basis `b` of `ρ` in which every `1 ⊗ u`,
`u` in Lusztig's integral form, has the matrix that is the image under `T ↦ s` of its matrix
on `ρ₀`. -/
def IsLatticeBaseChange
    (ρ : RestrictedUq (RootDatum.rootLattice C) k (s ^ C.index) →ₐ[k] Module.End k U) : Prop :=
  ∃ (n : ℕ) (ρ₀ : RestrictedUq (RootDatum.rootLattice C) (LaurentPolynomial ℚ)
        (laurentT ^ C.index) →ₐ[LaurentPolynomial ℚ]
      Module.End (LaurentPolynomial ℚ) (Fin n → LaurentPolynomial ℚ))
    (b : Module.Basis (Fin n) k U),
    IsTypeOne ρ₀ ∧ ∀ u : Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C),
      LinearMap.toMatrixAlgEquiv b (ρ (ofLusztigForm _ k (s ^ C.index) u)) =
        (LinearMap.toMatrixAlgEquiv (Pi.basisFun (LaurentPolynomial ℚ) (Fin n))
          (ρ₀ (ofLusztigForm _ (LaurentPolynomial ℚ) (laurentT ^ C.index) u))).map
          (laurentEvalAt s)

end QuantumGroup.RestrictedUq
