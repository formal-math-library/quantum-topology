/-
Bases of a quantum group from bases of its negative and positive parts.
-/
import Canon.QuantumGroup.Triangular
import Canon.Lemmas.QuantumGroup.CartanIndependent
import Canon.Lemmas.QuantumGroup.TriangularDecomposition
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Bases of `U_q(𝔤)` from bases of `U⁻` and `U⁺`

By the triangular decomposition `U⁻ ⊗ U⁰ ⊗ U⁺ ≃ U_q(𝔤)` and the linear independence of the
group-like generators, a basis `(x_n)` of the negative part and a basis `(y_m)` of the positive
part give the basis `x_n K_μ y_m` of `U_q(𝔤)` (`Uq.exists_basis_mul_K_mul`).
-/

namespace QuantumGroup

namespace Uq

open TensorProduct

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ]
variable (k : Type*) [Field k] (q : kˣ) {C : CartanDatum I} (R : LatticeDatum C Λ)

/-- The group-like generators `K μ` form a basis of the Cartan part `U⁰`. -/
theorem exists_basis_adjoin_K :
    ∃ b : Module.Basis Λ k (Algebra.adjoin k (Set.range (K k q R))),
      ∀ μ, (b μ : Uq k q R) = K k q R μ := by
  let v : Λ → Algebra.adjoin k (Set.range (K k q R)) := fun μ =>
    ⟨K k q R μ, Algebra.subset_adjoin ⟨μ, rfl⟩⟩
  have hli : LinearIndependent k v := by
    refine LinearIndependent.of_comp (Algebra.adjoin k (Set.range (K k q R))).val.toLinearMap ?_
    exact linearIndependent_K k q R
  have hspan : ⊤ ≤ Submodule.span k (Set.range v) := by
    rintro ⟨x, hx⟩ -
    have h1 : x ∈ Submodule.span k (Set.range (K k q R)) := by
      have h2 : (Submonoid.closure (Set.range (K k q R)) : Set (Uq k q R)) ⊆
          Set.range (K k q R) := by
        have h3 : Submonoid.closure (Set.range (K k q R)) ≤
            { carrier := Set.range (K k q R)
              mul_mem' := by
                rintro _ _ ⟨μ, rfl⟩ ⟨ν, rfl⟩
                exact ⟨μ + ν, (K_mul_K μ ν).symm⟩
              one_mem' := ⟨0, K_zero⟩ } :=
          Submonoid.closure_le.mpr fun _ h => h
        exact h3
      have h4 : x ∈ Submodule.span k
          (Submonoid.closure (Set.range (K k q R)) : Set (Uq k q R)) := by
        rw [← Algebra.adjoin_eq_span]
        exact hx
      exact Submodule.span_mono h2 h4
    have h5 : Submodule.span k (Set.range (K k q R)) ≤
        (Submodule.span k (Set.range v)).map
          (Algebra.adjoin k (Set.range (K k q R))).val.toLinearMap := by
      rw [Submodule.span_le]
      rintro _ ⟨μ, rfl⟩
      exact ⟨v μ, Submodule.subset_span ⟨μ, rfl⟩, rfl⟩
    obtain ⟨y, hy, hyx⟩ := h5 h1
    have h6 : y = ⟨x, hx⟩ := Subtype.ext hyx
    rw [← h6]
    exact hy
  exact ⟨Module.Basis.mk hli hspan, fun μ => by rw [Module.Basis.mk_apply]⟩

/-- **A basis of `U_q(𝔤)` from bases of `U⁻` and `U⁺`.**  If `(x_n)` is a basis of the
negative part and `(y_m)` a basis of the positive part, the products `x_n K_μ y_m` form a basis
of `U_q(𝔤)`. -/
theorem exists_basis_mul_K_mul {ι κ : Type*} (bF : Module.Basis ι k (negPart k q R))
    (bE : Module.Basis κ k (posPart k q R)) :
    ∃ b : Module.Basis (ι × Λ × κ) k (Uq k q R),
      ∀ (n : ι) (μ : Λ) (m : κ),
        b (n, μ, m) = (bF n : Uq k q R) * K k q R μ * (bE m : Uq k q R) := by
  obtain ⟨φ, hφ⟩ := exists_triangular_equiv k q R
  obtain ⟨bK, hbK⟩ := exists_basis_adjoin_K k q R
  let bF' : Module.Basis ι k (Algebra.adjoin k (Set.range (F k q R))) := bF
  let bE' : Module.Basis κ k (Algebra.adjoin k (Set.range (E k q R))) := bE
  refine ⟨(((bF'.tensorProduct bK).tensorProduct bE').map φ).reindex
    (Equiv.prodAssoc ι Λ κ), fun n μ m => ?_⟩
  rw [Module.Basis.reindex_apply, Equiv.prodAssoc_symm_apply, Module.Basis.map_apply,
    Module.Basis.tensorProduct_apply, Module.Basis.tensorProduct_apply, hφ, hbK]
  rfl

end Uq

end QuantumGroup
