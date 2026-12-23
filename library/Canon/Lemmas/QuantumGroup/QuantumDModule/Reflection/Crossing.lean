import Canon.Lemmas.FurtherTheory.QuantumDModule.EllipticBasis
import Canon.Lemmas.QuantumGroup.QuantumDModule.Reflection.Ladder

/-!
# Entries of two matrices with the cross relation

The cross relation of two matrices moves the entries of the first to the left of those of the
second, so the algebra that both generate is the product of those that each generates.

## Main results

* `QuantumGroup.range_entries_mul_le`: the entries of the second matrix times those of the first.
* `QuantumGroup.adjoin_union_le_mul`: the algebra that both generate.
-/

open TensorProduct Hopf Hopf.RibbonCompletion FurtherTheory

noncomputable section

namespace QuantumGroup

variable {k U : Type*} [Field k] [Ring U] [HopfAlgebra k U] (𝓡 : RibbonCompletion k U)
  {X : Type*} [Ring X] [Algebra k X]

/-- **The cross relation** puts the entries of the first matrix on the left. -/
theorem range_entries_mul_le {V W : Hopf.FDRep k U} (hV : 𝓡.category V) (hW : 𝓡.category W)
    {α : Module.End k W.V ⊗[k] X} {β : Module.End k V.V ⊗[k] X}
    (h : (𝓡.rMatrixSwap V W hV hW).val ⊗ₜ[k] (1 : X) * firstLeg k V.V W.V X β *
        (𝓡.rMatrix V W hV hW).val ⊗ₜ[k] 1 * secondLeg k V.V W.V X α =
      secondLeg k V.V W.V X α * (𝓡.rMatrixSwap V W hV hW).val ⊗ₜ[k] 1 *
        firstLeg k V.V W.V X β * ((𝓡.rMatrixSwap V W hV hW)⁻¹).val ⊗ₜ[k] 1) :
    LinearMap.range (entries β) * LinearMap.range (entries α) ≤
      LinearMap.range (entries α) * LinearMap.range (entries β) := by
  refine Submodule.mul_le.2 ?_
  rintro _ ⟨ω, rfl⟩ _ ⟨ψ, rfl⟩
  obtain ⟨G, hG⟩ := exists_form_tensor 𝓡 V W hV hW (ω ⊗ₜ[k] ψ)
  have h₀ := mul'_entries (ω ⊗ₜ[k] ψ) hG β α
  rw [TensorProduct.map_tmul, LinearMap.mul'_apply] at h₀
  rw [h₀]
  -- multiply by `R₂₁` and its inverse on the left
  have e : ∀ (T : Module.End k (V.V ⊗[k] W.V)) (z : Module.End k (V.V ⊗[k] W.V) ⊗[k] X),
      entry _ G (T ⊗ₜ[k] 1 * z) = entry _ (G ∘ₗ LinearMap.mulLeft k T) z := fun T z => by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add p q hp hq => simp only [mul_add, map_add, hp, hq]
    | tmul f x => rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]; rfl
  have h₁ := e ((𝓡.rMatrixSwap V W hV hW)⁻¹).val ((𝓡.rMatrixSwap V W hV hW).val ⊗ₜ[k] 1 *
    (firstLeg k V.V W.V X β * (𝓡.rMatrix V W hV hW).val ⊗ₜ[k] 1 * secondLeg k V.V W.V X α))
  rw [← mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, Units.inv_mul, one_mul,
    ← Algebra.TensorProduct.one_def, one_mul, ← mul_assoc, ← mul_assoc, h] at h₁
  rw [h₁]
  exact entry_mem_of_mul (fun ψ ω => Submodule.mul_mem_mul
    (LinearMap.mem_range_self (entries α) ψ) (LinearMap.mem_range_self (entries β) ω)) _ _ _

/-- **The algebra that two subspaces generate**, when the elements of the first can be put on the
left. -/
theorem adjoin_union_le_mul {A B : Submodule k X} (h : B * A ≤ A * B) :
    Subalgebra.toSubmodule (Algebra.adjoin k (A ∪ B : Set X)) ≤
      Subalgebra.toSubmodule (Algebra.adjoin k (A : Set X)) *
        Subalgebra.toSubmodule (Algebra.adjoin k (B : Set X)) := by
  set A' := Algebra.adjoin k (A : Set X)
  set B' := Algebra.adjoin k (B : Set X)
  have hA : A ≤ Subalgebra.toSubmodule A' := Algebra.subset_adjoin
  have hB : B ≤ Subalgebra.toSubmodule B' := Algebra.subset_adjoin
  have hAA : Subalgebra.toSubmodule A' * Subalgebra.toSubmodule A' = Subalgebra.toSubmodule A' :=
    A'.isIdempotentElem_toSubmodule
  have hBB : Subalgebra.toSubmodule B' * Subalgebra.toSubmodule B' = Subalgebra.toSubmodule B' :=
    B'.isIdempotentElem_toSubmodule
  -- an element of `B` passes all of `A'`
  have key : ∀ x ∈ A', ∀ s ∈ B, s * x ∈ Subalgebra.toSubmodule A' * B := fun x hx => by
    induction hx using Algebra.adjoin_induction with
    | mem x hx => exact fun s hs => mul_le_mul' hA le_rfl (h (Submodule.mul_mem_mul hs hx))
    | algebraMap r =>
      intro s hs
      rw [← Algebra.commutes]
      exact Submodule.mul_mem_mul (A'.algebraMap_mem r) hs
    | add x y _ _ hx hy =>
      intro s hs
      rw [mul_add]
      exact add_mem (hx s hs) (hy s hs)
    | mul x y _ _ hx hy =>
      intro s hs
      rw [← mul_assoc]
      have e : ∀ z ∈ Subalgebra.toSubmodule A' * B, z * y ∈ Subalgebra.toSubmodule A' * B :=
        fun z hz => by
          induction hz using Submodule.mul_induction_on' with
          | mem_mul_mem a ha b hb =>
            rw [mul_assoc, ← hAA, mul_assoc]
            exact Submodule.mul_mem_mul ha (hy b hb)
          | add a _ b _ ha hb =>
            rw [add_mul]
            exact add_mem ha hb
      exact e _ (hx s hs)
  refine adjoin_le_of_mul_mem ?_ fun s hs n hn => ?_
  · rw [← one_mul (1 : X)]
    exact Submodule.mul_mem_mul (one_mem A') (one_mem B')
  · induction hn using Submodule.mul_induction_on' with
    | mem_mul_mem a ha b hb =>
      rw [← mul_assoc]
      rcases hs with hs | hs
      · exact Submodule.mul_mem_mul (mul_mem (S := Subalgebra k X) (hA hs) ha) hb
      · rw [← hBB, ← mul_assoc]
        exact Submodule.mul_mem_mul (mul_le_mul' le_rfl hB (key a ha s hs)) hb
    | add a _ b _ ha hb =>
      rw [mul_add]
      exact add_mem ha hb

end QuantumGroup

end
