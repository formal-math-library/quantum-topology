/-
Maps of tensor products whose contractions in the second factor are multiples of one map.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Schur's lemma for tensor products

A linear map of tensor products is determined by its contractions with the functionals of the
second factor.  If each of them is a multiple of one injective map, the map is the product of this
map and a map of the second factors.

## Main results

* `FarTopology.ConformalBlocks.eq_of_contract`: contractions separate tensors.
* `FarTopology.ConformalBlocks.exists_eq_map_of_contract`: the factor.
-/

namespace FarTopology.ConformalBlocks

open scoped TensorProduct

variable {K A B X Y : Type*} [Field K] [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
  [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]

/-- The contraction of the second factor with a functional. -/
noncomputable def contract (φ : Y →ₗ[K] K) : B ⊗[K] Y →ₗ[K] B :=
  (TensorProduct.rid K B).toLinearMap ∘ₗ φ.lTensor B

/-- The value on a simple tensor. -/
theorem contract_tmul (φ : Y →ₗ[K] K) (b : B) (y : Y) : contract φ (b ⊗ₜ y) = φ y • b := by
  simp [contract]

/-- **Contractions separate tensors.** -/
theorem eq_of_contract {z w : B ⊗[K] Y} (h : ∀ φ : Y →ₗ[K] K, contract φ z = contract φ w) :
    z = w := by
  let b := Module.Free.chooseBasis K Y
  have key : ∀ (u : B ⊗[K] Y) i,
      TensorProduct.equivFinsuppOfBasisRight b u i = contract (b.coord i) u := by
    intro u i
    induction u with
    | zero => simp
    | tmul x y => simp [contract_tmul]
    | add u v hu hv => simp [hu, hv]
  refine (TensorProduct.equivFinsuppOfBasisRight b).injective (Finsupp.ext fun i => ?_)
  rw [key, key, h]

/-- **The factor of a map of tensor products**: if every contraction is a multiple of the
injective map `I`, the map is the product of `I` and a map of the second factors. -/
theorem exists_eq_map_of_contract [Nontrivial A] (Φ : A ⊗[K] X →ₗ[K] B ⊗[K] Y) {I : A →ₗ[K] B}
    (hI : Function.Injective I)
    (h : ∀ (x : X) (φ : Y →ₗ[K] K), ∃ k : K, ∀ a, contract φ (Φ (a ⊗ₜ x)) = k • I a) :
    ∃ J : X →ₗ[K] Y, Φ = TensorProduct.map I J := by
  obtain ⟨a₀, ha₀⟩ := exists_ne (0 : A)
  obtain ⟨ψ, hψ⟩ : ∃ ψ : B →ₗ[K] K, ψ (I a₀) = 1 := by
    obtain ⟨ψ, hψ⟩ := LinearMap.exists_leftInverse_of_injective
      (LinearMap.toSpanSingleton K B (I a₀)) (LinearMap.ker_eq_bot.2
        (smul_left_injective K ((map_ne_zero_iff I hI).2 ha₀)))
    exact ⟨ψ, by simpa using LinearMap.congr_fun hψ 1⟩
  let J : X →ₗ[K] Y := (TensorProduct.lid K Y).toLinearMap ∘ₗ ψ.rTensor Y ∘ₗ
    Φ ∘ₗ TensorProduct.mk K A X a₀
  have swap : ∀ (φ : Y →ₗ[K] K) (w : B ⊗[K] Y),
      φ (TensorProduct.lid K Y (ψ.rTensor Y w)) = ψ (contract φ w) := by
    intro φ w
    induction w with
    | zero => simp
    | tmul b y => simp [contract_tmul, mul_comm]
    | add u v hu hv => simp only [map_add, hu, hv]
  refine ⟨J, TensorProduct.ext' fun a x => eq_of_contract fun φ => ?_⟩
  obtain ⟨k, hk⟩ := h x φ
  rw [hk, TensorProduct.map_tmul, contract_tmul]
  refine congrArg (· • I a) ?_
  show k = φ (TensorProduct.lid K Y (ψ.rTensor Y (Φ (a₀ ⊗ₜ x))))
  rw [swap, hk, map_smul, hψ, smul_eq_mul, mul_one]

end FarTopology.ConformalBlocks
