import Canon.Lemmas.StatementNotions.CommutingPairs.LieForms
import Mathlib.Algebra.Algebra.Subalgebra.Centralizer

/-!
# The differential of the forms on a flag variety

The forms on a flag variety with values in functions on commuting pairs have an odd derivation with
the values of a differential.  Its top coefficients are sums of derivatives of functions.

## Main results

* `StatementNotions.CommutingPairs.exists_isDifferential`
-/

open TensorProduct
open CliffordAlgebra (contractLeft)
open OblomkovRozansky.ExteriorDerivation

noncomputable section

namespace StatementNotions.CommutingPairs

section Forms

variable {K Q : Type*} [Field K] [CommRing Q] [Algebra K Q] {n : ℕ}

/-- A twisted Leibniz rule holds for all forms if it holds for pure tensors. -/
theorem map_mul_of_tmul {D : Module.End K (Forms K Q n)} {ε : Forms K Q n →ₐ[K] Forms K Q n}
    (h : ∀ x a y b, D ((x ⊗ₜ a) * (y ⊗ₜ b)) = D (x ⊗ₜ a) * (y ⊗ₜ b) + ε (x ⊗ₜ a) * D (y ⊗ₜ b))
    (u v : Forms K Q n) : D (u * v) = D u * v + ε u * D v := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | add u u' hu hu' => simp only [add_mul, map_add, hu, hu']; abel
  | tmul x a =>
    induction v using TensorProduct.induction_on with
    | zero => simp
    | add v v' hv hv' => simp only [mul_add, map_add, hv, hv']; abel
    | tmul y b => exact h x a y b

/-- The contraction of a form with the coordinate of an odd variable. -/
def contract (q : Fin 3 × Fin n) : Module.End K (Forms K Q n) :=
  (contractLeft (Q := 0) (LinearMap.proj q)).rTensor Q

theorem contract_mul (q : Fin 3 × Fin n) (u v : Forms K Q n) :
    contract q (u * v) = contract q u * v + parity K Q n u * contract q v :=
  map_mul_of_tmul (fun x a y b ↦ by
    simp only [contract, parity, Algebra.TensorProduct.tmul_mul_tmul, LinearMap.rTensor_tmul,
      Algebra.TensorProduct.map_tmul, AlgHom.id_apply, ← add_tmul, contractLeft_mul]) u v

theorem contract_oddVar (q : Fin 3 × Fin n) (p : Fin 3) (i : Fin n) :
    contract q (oddVar K Q p i) = if q = (p, i) then 1 else 0 := by
  refine (congrArg (· ⊗ₜ[K] (1 : Q)) (CliffordAlgebra.contractLeft_ι _ _ _)).trans ?_
  rw [LinearMap.proj_apply, Pi.single_apply]
  split_ifs <;> simp [Algebra.TensorProduct.one_def]

theorem contract_coeff (q : Fin 3 × Fin n) (x : Q) : contract q (1 ⊗ₜ[K] x) = 0 := by
  simp [contract, CliffordAlgebra.contractLeft_one]

theorem lTensor_mul (d : Derivation K Q Q) (u v : Forms K Q n) :
    (d : Q →ₗ[K] Q).lTensor _ (u * v) =
      (d : Q →ₗ[K] Q).lTensor _ u * v + u * (d : Q →ₗ[K] Q).lTensor _ v :=
  map_mul_of_tmul (ε := AlgHom.id K _) (fun x a y b ↦ by
    simp [← tmul_add, add_comm, mul_comm]) u v

/-- An odd derivation with given values on the coefficients and on the odd variables.  The top
coefficients of its values are sums of derivatives. -/
theorem exists_oddDerivation (d : Fin n → Derivation K Q Q) {W : Fin 3 × Fin n → Forms K Q n}
    (hW : ∀ q u, W q * u = u * W q) (hW' : ∀ q, parity K Q n (W q) = W q)
    (h0 : ∀ q, contract q (W q) = 0) :
    ∃ D : Forms K Q n →ₗ[K] Forms K Q n, (∀ u v, D (u * v) = D u * v + parity K Q n u * D v) ∧
      (∀ x, D (1 ⊗ₜ x) = ∑ i, oddVar K Q 0 i * 1 ⊗ₜ d i x) ∧ (∀ q, D (oddVar K Q q.1 q.2) = W q) ∧
      ∀ τ : ExteriorAlgebra K (Fin 3 × Fin n → K) →ₗ[K] K,
        (∀ p u, τ (contractLeft (Q := 0) (LinearMap.proj p) u) = 0) → ∀ u,
          TensorProduct.lid K Q (τ.rTensor Q (D u)) ∈ ⨆ i, LinearMap.range (d i : Q →ₗ[K] Q) := by
  refine ⟨∑ i, LinearMap.mulLeft K (oddVar K Q 0 i) ∘ₗ (d i : Q →ₗ[K] Q).lTensor _ +
    ∑ q, LinearMap.mulLeft K (W q) ∘ₗ contract q, fun u v ↦ ?_, fun x ↦ ?_, fun q ↦ ?_,
      fun τ hτ u ↦ ?_⟩
  · simp only [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.comp_apply,
      LinearMap.mulLeft_apply, lTensor_mul, contract_mul, mul_add, add_mul, Finset.sum_add_distrib,
      Finset.sum_mul, Finset.mul_sum, ← mul_assoc, hW _ (parity K Q n u), oddVar_mul 0 _ u]
    abel
  · simp [contract_coeff]
  · have h1 (i) : (d i : Q →ₗ[K] Q).lTensor _ (oddVar K Q q.1 q.2) = 0 := by simp [oddVar]
    simp [contract_oddVar, h1]
  · rw [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.sum_apply, map_add, map_add, map_sum,
      map_sum, map_sum, map_sum]
    refine add_mem (sum_mem fun i _ ↦ Submodule.mem_iSup_of_mem i ⟨TensorProduct.lid K Q
      ((τ ∘ₗ LinearMap.mulLeft K (ExteriorAlgebra.ι K (Pi.single (0, i) 1))).rTensor Q u), ?_⟩)
        (sum_mem fun q _ ↦ ?_)
    · induction u using TensorProduct.induction_on with
      | zero => simp
      | add u u' hu hu' => simp only [map_add, hu, hu']
      | tmul x a => simp [oddVar]
    · have h1 (u) : τ.rTensor Q (contract q u) = 0 := by
        rw [contract, ← LinearMap.rTensor_comp_apply, show τ ∘ₗ contractLeft (Q := 0)
          (LinearMap.proj q) = 0 from LinearMap.ext (hτ q), LinearMap.rTensor_zero]
        rfl
      have h2 := contract_mul q (W q) u
      rw [h0, hW', zero_mul, zero_add] at h2
      rw [LinearMap.comp_apply, LinearMap.mulLeft_apply, ← h2, h1, map_zero]
      exact zero_mem _

end Forms

variable {K L Q : Type*} [Field K] [LieRing L] [LieAlgebra K L] [CommRing Q] [Algebra K Q] {n : ℕ}

/-- **The differential** of the forms on a flag variety.  Its top coefficients are sums of
derivatives of functions. -/
theorem exists_isDifferential (T : TriangularBasis K L n) (d : Fin n → Derivation K Q Q)
    (a b : Q ⊗[K] L) {τ : ExteriorAlgebra K (Fin 3 × Fin n → K) →ₗ[K] K}
    (hτ : ∀ p u, τ (contractLeft (Q := 0) (LinearMap.proj p) u) = 0) :
    ∃ D, IsDifferential T d a b D ∧ ∀ u, TensorProduct.lid K Q (τ.rTensor Q (D u)) ∈
      ⨆ i, LinearMap.range (d i : Q →ₗ[K] Q) := by
  let S : Subalgebra K (Forms K Q n) :=
    Subalgebra.center K _ ⊓ AlgHom.equalizer (parity K Q n) (AlgHom.id K _)
  have h1 (x : Q) : 1 ⊗ₜ x ∈ S := by
    refine ⟨Subalgebra.mem_center_iff.2 fun u ↦ ?_, by simp [parity]⟩
    induction u using TensorProduct.induction_on with
    | zero => simp
    | add u u' hu hu' => rw [add_mul, mul_add, hu, hu']
    | tmul y a => simp [mul_comm]
  have h2 (p i p' j) : oddVar K Q p i * oddVar K Q p' j ∈ S := by
    refine ⟨Subalgebra.mem_center_iff.2 fun u ↦ ?_, by simp [parity_oddVar]⟩
    induction u using TensorProduct.induction_on with
    | zero => simp
    | add u u' hu hu' => rw [add_mul, mul_add, hu, hu']
    | tmul y a => simp [oddVar, (commute_ι_mul_ι _ _ y).eq]
  let W (q : Fin 3 × Fin n) : Forms K Q n :=
    ![fun k ↦ -((2 : K)⁻¹ • ∑ i, ∑ j, T.c i j k • (oddVar K Q 0 i * oddVar K Q 0 j)),
      fun i ↦ 1 ⊗ₜ value (T.ξ i) b -
        ∑ g, ∑ j, T.ξ i ⁅T.f g, T.e j⁆ • (oddVar K Q 0 g * oddVar K Q 1 j),
      fun i ↦ 1 ⊗ₜ value (T.ξ i) a -
        ∑ g, ∑ j, T.ξ i ⁅T.f g, T.e j⁆ • (oddVar K Q 0 g * oddVar K Q 2 j)] q.1 q.2
  have hW (q) : W q ∈ S := by
    obtain ⟨p, i⟩ := q
    fin_cases p
    · exact neg_mem (S.smul_mem (sum_mem fun i _ ↦ sum_mem fun j _ ↦ S.smul_mem (h2 _ _ _ _) _) _)
    · exact sub_mem (h1 _) (sum_mem fun i _ ↦ sum_mem fun j _ ↦ S.smul_mem (h2 _ _ _ _) _)
    · exact sub_mem (h1 _) (sum_mem fun i _ ↦ sum_mem fun j _ ↦ S.smul_mem (h2 _ _ _ _) _)
  obtain ⟨D, hD, hD1, hD2, hD3⟩ := exists_oddDerivation d (W := W)
    (fun q u ↦ (Subalgebra.mem_center_iff.1 (hW q).1 u).symm) (fun q ↦ (hW q).2) fun q ↦ by
      obtain ⟨p, i⟩ := q
      fin_cases p
      · simp [W, contract_mul, contract_oddVar, T.c_left, T.c_right, Finset.sum_add_distrib]
      · simp [W, contract_mul, contract_oddVar, contract_coeff, T.ξ_lie_f_e]
      · simp [W, contract_mul, contract_oddVar, contract_coeff, T.ξ_lie_f_e]
  exact ⟨D, ⟨hD, hD1, fun k ↦ hD2 (0, k), fun i ↦ hD2 (1, i), fun i ↦ hD2 (2, i)⟩, hD3 τ hτ⟩

end StatementNotions.CommutingPairs
