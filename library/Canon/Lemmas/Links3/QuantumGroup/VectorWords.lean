/-
The tensor powers of the vector comodule of `O_q(SL_n)` in coordinates.
-/
import Canon.BraidRep.Basic
import Canon.Lemmas.Links3.QuantumGroup.VectorRMatrix
import Canon.Lemmas.QuantumMatrix.Det
import Canon.Lemmas.QuantumMatrix.Transpose

/-!
# Words in the tensor powers of the vector comodule

The standard basis of the tensor power `V^{⊗m}` of the vector comodule `V` of `O_q(SL_n)` is indexed
by the words of length `m` in the letters `0, …, n - 1`.

* `Published3.VectorRMatrix.pureTensor q m v`: the tensor `v 0 ⊗ ⋯ ⊗ v (m - 1)`.
* `Published3.VectorRMatrix.word q m I`: the basis vector `e_(I 0) ⊗ ⋯ ⊗ e_(I (m - 1))`.
* `Published3.VectorRMatrix.coact_word`: the coaction on the basis.
* `Published3.VectorRMatrix.coact_sum_word`: the sum `∑ σ, (-q)⁻¹ ^ ℓ(σ) e_σ` is invariant.
-/

namespace Published3.VectorRMatrix

universe u

open scoped TensorProduct

open CategoryTheory MonoidalCategory BraidRep QuantumGroup

variable {k : Type u} [Field k] (q : kˣ) {n : ℕ}

/-- The tensor `v 0 ⊗ ⋯ ⊗ v (m - 1)` of vectors in the `m`-th tensor power of the vector comodule of
`O_q(SL_n)`. -/
noncomputable def pureTensor : (m : ℕ) → (Fin m → Fin n → k) →
    (tensorPow (OqSL.vectorComodule q n) m : FDComod k (OqSL k q n).1)
  | 0, _ => (1 : k)
  | m + 1, v => v 0 ⊗ₜ[k] pureTensor m fun a => v a.succ

/-- The basis vector `e_(I 0) ⊗ ⋯ ⊗ e_(I (m - 1))` of the `m`-th tensor power of the vector comodule
of `O_q(SL_n)`. -/
noncomputable def word (m : ℕ) (I : Fin m → Fin n) :
    (tensorPow (OqSL.vectorComodule q n) m : FDComod k (OqSL k q n).1) :=
  pureTensor q m fun a => Pi.single (I a) 1

/-- The coaction on the basis of a tensor power. -/
theorem coact_word : ∀ (m : ℕ) (J : Fin m → Fin n),
    (tensorPow (OqSL.vectorComodule q n) m).coact (word q m J) =
      ∑ I : Fin m → Fin n, word q m I ⊗ₜ[k]
        ((List.ofFn fun a => OqSL.x (I a) (J a)).prod : (OqSL k q n).1)
  | 0, J => by
    rw [Fintype.sum_unique]
    rfl
  | m + 1, J => by
    have ih := coact_word m fun a => J a.succ
    have h : (tensorPow (OqSL.vectorComodule q n) (m + 1)).coact (word q (m + 1) J) =
        FDComod.mulTensor k _ _ _ ((OqSL.vectorComodule q n).coact (Pi.single (J 0) (1 : k)) ⊗ₜ[k]
          (tensorPow (OqSL.vectorComodule q n) m).coact (word q m fun a => J a.succ)) := rfl
    rw [h, ih, ← (Fin.consEquiv fun _ => Fin n).sum_comp, Fintype.sum_prod_type]
    simp only [OqSL.vectorCoact_single, TensorProduct.sum_tmul, TensorProduct.tmul_sum, map_sum,
      FDComod.mulTensor_tmul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun I _ => ?_
    simp [word, pureTensor, Fin.consEquiv, List.ofFn_succ]
    rfl

/-- The sum `∑ σ, (-q)⁻¹ ^ ℓ(σ) e_(σ 0) ⊗ ⋯ ⊗ e_(σ (n - 1))` is invariant under the coaction. -/
theorem coact_sum_word :
    (tensorPow (OqSL.vectorComodule q n) n).coact
        (∑ σ : Equiv.Perm (Fin n), (-((q⁻¹ : kˣ) : k)) ^ inversions σ • word q n σ) =
      (∑ σ : Equiv.Perm (Fin n), (-((q⁻¹ : kˣ) : k)) ^ inversions σ • word q n σ) ⊗ₜ[k]
        (1 : (OqSL k q n).1) := by
  have hx := OqSL.isQMatrix_x (R := k) (q := q) (n := n)
  have h : ∀ I : Fin n → Fin n, ∑ σ : Equiv.Perm (Fin n), (-((q⁻¹ : kˣ) : k)) ^ inversions σ •
      ((List.ofFn fun a => OqSL.x (I a) (σ a)).prod : (OqSL k q n).1) =
      if Function.Injective I then (-((q⁻¹ : kˣ) : k)) ^ inversions I • 1 else 0 := fun I => by
    rw [hx.transpose.sum_perm_prod_col I, qdet_transpose hx, OqSL.qdet_x]
  simp only [map_sum, map_smul, coact_word, Finset.smul_sum, ← TensorProduct.tmul_smul]
  rw [Finset.sum_comm]
  simp only [← TensorProduct.tmul_sum, h]
  rw [TensorProduct.sum_tmul, ← sum_perm_eq_sum_fun]
  · refine Finset.sum_congr rfl fun σ _ => ?_
    rw [if_pos σ.injective, TensorProduct.tmul_smul, TensorProduct.smul_tmul']
  · intro I hI
    rw [if_neg hI, TensorProduct.tmul_zero]

/-- The same sum, with the letters and their positions numbered from the end. -/
theorem sum_word_rev :
    ∑ σ : Equiv.Perm (Fin n), (-((q⁻¹ : kˣ) : k)) ^ inversions σ •
        word q n (fun a => (σ a.rev).rev) =
      ∑ σ : Equiv.Perm (Fin n), (-((q⁻¹ : kˣ) : k)) ^ inversions σ • word q n σ := by
  rw [← Equiv.sum_comp ((Equiv.mulLeft Fin.revPerm).trans (Equiv.mulRight Fin.revPerm))]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have h : inversions (Fin.revPerm * σ * Fin.revPerm : Equiv.Perm (Fin n)) = inversions σ :=
    Finset.card_equiv ((Equiv.prodComm _ _).trans (Equiv.prodCongr Fin.revPerm Fin.revPerm))
      fun p => by simp
  simp only [Equiv.trans_apply, Equiv.coe_mulLeft, Equiv.coe_mulRight, h]
  simp

end Published3.VectorRMatrix
