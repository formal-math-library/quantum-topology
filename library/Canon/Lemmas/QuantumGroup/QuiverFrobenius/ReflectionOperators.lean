/-
The operator matrices of the block transforms on the reflection algebra.
-/
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.ReflectionCentral

/-!
# The operators `Ψ` on the reflection algebra

The block transforms `A ↦ S^σ A S^τ⁻¹` of the reflection algebra give operator matrices, which
are invertible, exchanged, and move across left multiplication by `A` with R-matrices.

* `QuantumGroup.QuiverFrobenius.reflPsi`, `reflPsiInv`: the operators and their inverses.
* `QuantumGroup.QuiverFrobenius.exch_reflPsi`: they are exchanged.
* `QuantumGroup.QuiverFrobenius.reflPsi_cross`: the rule `Ψ₁ A₂ = K A₂ K' Ψ₁`.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Matrix
open scoped Kronecker

namespace QuantumGroup.QuiverFrobenius

variable {k : Type*} [Field k] {q : kˣ} {N : ℕ}

/-- An operator matrix moves across left multiplications by its homomorphism. -/
theorem legOne_entryOp_mul_legTwo {A : Type*} [Ring A] [Algebra k A]
    (Λ : A →ₐ[k] Matrix (Fin N) (Fin N) A) (W : Matrix (Fin N) (Fin N) A) :
    legOne (entryOp Λ) N * legTwo N (W.map (Algebra.lmul k A)) =
      (unblock k N A (W.map Λ)).map (Algebra.lmul k A) * legOne (entryOp Λ) N := by
  refine Matrix.ext fun ⟨a, i⟩ ⟨b, j⟩ => ?_
  rw [legOne_mul_legTwo_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [kronecker_one_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true,
    Matrix.map_apply, unblock_apply]
  exact entryOp_mul_mulLeft Λ a b (W i j)

variable (q N) (σ τ : Bool) (h : σ = τ ∨ σ = true)

/-- The block transform `A ↦ S^σ A S^τ⁻¹` of the reflection algebra. -/
def reflLambda :
    ReflectionAlgebra q N →ₐ[k] Matrix (Fin N) (Fin N) (ReflectionAlgebra q N) :=
  blockLift (AlgHom.id k _) σ τ h

/-- The transform by the dual blocks. -/
def reflLambdaDual :
    ReflectionAlgebra q N →ₐ[k] Matrix (Fin N) (Fin N) (ReflectionAlgebra q N) :=
  blockPairLift (AlgHom.id k _) (exch_dualBlock σ σ (Or.inl rfl))
    (exch_dualBlock τ τ (Or.inl rfl)) (exch_dualBlock τ σ h)

/-- The operators `Ψ` on the reflection algebra. -/
def reflPsi : Matrix (Fin N) (Fin N) (Module.End k (ReflectionAlgebra q N)) :=
  entryOp (reflLambda q N σ τ h)

/-- The inverse of `reflPsi`. -/
def reflPsiInv : Matrix (Fin N) (Fin N) (Module.End k (ReflectionAlgebra q N)) :=
  entryOpT (reflLambdaDual q N σ τ h)

variable {q N}

/-- The generating matrix is transformed by the blocks. -/
theorem isGauged_reflLambda_gen :
    IsGauged (reflLambda q N σ τ h) (glBlock q N σ) (glBlock q⁻¹ N τ) (reflGen q N) := by
  rw [IsGauged, reflLambda, blockLift, blockPairLift_map_gen]
  simp

/-- The inverse matrix is transformed by the blocks in the other order. -/
theorem isGauged_reflLambda_inv :
    IsGauged (reflLambda q N σ τ h) (glBlock q N τ) (glBlock q⁻¹ N σ) (reflInv q N) := by
  rw [IsGauged, reflLambda, blockLift, blockPairLift_map_inv]
  simp

/-- The transform and its dual contract to the identity. -/
theorem contraction_reflLambda :
    contractionSubalgebra (reflLambda q N σ τ h) (reflLambdaDual q N σ τ h) = ⊤ := by
  have hgen : IsGauged (reflLambdaDual q N σ τ h) (dualBlock q N σ) (transposedBlock q N τ)
      (reflGen q N) := by
    rw [IsGauged, reflLambdaDual, blockPairLift_map_gen]
    simp
  have hinv : IsGauged (reflLambdaDual q N σ τ h) (dualBlock q N τ) (transposedBlock q N σ)
      (reflInv q N) := by
    rw [IsGauged, reflLambdaDual, blockPairLift_map_inv]
    simp
  refine Algebra.eq_top_iff.2 fun f => reflection_induction
    ((isGauged_reflLambda_gen σ τ h).mem_contractionSubalgebra hgen (transposedBlock_mul q N σ)
      (dualBlock_mul q N σ) (T := glBlock q N τ) rfl (glBlock_mul_inv q N τ)
      (glBlock_inv_mul q N τ))
    ((isGauged_reflLambda_inv σ τ h).mem_contractionSubalgebra hinv (transposedBlock_mul q N τ)
      (dualBlock_mul q N τ) (T := glBlock q N σ) rfl (glBlock_mul_inv q N σ)
      (glBlock_inv_mul q N σ)) f

/-- The twisting operators of the reflection algebra times their inverse give one. -/
theorem reflPsi_mul_inv : reflPsi q N σ τ h * reflPsiInv q N σ τ h = 1 :=
  entryOp_mul_entryOpT (contraction_reflLambda σ τ h)

/-- The inverse twisting operators of the reflection algebra are left inverse. -/
theorem reflPsiInv_mul : reflPsiInv q N σ τ h * reflPsi q N σ τ h = 1 :=
  entryOpT_mul_entryOp (contraction_reflLambda σ τ h)

/-- `R Ψ₂ Ψ₁ = Ψ₁ Ψ₂ R`, in each sign the first equal to the second or positive. -/
theorem exch_reflPsi {σ₁ τ₁ σ₂ τ₂ : Bool} (h₁ : σ₁ = τ₁ ∨ σ₁ = true)
    (h₂ : σ₂ = τ₂ ∨ σ₂ = true) (hσ : σ₁ = σ₂ ∨ σ₁ = true) (hτ : τ₁ = τ₂ ∨ τ₁ = true) :
    Exch (rMat q N) (rMat q⁻¹ N) (reflPsi q N σ₁ τ₁ h₁) (reflPsiInv q N σ₁ τ₁ h₁)
      (reflPsi q N σ₂ τ₂ h₂) (reflPsiInv q N σ₂ τ₂ h₂) := by
  refine ⟨?_, rMat_mul_inv q N, rMat_inv_mul q N, reflPsi_mul_inv σ₁ τ₁ h₁,
    reflPsiInv_mul σ₁ τ₁ h₁, reflPsi_mul_inv σ₂ τ₂ h₂, reflPsiInv_mul σ₂ τ₂ h₂⟩
  have hpair : ∀ a b : Bool, a = b ∨ a = true → ∀ i j, glRMatrix q N *
      ((glBlock q N a).map (pairLeft (k := k) (Fin N) (Fin N) k) *
        (glBlock q N b).map (pairRight (k := k) (Fin N) (Fin N) k)) i j =
      ((glBlock q N b).map (pairRight (k := k) (Fin N) (Fin N) k) *
        (glBlock q N a).map (pairLeft (k := k) (Fin N) (Fin N) k)) i j * glRMatrix q N :=
    fun a b hab i j => by
      simpa only [funext pairLeft_eq, funext pairRight_eq]
        using glBlock_pair_exchange q a b hab i j
  refine entryOp_exchange (Algebra.eq_top_iff.2 fun f => reflection_induction
    ((isGauged_reflLambda_gen σ₁ τ₁ h₁).mem_intertwineSubalgebra
      (isGauged_reflLambda_gen σ₂ τ₂ h₂) _ (hpair σ₁ σ₂ hσ)
      (glBlock_pair_exchange_inv τ₁ τ₂ hτ))
    ((isGauged_reflLambda_inv σ₁ τ₁ h₁).mem_intertwineSubalgebra
      (isGauged_reflLambda_inv σ₂ τ₂ h₂) _ (hpair τ₁ τ₂ hτ)
      (glBlock_pair_exchange_inv σ₁ σ₂ hσ)) f)

/-- `Ψ₁ A₂ = K A₂ K' Ψ₁`. -/
theorem reflPsi_cross :
    legOne (reflPsi q N σ τ h) N * legTwo N ((reflGen q N).map (Algebra.lmul k _)) =
      (crossR q⁻¹ N σ).map (algebraMap k (Module.End k (ReflectionAlgebra q N))) *
        legTwo N ((reflGen q N).map (Algebra.lmul k _)) *
          (crossR q N τ).map (algebraMap k (Module.End k (ReflectionAlgebra q N))) *
            legOne (reflPsi q N σ τ h) N := by
  rw [reflPsi, legOne_entryOp_mul_legTwo, reflLambda, unblock_blockLift_gen]
  simp only [Matrix.map_mul, map_kronecker, map_one_matrix, map_scalar, AlgHom.coe_id,
    Matrix.map_id]

end QuantumGroup.QuiverFrobenius
