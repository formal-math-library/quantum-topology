/-
Natural families of matrices with fusion: invertibility and the reflection equation.
-/
import Canon.Lemmas.QuantumGroup.QuantumDModule.DualContraction
import Canon.Lemmas.QuantumGroup.QuantumDModule.NaturalOperator
import Canon.Lemmas.QuantumGroup.QuantumDModule.RibbonRMatrix

/-!
# Families of matrices with fusion

Let `X` be an algebra and `a W ∈ End W ⊗ X` a family for the modules `W` of a ribbon completion
that is natural, is `1` on the trivial module and satisfies the fusion
`a₁ R₁₂ a₂ = R₁₂ a_{V ⊗ W}`; the two canonical matrices of the elliptic double are such families.
Then every `a W` is invertible (`IsFusionFamily.isUnit`), `R₂₁ R` commutes with the fused matrix
(`IsFusionFamily.commute_monodromy`) and the reflection equation holds
(`IsFusionFamily.reflection`).
-/

open TensorProduct

namespace Hopf.RibbonCompletion

variable {k U : Type*} [Field k] [Ring U] [HopfAlgebra k U] (𝓡 : RibbonCompletion k U)
  {X : Type*} [Ring X] [Algebra k X]

/-- A natural family of matrices over `X` with unit and fusion. -/
structure IsFusionFamily (a : ∀ W, 𝓡.category W → Module.End k W.V ⊗[k] X) : Prop where
  /-- The matrix of the trivial module is `1`. -/
  trivial : a (FDRep.trivial k U) 𝓡.trivial_mem = 1
  /-- The family is natural. -/
  natural : ∀ V W (hV : 𝓡.category V) (hW : 𝓡.category W) (f : V.V →ₗ[k] W.V),
    IsRepHom V.ρ W.ρ f →
      (LinearMap.llcomp k V.V V.V W.V f).rTensor X (a V hV) =
        (LinearMap.lcomp k W.V f).rTensor X (a W hW)
  /-- The fusion `a₁ R₁₂ a₂ = R₁₂ a_{V ⊗ W}`. -/
  fusion : ∀ V W (hV : 𝓡.category V) (hW : 𝓡.category W),
    firstLeg k V.V W.V X (a V hV) *
        ((𝓡.rMatrix V W hV hW : Module.End k (V.V ⊗[k] W.V)) ⊗ₜ[k] 1) *
        secondLeg k V.V W.V X (a W hW) =
      ((𝓡.rMatrix V W hV hW : Module.End k (V.V ⊗[k] W.V)) ⊗ₜ[k] 1) *
        a (V.tensor W) (𝓡.tensor_mem V W hV hW)

variable {𝓡} {a : ∀ W, 𝓡.category W → Module.End k W.V ⊗[k] X}

open QuantumDModule in
/-- Applying a product by an operator to a vector applies the operator to the result. -/
private theorem applyVec_tmul_one_mul {W : Type*} [AddCommGroup W] [Module k W] (w : W)
    (T : Module.End k W) (Y : Module.End k W ⊗[k] X) :
    applyVec w (T ⊗ₜ[k] 1 * Y) = T.rTensor X (applyVec w Y) := by
  induction Y using TensorProduct.induction_on with
  | zero => simp
  | tmul S y => simp [applyVec]
  | add p q hp hq => simp only [mul_add, map_add, hp, hq]

namespace IsFusionFamily

variable (ha : 𝓡.IsFusionFamily a) (V W : FDRep k U) (hV : 𝓡.category V) (hW : 𝓡.category W)

include ha

open QuantumDModule in
/-- **The matrices of a fusion family are invertible.** -/
theorem isUnit : IsUnit (a V hV) := by
  have hV' := 𝓡.dual_mem V hV
  have hP := 𝓡.tensor_mem V V.dual hV hV'
  have hQ := 𝓡.tensor_mem V.dual V hV' hV
  -- at the coevaluation
  have n₁ := congrArg ((LinearMap.applyₗ (1 : k)).rTensor X)
    (ha.natural (FDRep.trivial k U) (V.tensor V.dual) 𝓡.trivial_mem hP
      (_root_.coevaluation k V.V) (isRepHom_coevaluation V.ρ))
  rw [ha.trivial, ← LinearMap.rTensor_comp_apply, ← LinearMap.rTensor_comp_apply] at n₁
  have c₁ : applyVec (_root_.coevaluation k V.V 1) (a (V.tensor V.dual) hP) =
      _root_.coevaluation k V.V 1 ⊗ₜ[k] 1 := by
    refine Eq.trans ?_ (n₁.symm.trans ?_)
    · rfl
    · rw [Algebra.TensorProduct.one_def, LinearMap.rTensor_tmul]
      rfl
  have hu : IsUnit (coevContract k V.V (𝓡.rMatrix V V.dual hV hV').val) := by
    obtain ⟨t, ht⟩ := 𝓡.exists_map_eq_of_natural
      (fun W hW => ((𝓡.rMatrix W V.dual hW hV')⁻¹).val)
      (fun W W' hW hW' f hf => 𝓡.rMatrix_inv_natural_left W V.dual hW hV' hW' hf) V hV
    refine isUnit_coevContract V.ρ _ (𝓡.rMatrix_mul_tensorRep V V.dual hV hV')
      (TensorProduct.comm k U _ t) ?_
    erw [(TensorProduct.comm k U _).symm_apply_apply t, ht]
    exact Units.inv_mul _
  have hr : ∃ b, a V hV * b = 1 := by
    refine exists_right_inverse_of_coevaluation (a V hV) (a V.dual hV')
      (𝓡.rMatrix V V.dual hV hV').val ?_ hu
    rw [← firstLeg_eq, ← secondLeg_eq]
    refine (congrArg _ (ha.fusion V V.dual hV hV')).trans ?_
    rw [applyVec_tmul_one_mul, c₁, LinearMap.rTensor_tmul]
    simp [applyVec]
  -- at the evaluation
  have n₂ := ha.natural (V.dual.tensor V) (FDRep.trivial k U) hQ 𝓡.trivial_mem
    (contractLeft k V.V) (isRepHom_contractLeft V.ρ)
  rw [ha.trivial] at n₂
  have hl : ∃ b, b * a V hV = 1 := by
    set r : Module.End k (Module.Dual k V.V ⊗[k] V.V) ⊗[k] X :=
      (𝓡.rMatrix V.dual V hV' hV).val ⊗ₜ[k] 1 with hr'
    set r' : Module.End k (Module.Dual k V.V ⊗[k] V.V) ⊗[k] X :=
      ((𝓡.rMatrix V.dual V hV' hV)⁻¹).val ⊗ₜ[k] 1
    refine exists_left_inverse_of_evaluation (a V hV)
      (r' * firstLeg k (Module.Dual k V.V) V.V X (a V.dual hV') * r) ?_
    rw [← secondLeg_eq, mul_assoc r', mul_assoc r']
    erw [ha.fusion V.dual V hV' hV]
    rw [← mul_assoc, show r' * r = 1 by
      rw [Algebra.TensorProduct.tmul_mul_tmul, Units.inv_mul, one_mul]; rfl, one_mul]
    refine n₂.trans ?_
    rw [Algebra.TensorProduct.one_def, Algebra.TensorProduct.one_def, postForm,
      LinearMap.rTensor_tmul, LinearMap.rTensor_tmul]
    rfl
  obtain ⟨b, hb⟩ := hr
  obtain ⟨b', hb'⟩ := hl
  obtain rfl : b' = b := left_inv_eq_right_inv hb' hb
  exact ⟨⟨a V hV, b', hb, hb'⟩, rfl⟩

/-- The fused matrix commutes with the monodromy `R₂₁ R`. -/
theorem commute_monodromy :
    Commute (((𝓡.rMatrixSwap V W hV hW).val * (𝓡.rMatrix V W hV hW).val :
        Module.End k (V.V ⊗[k] W.V)) ⊗ₜ[k] (1 : X))
      (a (V.tensor W) (𝓡.tensor_mem V W hV hW)) := by
  have hP := 𝓡.tensor_mem V W hV hW
  have h := ha.natural _ _ hP hP _ (𝓡.monodromy_isRepHom V W hV hW)
  rw [llcomp_rTensor_eq_mul, lcomp_rTensor_eq_mul] at h
  exact h

/-- **The reflection equation** `R₂₁ a₁ R₁₂ a₂ = a₂ R₂₁ a₁ R₁₂`. -/
theorem reflection :
    (𝓡.rMatrixSwap V W hV hW).val ⊗ₜ[k] (1 : X) * firstLeg k V.V W.V X (a V hV) *
        (𝓡.rMatrix V W hV hW).val ⊗ₜ[k] 1 * secondLeg k V.V W.V X (a W hW) =
      secondLeg k V.V W.V X (a W hW) * (𝓡.rMatrixSwap V W hV hW).val ⊗ₜ[k] 1 *
        firstLeg k V.V W.V X (a V hV) * (𝓡.rMatrix V W hV hW).val ⊗ₜ[k] 1 := by
  -- fusion of `W ⊗ V` seen on `V ⊗ W`
  have e₁ := congrArg (conjLeg X (TensorProduct.comm k W.V V.V)) (ha.fusion W V hW hV)
  have hs : conjLeg X (TensorProduct.comm k W.V V.V) ((𝓡.rMatrix W V hW hV).val ⊗ₜ[k] 1) =
      (𝓡.rMatrixSwap V W hV hW).val ⊗ₜ[k] 1 := rfl
  rw [map_mul, map_mul, map_mul, conjLeg_comm_firstLeg, conjLeg_comm_secondLeg, hs] at e₁
  -- naturality for the braiding
  have e₂ := conjLeg_of_natural (𝓡.braidingEquiv V W hV hW) (ha.natural (V.tensor W) (W.tensor V)
    (𝓡.tensor_mem V W hV hW) (𝓡.tensor_mem W V hW hV) _ (𝓡.isRepHom_braidingEquiv V W hV hW))
  have e₃ := Supplements.conjLeg_braidingEquiv_mul_rMatrix 𝓡 V W hV hW
    (a (V.tensor W) (𝓡.tensor_mem V W hV hW))
  rw [e₂] at e₃
  rw [e₁, mul_assoc _ (conjLeg X _ _), e₃, ← ha.fusion V W hV hW]
  simp only [mul_assoc]

end IsFusionFamily

end Hopf.RibbonCompletion
