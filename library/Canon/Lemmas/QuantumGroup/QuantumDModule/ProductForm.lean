/-
The product of two entries of a fusion family is an entry at the tensor product.
-/
import Canon.Lemmas.QuantumGroup.QuantumDModule.CanonicalMatrix
import Canon.Lemmas.QuantumGroup.QuantumDModule.FusionFamily
import Mathlib.LinearAlgebra.Contraction

/-!
# Products of entries of fusion families

The operator of `R` on `V ⊗ W` is invertible in `End V ⊗ (End W)ᵐᵒᵖ`, with the transpose of `R` on
`V ⊗ W*` as its inverse (`oppositeTensor_mul_transposeTensor`). Hence for linear forms `ω`, `ψ` on
`End V`, `End W` there is one linear form `productForm` on `End (V ⊗ W)` at which the entry of every
fusion family is the product of its entries at `ω` and `ψ` (`lid_rTensor_productForm`).
-/

open TensorProduct QuantumDModule

namespace Hopf.RibbonCompletion

section Opposite

variable (k : Type*) [Field k] (V W : Type*) [AddCommGroup V] [Module k V] [AddCommGroup W]
  [Module k W] [FiniteDimensional k V] [FiniteDimensional k W]

/-- An operator on `V ⊗ W` as an element of `End V ⊗ (End W)ᵐᵒᵖ`. -/
noncomputable def oppositeTensor :
    Module.End k (V ⊗[k] W) →ₗ[k] Module.End k V ⊗[k] (Module.End k W)ᵐᵒᵖ :=
  (MulOpposite.opLinearEquiv k).toLinearMap.lTensor _ ∘ₗ
    (homTensorHomEquiv k V W V W).symm.toLinearMap

/-- An operator on `V ⊗ W*` as an element of `End V ⊗ (End W)ᵐᵒᵖ`, by the transpose. -/
noncomputable def transposeTensor :
    Module.End k (V ⊗[k] Module.Dual k W) →ₗ[k] Module.End k V ⊗[k] (Module.End k W)ᵐᵒᵖ :=
  ((MulOpposite.opLinearEquiv k).toLinearMap ∘ₗ untranspose k W).lTensor _ ∘ₗ
    (homTensorHomEquiv k V (Module.Dual k W) V (Module.Dual k W)).symm.toLinearMap

variable {k V W}

theorem oppositeTensor_map (f : Module.End k V) (g : Module.End k W) :
    oppositeTensor k V W (TensorProduct.map f g) = f ⊗ₜ[k] MulOpposite.op g := by
  rw [← homTensorHomMap_apply, ← homTensorHomEquiv_apply, oppositeTensor, LinearMap.comp_apply,
    LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  rfl

theorem transposeTensor_map (f : Module.End k V) (g : Module.End k (Module.Dual k W)) :
    transposeTensor k V W (TensorProduct.map f g) = f ⊗ₜ[k] MulOpposite.op (untranspose k W g) := by
  rw [← homTensorHomMap_apply, ← homTensorHomEquiv_apply, transposeTensor, LinearMap.comp_apply,
    LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  rfl

/-- An operator between an operator on `V` and one on `W`. -/
theorem oppositeTensor_rTensor_mul_lTensor (f : Module.End k V) (g : Module.End k W)
    (z : Module.End k (V ⊗[k] W)) : oppositeTensor k V W (f.rTensor W * z * g.lTensor V) =
      (f ⊗ₜ[k] MulOpposite.op g) * oppositeTensor k V W z := by
  obtain ⟨z, rfl⟩ := (homTensorHomEquiv k V W V W).surjective z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul r u =>
    have h : f.rTensor W * TensorProduct.map r u * g.lTensor V =
        TensorProduct.map (f * r) (u * g) :=
      TensorProduct.ext' fun v w => rfl
    rw [homTensorHomEquiv_apply, homTensorHomMap_apply, h, oppositeTensor_map,
      oppositeTensor_map, Algebra.TensorProduct.tmul_mul_tmul, MulOpposite.op_mul]
  | add p q hp hq => simp only [map_add, mul_add, add_mul, hp, hq]

/-- An operator on `V ⊗ W` is inverse in `End V ⊗ (End W)ᵐᵒᵖ` to one on `V ⊗ W*` if together they
fix the evaluation. -/
theorem oppositeTensor_mul_transposeTensor {t : Module.End k (V ⊗[k] W)}
    {s : Module.End k (V ⊗[k] Module.Dual k W)}
    (h : (contractLeft k W).lTensor V ∘ₗ
      ((TensorProduct.leftComm k (Module.Dual k W) V W).conj (t.lTensor (Module.Dual k W)) *
        (TensorProduct.assoc k V (Module.Dual k W) W).conj (s.rTensor W)) =
      (contractLeft k W).lTensor V) :
    oppositeTensor k V W t * transposeTensor k V W s = 1 := by
  let ev (v : V) (w : W) : Module.End k V ⊗[k] (Module.End k W)ᵐᵒᵖ →ₗ[k] V ⊗[k] W :=
    TensorProduct.map (LinearMap.applyₗ v)
      (LinearMap.applyₗ w ∘ₗ (MulOpposite.opLinearEquiv k).symm.toLinearMap)
  have e : ∀ (t : Module.End k (V ⊗[k] W)) (s : Module.End k (V ⊗[k] Module.Dual k W)) (v : V)
      (φ : Module.Dual k W) (w : W), (contractLeft k W).lTensor V
        (((TensorProduct.leftComm k (Module.Dual k W) V W).conj (t.lTensor (Module.Dual k W)) *
          (TensorProduct.assoc k V (Module.Dual k W) W).conj (s.rTensor W))
            (v ⊗ₜ[k] (φ ⊗ₜ[k] w))) =
        φ.lTensor V (ev v w (oppositeTensor k V W t * transposeTensor k V W s)) := by
    intro t s v φ w
    obtain ⟨t, rfl⟩ := (homTensorHomEquiv k V W V W).surjective t
    obtain ⟨s, rfl⟩ := (homTensorHomEquiv k V (Module.Dual k W) V (Module.Dual k W)).surjective s
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add p q hp hq =>
      simp only [map_add, LinearMap.lTensor_add, add_mul, LinearMap.add_apply, hp, hq]
    | tmul c d =>
      induction s using TensorProduct.induction_on with
      | zero => simp
      | add p q hp hq =>
        simp only [map_add, LinearMap.rTensor_add, mul_add, LinearMap.add_apply, hp, hq]
      | tmul a b =>
        rw [homTensorHomEquiv_apply, homTensorHomEquiv_apply, homTensorHomMap_apply,
          homTensorHomMap_apply, oppositeTensor_map, transposeTensor_map,
          Algebra.TensorProduct.tmul_mul_tmul]
        simp [ev, LinearEquiv.conj_apply, apply_untranspose, contractLeft_apply]
  have h₁ : ∀ v w, ev v w (oppositeTensor k V W t * transposeTensor k V W s) = v ⊗ₜ[k] w := by
    intro v w
    have hφ : ∀ φ : Module.Dual k W,
        φ.lTensor V (ev v w (oppositeTensor k V W t * transposeTensor k V W s)) =
          φ.lTensor V (v ⊗ₜ[k] w) := fun φ =>
      (e t s v φ w).symm.trans ((LinearMap.congr_fun h (v ⊗ₜ[k] (φ ⊗ₜ[k] w))).trans
        (by simp [contractLeft_apply]))
    have hc : ∀ (φ : Module.Dual k W) (ω : Module.Dual k V) (x : V ⊗[k] W),
        φ (TensorProduct.lid k W (ω.rTensor W x)) =
          ω (TensorProduct.rid k V (φ.lTensor V x)) := fun φ ω x => by
      induction x using TensorProduct.induction_on with
      | zero => simp
      | add p q hp hq => simp only [map_add, hp, hq]
      | tmul v w => simp [mul_comm]
    refine lid_rTensor_ext fun ω => (Module.evalEquiv k W).injective (LinearMap.ext fun φ => ?_)
    rw [Module.evalEquiv_apply, Module.evalEquiv_apply]
    exact (hc φ ω _).trans ((congrArg (fun x => ω (TensorProduct.rid k V x)) (hφ φ)).trans
      (hc φ ω _).symm)
  have h₂ : ∀ x : Module.End k V ⊗[k] (Module.End k W)ᵐᵒᵖ, (∀ v w, ev v w x = v ⊗ₜ[k] w) →
      x = 1 := by
    intro x hx
    let o := LinearEquiv.lTensor (Module.End k V)
      (MulOpposite.opLinearEquiv (M := Module.End k W) k)
    have h : ∀ (v : V) (w : W) x, homTensorHomEquiv k V W V W (o.symm x) (v ⊗ₜ[k] w) =
        ev v w x := fun v w x => by
      induction x using TensorProduct.induction_on with
      | zero => simp
      | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq]
      | tmul f g => rw [homTensorHomEquiv_apply]; rfl
    refine o.symm.injective ((homTensorHomEquiv k V W V W).injective
      (TensorProduct.ext' fun v w => ?_))
    rw [h, h, hx]
    rfl
  exact h₂ _ h₁

end Opposite

variable {k U : Type*} [Field k] [Ring U] [HopfAlgebra k U] (𝓡 : RibbonCompletion k U)
  (V W : FDRep k U) (hV : 𝓡.category V) (hW : 𝓡.category W)

/-- `R` on `V ⊗ W` is invertible in `End V ⊗ (End W)ᵐᵒᵖ`, with inverse the transpose of `R` on
`V ⊗ W*`. -/
theorem oppositeTensor_rMatrix_mul :
    oppositeTensor k V.V W.V (𝓡.rMatrix V W hV hW).val *
      transposeTensor k V.V W.V (𝓡.rMatrix V W.dual hV (𝓡.dual_mem W hW)).val = 1 := by
  refine oppositeTensor_mul_transposeTensor ?_
  have h := 𝓡.rMatrix_natural_right V (W.dual.tensor W) hV
    (𝓡.tensor_mem _ _ (𝓡.dual_mem W hW) hW) 𝓡.trivial_mem (isRepHom_contractLeft W.ρ)
  rw [𝓡.rMatrix_tensor_right V W.dual W hV (𝓡.dual_mem W hW) hW, 𝓡.rMatrix_trivial_right] at h
  exact h

/-- The linear form on `End (V ⊗ W)` at which the entry of a fusion family is the product of
its entries at `ω` and `ψ`. -/
noncomputable def productForm (ω : Module.Dual k (Module.End k V.V))
    (ψ : Module.Dual k (Module.End k W.V)) : Module.Dual k (Module.End k (V.V ⊗[k] W.V)) :=
  LinearMap.mul' k k ∘ₗ
    TensorProduct.map ω (ψ ∘ₗ (MulOpposite.opLinearEquiv k).symm.toLinearMap) ∘ₗ
    LinearMap.mulRight k
      (transposeTensor k V.V W.V (𝓡.rMatrix V W.dual hV (𝓡.dual_mem W hW)).val) ∘ₗ
    oppositeTensor k V.V W.V ∘ₗ
    LinearMap.mulLeft k (𝓡.rMatrix V W hV hW : Module.End k (V.V ⊗[k] W.V))

variable {X : Type*} [Ring X] [Algebra k X]
  {c : ∀ W, 𝓡.category W → Module.End k W.V ⊗[k] X}

/-- **The product of two entries of a fusion family is an entry at the tensor product.** -/
theorem lid_rTensor_productForm (hc : 𝓡.IsFusionFamily c)
    (ω : Module.Dual k (Module.End k V.V)) (ψ : Module.Dual k (Module.End k W.V)) :
    TensorProduct.lid k X ((productForm 𝓡 V W hV hW ω ψ).rTensor X
        (c (V.tensor W) (𝓡.tensor_mem V W hV hW))) =
      TensorProduct.lid k X (ω.rTensor X (c V hV)) *
        TensorProduct.lid k X (ψ.rTensor X (c W hW)) := by
  set N := transposeTensor k V.V W.V (𝓡.rMatrix V W.dual hV (𝓡.dual_mem W hW)).val
  let G : Module.Dual k (Module.End k (V.V ⊗[k] W.V)) :=
    LinearMap.mul' k k ∘ₗ
      TensorProduct.map ω (ψ ∘ₗ (MulOpposite.opLinearEquiv k).symm.toLinearMap) ∘ₗ
      LinearMap.mulRight k N ∘ₗ oppositeTensor k V.V W.V
  have e₁ : ∀ t : Module.End k (V.V ⊗[k] W.V) ⊗[k] X,
      (productForm 𝓡 V W hV hW ω ψ).rTensor X t =
        G.rTensor X ((𝓡.rMatrix V W hV hW).val ⊗ₜ[k] 1 * t) := fun t => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul f x =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, LinearMap.rTensor_tmul,
        LinearMap.rTensor_tmul]
      rfl
    | add p q hp hq => simp only [map_add, mul_add, hp, hq]
  have hN := oppositeTensor_rMatrix_mul 𝓡 V W hV hW
  have e₂ : ∀ (f : Module.End k V.V) (g : Module.End k W.V),
      G (LinearMap.rTensor W.V f * (𝓡.rMatrix V W hV hW).val * LinearMap.lTensor V.V g) =
        ω f * ψ g := by
    intro f g
    simp only [G, LinearMap.comp_apply]
    rw [oppositeTensor_rTensor_mul_lTensor, LinearMap.mulRight_apply, mul_assoc, hN, mul_one,
      TensorProduct.map_tmul, LinearMap.mul'_apply]
    rfl
  rw [e₁, ← hc.fusion V W hV hW]
  generalize c V hV = s, c W hW = t
  induction s using TensorProduct.induction_on with
  | zero => simp
  | tmul f x =>
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul g y =>
      rw [firstLeg_tmul, secondLeg_tmul, Algebra.TensorProduct.tmul_mul_tmul,
        Algebra.TensorProduct.tmul_mul_tmul, mul_one]
      simp only [LinearMap.rTensor_tmul, TensorProduct.lid_tmul, e₂, smul_mul_smul_comm]
    | add p q hp hq => simp only [map_add, mul_add, hp, hq]
  | add p q hp hq => simp only [map_add, add_mul, hp, hq]

end Hopf.RibbonCompletion
