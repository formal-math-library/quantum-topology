/-
The monodromy contracted with the antipode.
-/
import Canon.Lemmas.FurtherTheory.RibbonCompletion.Antipode
import Canon.Lemmas.Hopf.Antipode

/-!
# The antipode on the monodromy

Let `M = ∑ m ⊗ q` be the monodromy `(ρ_W ⊗ id)(R₂₁ R)` of a ribbon completion and `ν` the ribbon
element.

* `Hopf.RibbonCompletion.antipodeLeg_monodromy`: `∑ m ρ(S q) = ν²` on `W`.
* `Hopf.RibbonCompletion.antipodeTwist_monodromy`:
  `∑ m ρ(S q₁) ⊗ S q₂ = (R₂₁)⁻¹ (ν² ⊗ 1) R⁻¹`, the first legs on `W`.
-/

open TensorProduct QuantumDModule

namespace Hopf.RibbonCompletion

variable {k U : Type*} [Field k] [Ring U] [HopfAlgebra k U]

/-- The map `m ⊗ q ↦ m ρ(S q)`. -/
noncomputable def antipodeLeg (W : FDRep k U) :
    Module.End k W.V ⊗[k] U →ₗ[k] Module.End k W.V :=
  TensorProduct.lift ((LinearMap.mul k (Module.End k W.V)).compl₂
    (W.ρ.toLinearMap ∘ₗ HopfAlgebra.antipode k))

/-- The map `m ⊗ q ↦ ∑ m ρ(S q₁) ⊗ S q₂`. -/
noncomputable def antipodeTwist (W : FDRep k U) :
    Module.End k W.V ⊗[k] U →ₗ[k] Module.End k W.V ⊗[k] U :=
  TensorProduct.lift ((LinearMap.mul k (Module.End k W.V ⊗[k] U)).compl₁₂
    ((TensorProduct.mk k (Module.End k W.V) U).flip 1)
    ((Algebra.TensorProduct.map W.ρ (AlgHom.id k U)).toLinearMap ∘ₗ
      (TensorProduct.comm k U U).toLinearMap ∘ₗ Coalgebra.comul ∘ₗ HopfAlgebra.antipode k))

/-- `antipodeTwist` on a pure tensor. -/
theorem antipodeTwist_tmul (W : FDRep k U) (m : Module.End k W.V) (q : U) :
    antipodeTwist W (m ⊗ₜ[k] q) = m ⊗ₜ[k] (1 : U) *
      Algebra.TensorProduct.map W.ρ (AlgHom.id k U)
        (TensorProduct.comm k U U (Coalgebra.comul (HopfAlgebra.antipode k q))) := rfl

variable {𝓡 : RibbonCompletion k U} [𝓡.LOperators] (W : FDRep k U) (hW : 𝓡.category W)

/-- **The monodromy contracted with the antipode is the square of the ribbon element.** -/
theorem antipodeLeg_monodromy :
    antipodeLeg W (𝓡.monodromy W hW) = (𝓡.ribbon W hW * 𝓡.ribbon W hW).val := by
  have hd := 𝓡.dual_mem W hW
  have hT := 𝓡.tensor_mem W W.dual hW hd
  have e : ∀ t : Module.End k W.V ⊗[k] U,
      antipodeLeg W t = coevContract k W.V (actOn k W.V U W.dual.ρ t) := fun t => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul m q =>
      have h := coevContract_map_mul m (W.dual.ρ q) 1
      rw [mul_one, coevContract_one, mul_one] at h
      exact (congrArg (m * ·) (untranspose_transpose (W.ρ (HopfAlgebra.antipode k q))).symm).trans
        h.symm
    | add p q hp hq => simp only [map_add, hp, hq]
  have h₁ : actOn k W.V U W.dual.ρ (𝓡.monodromy W hW) =
      ((𝓡.rMatrixSwap W W.dual hW hd * 𝓡.rMatrix W W.dual hW hd :
        (Module.End k (W.V ⊗[k] W.dual.V))ˣ) : Module.End k (W.V ⊗[k] W.dual.V)) := by
    rw [monodromy, map_mul, ← rMatrix_eq 𝓡 W W.dual hW hd, ← rMatrixSwap_eq 𝓡 W W.dual hW hd]
    rfl
  set Q := 𝓡.rMatrixSwap W W.dual hW hd * 𝓡.rMatrix W W.dual hW hd
  let c : W.V ⊗[k] W.dual.V := _root_.coevaluation k W.V 1
  have h₂ : (𝓡.ribbon _ hT).val c = c := by
    have h := LinearMap.congr_fun (𝓡.ribbon_natural _ _ 𝓡.trivial_mem hT _
      (isRepHom_coevaluation W.ρ)) 1
    rw [ribbon_trivial] at h
    exact h.symm
  have h₃ : Q.val c = TensorProduct.map (𝓡.ribbon W hW).val (𝓡.ribbon W.dual hd).val c := by
    have h := LinearMap.congr_fun (𝓡.ribbon_natural _ _ hT hT _
      (𝓡.monodromy_isRepHom W W.dual hW hd)) c
    rw [LinearMap.comp_apply, h₂] at h
    exact h.trans (LinearMap.congr_fun (𝓡.ribbon_tensor W W.dual hW hd) c)
  rw [e, h₁]
  refine (congrArg (LinearMap.tensorDualToEnd k W.V) h₃).trans ?_
  have h := coevContract_map_mul (𝓡.ribbon W hW).val (𝓡.ribbon W.dual hd).val 1
  rw [mul_one, coevContract_one, mul_one] at h
  refine h.trans ?_
  rw [𝓡.ribbon_dual W hW]
  exact congrArg ((𝓡.ribbon W hW).val * ·) (untranspose_transpose (𝓡.ribbon W hW).val)

/-- The map `f ⊗ u ↦ (f ⊗ 1) s (1 ⊗ S u)`. -/
private noncomputable def sandwich (s : Module.End k W.V ⊗[k] U) :
    Module.End k W.V ⊗[k] U →ₗ[k] Module.End k W.V ⊗[k] U :=
  TensorProduct.lift ((LinearMap.mul k (Module.End k W.V ⊗[k] U)).compl₁₂
    (LinearMap.mulRight k s ∘ₗ (TensorProduct.mk k (Module.End k W.V) U).flip 1)
    (TensorProduct.mk k (Module.End k W.V) U 1 ∘ₗ HopfAlgebra.antipode k))

private theorem sandwich_tmul (s : Module.End k W.V ⊗[k] U) (f : Module.End k W.V) (u : U) :
    sandwich W s (f ⊗ₜ[k] u) = f ⊗ₜ[k] (1 : U) * s * 1 ⊗ₜ[k] HopfAlgebra.antipode k u := rfl

open FurtherTheory.RibbonCompletion in
/-- `∑ (c ⊗ 1) L (1 ⊗ S d) = 1` for the L-operator `L = ∑ c ⊗ d` of `W`. -/
private theorem sandwich_lPlus : sandwich W (𝓡.lPlus W hW).val (𝓡.lPlus W hW).val = 1 := by
  have e : ∀ s t : Module.End k W.V ⊗[k] U,
      opLeg W (sandwich W s t) = opAntipodeLeg W t * opLeg W s := fun s t => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add p q hp hq => simp only [map_add, add_mul, hp, hq]
    | tmul f u =>
      rw [sandwich_tmul]
      induction s using TensorProduct.induction_on with
      | zero => simp
      | add p q hp hq => simp only [mul_add, add_mul, map_add, hp, hq]
      | tmul g v => simp [antipodeOp]
  refine (opLeg W).injective ((e _ _).trans ((opAntipodeLeg_mul_opLeg 𝓡 W hW).trans ?_))
  simp [Algebra.TensorProduct.one_def]

/-- **The antipode on both legs of the monodromy.** -/
theorem antipodeTwist_monodromy :
    antipodeTwist W (𝓡.monodromy W hW) = ((𝓡.lMinus W hW)⁻¹).val *
      (𝓡.ribbon W hW * 𝓡.ribbon W hW).val ⊗ₜ[k] (1 : U) * ((𝓡.lPlus W hW)⁻¹).val := by
  rw [Units.eq_mul_inv_iff_mul_eq]
  -- `∑ f ⊗ x ⊗ y ↦ ∑ (f ⊗ 1) L (ρ(S y) ⊗ S x)`
  let Λ : Module.End k W.V ⊗[k] (U ⊗[k] U) →ₗ[k] Module.End k W.V ⊗[k] U :=
    TensorProduct.lift ((LinearMap.mul k (Module.End k W.V ⊗[k] U)).compl₁₂
      (LinearMap.mulRight k (𝓡.lPlus W hW).val ∘ₗ
        (TensorProduct.mk k (Module.End k W.V) U).flip 1)
      ((Algebra.TensorProduct.map W.ρ (AlgHom.id k U)).toLinearMap ∘ₗ
        TensorProduct.map (HopfAlgebra.antipode k) (HopfAlgebra.antipode k) ∘ₗ
          (TensorProduct.comm k U U).toLinearMap))
  have e₁ : ∀ t, antipodeTwist W t * (𝓡.lPlus W hW).val =
      Λ (Algebra.TensorProduct.map (AlgHom.id k (Module.End k W.V)) (Bialgebra.comulAlgHom k U)
        t) := fun t => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add p q hp hq => simp only [map_add, add_mul, hp, hq]
    | tmul m q =>
      rw [antipodeTwist_tmul, mul_assoc, ← 𝓡.lPlus_comul W hW, comul_antipode, ← mul_assoc]
      rfl
  have e₂ : ∀ s t, Λ (Algebra.TensorProduct.map (AlgHom.id k _)
          (Algebra.TensorProduct.includeLeft : U →ₐ[k] U ⊗[k] U) s *
        Algebra.TensorProduct.map (AlgHom.id k _)
          (Algebra.TensorProduct.includeRight : U →ₐ[k] U ⊗[k] U) t *
        Algebra.TensorProduct.map (AlgHom.id k _)
          (Algebra.TensorProduct.includeLeft : U →ₐ[k] U ⊗[k] U) (𝓡.lPlus W hW).val) =
      (HopfAlgebra.antipode k).lTensor _ s * antipodeLeg W t ⊗ₜ[k] 1 := fun s t => by
    induction s using TensorProduct.induction_on with
    | zero => simp
    | add p q hp hq => simp only [map_add, add_mul, hp, hq]
    | tmul a b =>
      induction t using TensorProduct.induction_on with
      | zero => simp
      | add p q hp hq => simp only [map_add, add_mul, mul_add, add_tmul, hp, hq]
      | tmul m q =>
        have e₃ : ∀ r, Λ (Algebra.TensorProduct.map (AlgHom.id k _)
              (Algebra.TensorProduct.includeLeft : U →ₐ[k] U ⊗[k] U) (a ⊗ₜ[k] b) *
            Algebra.TensorProduct.map (AlgHom.id k _)
              (Algebra.TensorProduct.includeRight : U →ₐ[k] U ⊗[k] U) (m ⊗ₜ[k] q) *
            Algebra.TensorProduct.map (AlgHom.id k _)
              (Algebra.TensorProduct.includeLeft : U →ₐ[k] U ⊗[k] U) r) =
            (a * m) ⊗ₜ[k] 1 * sandwich W (𝓡.lPlus W hW).val r *
              W.ρ (HopfAlgebra.antipode k q) ⊗ₜ[k] HopfAlgebra.antipode k b := fun r => by
          induction r using TensorProduct.induction_on with
          | zero => simp
          | add p q hp hq => simp only [map_add, add_mul, mul_add, hp, hq]
          | tmul c d =>
            have h : (a * m) ⊗ₜ[k] (1 : U) * (c ⊗ₜ[k] (1 : U) * (𝓡.lPlus W hW).val *
                (1 : Module.End k W.V) ⊗ₜ[k] HopfAlgebra.antipode k d) *
                  W.ρ (HopfAlgebra.antipode k q) ⊗ₜ[k] HopfAlgebra.antipode k b =
                (a * m * c) ⊗ₜ[k] (1 : U) * (𝓡.lPlus W hW).val *
                  W.ρ (HopfAlgebra.antipode k q) ⊗ₜ[k] HopfAlgebra.antipode k (b * d) := by
              rw [HopfAlgebra.antipode_mul_antidistrib]
              simp only [mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
              simp only [← mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
            rw [sandwich_tmul, h]
            simp only [Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
              Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.includeRight_apply,
              Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
            rfl
        rw [e₃, sandwich_lPlus]
        simp [antipodeLeg, mul_assoc]
  rw [e₁, monodromy, map_mul, 𝓡.comul_lMinus W hW, 𝓡.comul_lPlus W hW, ← mul_assoc,
    mul_assoc (Algebra.TensorProduct.map _ _ _), ← map_mul, e₂,
    FurtherTheory.RibbonCompletion.lTensor_antipode_lMinus_eq_inv]
  exact congrArg (fun g => _ * g ⊗ₜ[k] (1 : U)) (antipodeLeg_monodromy W hW)

end Hopf.RibbonCompletion
