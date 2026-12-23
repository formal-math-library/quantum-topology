/-
The matrices of the functions in Jordan's algebra of differential operators.
-/
import Canon.Lemmas.QuantumGroup.QuantumDModule.MomentFusion
import Canon.QuantumGroup.QuantumDModule.FunctionMatrix

/-!
# Laws of the matrices `F_W`

The matrices `F_W = (R₂₁)⁻¹ A_W R⁻¹` in `D_U` pass an element of `U` by the opposite coproduct
(`functionMatrix_mul`), are natural (`functionMatrix_natural`), are `1` on the trivial module
(`functionMatrix_trivial`) and multiply on tensor products without an R-matrix
(`functionMatrix_tensor`): they are the canonical matrices of the restricted dual of `U` with its
usual product.
-/

open TensorProduct QuantumDModule

namespace Hopf.RibbonCompletion.DiffOp

variable {k U : Type*} [Field k] [Ring U] [HopfAlgebra k U] (𝓡 : RibbonCompletion k U)
  [𝓡.LOperators]

/-- A matrix over `U` as a matrix over `D_U`. -/
noncomputable abbrev overU (W : FDRep k U) :
    Module.End k W.V ⊗[k] U →ₐ[k] Module.End k W.V ⊗[k] 𝓡.DiffOp :=
  Algebra.TensorProduct.map (AlgHom.id k (Module.End k W.V)) (ofU 𝓡)

/-- The matrix `F_W` as a unit. -/
noncomputable def functionUnit (W : FDRep k U) (hW : 𝓡.category W) :
    (Module.End k W.V ⊗[k] 𝓡.DiffOp)ˣ :=
  (Units.map (overU 𝓡 W).toMonoidHom (𝓡.lMinus W hW))⁻¹ * (isFusionFamily_matA 𝓡).unit W hW *
    (Units.map (overU 𝓡 W).toMonoidHom (𝓡.lPlus W hW))⁻¹

/-- The unit `F_W` is the matrix `F_W`. -/
theorem val_functionUnit (W : FDRep k U) (hW : 𝓡.category W) :
    (functionUnit 𝓡 W hW).val = functionMatrix 𝓡 W hW := rfl

/-- An element of `U` passes `F_W` by the opposite coproduct. -/
theorem functionMatrix_mul (W : FDRep k U) (hW : 𝓡.category W) (x : U) :
    functionMatrix 𝓡 W hW * ((1 : Module.End k W.V) ⊗ₜ[k] ofU 𝓡 x) =
      Algebra.TensorProduct.map W.ρ (ofU 𝓡) (TensorProduct.comm k U U (Coalgebra.comul x)) *
        functionMatrix 𝓡 W hW := by
  have ej : ∀ t : U ⊗[k] U, Algebra.TensorProduct.map W.ρ (ofU 𝓡) t =
      overU 𝓡 W (Algebra.TensorProduct.map W.ρ (AlgHom.id k U) t) := fun t => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => rfl
    | add p q hp hq => simp only [map_add, hp, hq]
  have h₁ : matA 𝓡 W hW * overU 𝓡 W ((𝓡.lPlus W hW)⁻¹).val *
      ((1 : Module.End k W.V) ⊗ₜ[k] ofU 𝓡 x) =
        Algebra.TensorProduct.map W.ρ (ofU 𝓡) (Coalgebra.comul x) *
          (matA 𝓡 W hW * overU 𝓡 W ((𝓡.lPlus W hW)⁻¹).val) :=
    (diagHom_mul_matA_inv 𝓡 W hW x).symm
  have h₂ : ((𝓡.lMinus W hW)⁻¹).val *
      Algebra.TensorProduct.map W.ρ (AlgHom.id k U) (Coalgebra.comul x) =
        Algebra.TensorProduct.map W.ρ (AlgHom.id k U)
          (TensorProduct.comm k U U (Coalgebra.comul x)) * ((𝓡.lMinus W hW)⁻¹).val := by
    rw [Units.inv_mul_eq_iff_eq_mul, ← mul_assoc, Units.eq_mul_inv_iff_mul_eq]
    exact (𝓡.lMinus_comul W hW x).symm
  change overU 𝓡 W ((𝓡.lMinus W hW)⁻¹).val * matA 𝓡 W hW *
    overU 𝓡 W ((𝓡.lPlus W hW)⁻¹).val * _ = _ * (overU 𝓡 W ((𝓡.lMinus W hW)⁻¹).val *
      matA 𝓡 W hW * overU 𝓡 W ((𝓡.lPlus W hW)⁻¹).val)
  rw [mul_assoc, mul_assoc, ← mul_assoc (matA 𝓡 W hW), h₁, ej, ej, ← mul_assoc, ← map_mul, h₂,
    map_mul]
  simp only [mul_assoc]

/-- The matrix `F_W` of the trivial module is `1`. -/
theorem functionMatrix_trivial : functionMatrix 𝓡 (FDRep.trivial k U) 𝓡.trivial_mem = 1 := by
  have h₁ : (𝓡.lPlus (FDRep.trivial k U) 𝓡.trivial_mem)⁻¹ = 1 :=
    inv_eq_one.2 (Units.ext (𝓡.lPlus_trivial 𝓡.trivial_mem))
  have h₂ : (𝓡.lMinus (FDRep.trivial k U) 𝓡.trivial_mem)⁻¹ = 1 :=
    inv_eq_one.2 (Units.ext (𝓡.lMinus_trivial 𝓡.trivial_mem))
  rw [functionMatrix, h₁, h₂, (isFusionFamily_matA 𝓡).trivial, Units.val_one, map_one, mul_one,
    mul_one]

/-- The matrices `F_W` are natural. -/
theorem functionMatrix_natural (V W : FDRep k U) (hV : 𝓡.category V) (hW : 𝓡.category W)
    (f : V.V →ₗ[k] W.V) (hf : IsRepHom V.ρ W.ρ f) :
    (LinearMap.llcomp k V.V V.V W.V f).rTensor 𝓡.DiffOp (functionMatrix 𝓡 V hV) =
      (LinearMap.lcomp k W.V f).rTensor 𝓡.DiffOp (functionMatrix 𝓡 W hW) := by
  have e : ∀ {s : Module.End k V.V ⊗[k] U} {t : Module.End k W.V ⊗[k] U}, Intertwines f s t →
      Intertwines f (overU 𝓡 V s) (overU 𝓡 W t) := fun {s t} h => by
    have h' := congrArg ((ofU 𝓡).toLinearMap.lTensor (V.V →ₗ[k] W.V)) h
    rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, LinearMap.lTensor_comp_rTensor,
      LinearMap.lTensor_comp_rTensor, ← LinearMap.rTensor_comp_lTensor,
      ← LinearMap.rTensor_comp_lTensor] at h'
    exact h'
  have h₁ : Intertwines f (𝓡.lPlus V hV).val (𝓡.lPlus W hW).val := 𝓡.lPlus_natural V W hV hW f hf
  have h₂ : Intertwines f (𝓡.lMinus V hV).val (𝓡.lMinus W hW).val :=
    𝓡.lMinus_natural V W hV hW f hf
  have h₃ : Intertwines f (matA 𝓡 V hV) (matA 𝓡 W hW) :=
    (isFusionFamily_matA 𝓡).natural V W hV hW f hf
  exact ((e h₂.inv).mul h₃).mul (e h₁.inv)

variable (V W : FDRep k U) (hV : 𝓡.category V) (hW : 𝓡.category W)

/-- `A_W R⁻¹` passes the L-operator of another module. -/
private theorem secondLeg_mul_lPlus :
    firstLeg k V.V W.V 𝓡.DiffOp (overU 𝓡 V (𝓡.lPlus V hV).val) *
        (𝓡.rMatrix V W hV hW).val ⊗ₜ[k] 1 *
        secondLeg k V.V W.V 𝓡.DiffOp (matA 𝓡 W hW * overU 𝓡 W ((𝓡.lPlus W hW)⁻¹).val) =
      secondLeg k V.V W.V 𝓡.DiffOp (matA 𝓡 W hW * overU 𝓡 W ((𝓡.lPlus W hW)⁻¹).val) *
        firstLeg k V.V W.V 𝓡.DiffOp (overU 𝓡 V (𝓡.lPlus V hV).val) := by
  have h := spreadLeg_mul_lastLegs (B' := Module.End k V.V) W.ρ (ofU 𝓡)
    (diagHom_mul_matA_inv 𝓡 W hW) (𝓡.lPlus V hV).val
  rw [spreadLeg_lPlus] at h
  have h' := congrArg (Algebra.TensorProduct.map
    (Module.endTensorEndAlgHom (R := k) (S := k) (A := k)) (AlgHom.id k 𝓡.DiffOp)) h
  simp only [map_mul (Algebra.TensorProduct.map
    (Module.endTensorEndAlgHom (R := k) (S := k) (A := k)) (AlgHom.id k 𝓡.DiffOp)),
    (map_lastLegs_outerLeg V W).1, (map_lastLegs_outerLeg V W).2] at h'
  rw [𝓡.rMatrix_eq V W hV hW]
  exact h'

/-- `A_V R⁻¹` passes the L-operator `(ρ_W ⊗ id) R₂₁` of another module. -/
private theorem firstLeg_mul_lMinus :
    (𝓡.rMatrix V W hV hW).val ⊗ₜ[k] 1 *
        secondLeg k V.V W.V 𝓡.DiffOp (overU 𝓡 W (𝓡.lMinus W hW).val) *
        firstLeg k V.V W.V 𝓡.DiffOp (matA 𝓡 V hV * overU 𝓡 V ((𝓡.lPlus V hV)⁻¹).val) =
      firstLeg k V.V W.V 𝓡.DiffOp (matA 𝓡 V hV * overU 𝓡 V ((𝓡.lPlus V hV)⁻¹).val) *
        secondLeg k V.V W.V 𝓡.DiffOp (overU 𝓡 W (𝓡.lMinus W hW).val) := by
  have h := spreadLeg_mul_lastLegs (B' := Module.End k W.V) V.ρ (ofU 𝓡)
    (diagHom_mul_matA_inv 𝓡 V hV) (𝓡.lMinus W hW).val
  rw [spreadLeg_lMinus] at h
  have h' := congrArg (Algebra.TensorProduct.map
    (Module.endTensorEndAlgHom (R := k) (S := k) (A := k)) (AlgHom.id k 𝓡.DiffOp)) h
  simp only [map_mul (Algebra.TensorProduct.map
    (Module.endTensorEndAlgHom (R := k) (S := k) (A := k)) (AlgHom.id k 𝓡.DiffOp)),
    (map_lastLegs_outerLeg W V).1, (map_lastLegs_outerLeg W V).2] at h'
  have h'' := congrArg (conjLeg 𝓡.DiffOp (TensorProduct.comm k W.V V.V)) h'
  simp only [map_mul (conjLeg 𝓡.DiffOp (TensorProduct.comm k W.V V.V)),
    conjLeg_comm_firstLeg, conjLeg_comm_secondLeg] at h''
  rw [𝓡.rMatrix_eq V W hV hW, 𝓡.lPlus_lMinus V W hV hW]
  exact h''

/-- The computation in a group behind `functionMatrix_tensor`. -/
private theorem function_word {G : Type*} [Group G] {a₁ a₂ a₁₂ l₁ l₂ p₁ p₂ r : G}
    (hf : a₁ * r * a₂ = r * a₁₂) (h₁ : p₁ * r * (a₂ * p₂⁻¹) = a₂ * p₂⁻¹ * p₁)
    (h₂ : r * l₂ * (a₁ * p₁⁻¹) = a₁ * p₁⁻¹ * l₂) :
    (l₂ * l₁)⁻¹ * a₁₂ * (p₁ * p₂)⁻¹ = l₁⁻¹ * a₁ * p₁⁻¹ * (l₂⁻¹ * a₂ * p₂⁻¹) := by
  have e : r * a₂ * p₂⁻¹ * p₁⁻¹ = p₁⁻¹ * (a₂ * p₂⁻¹) := by
    rw [eq_inv_mul_iff_mul_eq, ← mul_inv_eq_of_eq_mul h₁]
    group
  have e' : r⁻¹ * (a₁ * p₁⁻¹) = l₂ * (a₁ * p₁⁻¹) * l₂⁻¹ := by
    rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, eq_mul_inv_iff_mul_eq, ← h₂, mul_assoc]
  calc (l₂ * l₁)⁻¹ * a₁₂ * (p₁ * p₂)⁻¹
      = l₁⁻¹ * l₂⁻¹ * r⁻¹ * (r * a₁₂) * p₂⁻¹ * p₁⁻¹ := by group
    _ = l₁⁻¹ * l₂⁻¹ * r⁻¹ * a₁ * (r * a₂ * p₂⁻¹ * p₁⁻¹) := by rw [← hf]; group
    _ = l₁⁻¹ * l₂⁻¹ * (r⁻¹ * (a₁ * p₁⁻¹)) * (a₂ * p₂⁻¹) := by rw [e]; group
    _ = _ := by rw [e']; group

/-- **The matrices `F_W` multiply on tensor products.** -/
theorem functionMatrix_tensor :
    functionMatrix 𝓡 (V.tensor W) (𝓡.tensor_mem V W hV hW) =
      firstLeg k V.V W.V 𝓡.DiffOp (functionMatrix 𝓡 V hV) *
        secondLeg k V.V W.V 𝓡.DiffOp (functionMatrix 𝓡 W hW) := by
  have ha := isFusionFamily_matA 𝓡
  have e₁ : ∀ t : Module.End k V.V ⊗[k] U, overU 𝓡 (V.tensor W) (firstLeg k V.V W.V U t) =
      firstLeg k V.V W.V 𝓡.DiffOp (overU 𝓡 V t) := fun t => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul f x => rfl
    | add p q hp hq => simp only [map_add, hp, hq]
  have e₂ : ∀ t : Module.End k W.V ⊗[k] U, overU 𝓡 (V.tensor W) (secondLeg k V.V W.V U t) =
      secondLeg k V.V W.V 𝓡.DiffOp (overU 𝓡 W t) := fun t => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul f x => rfl
    | add p q hp hq => simp only [map_add, hp, hq]
  let f₁ := (firstLeg k V.V W.V 𝓡.DiffOp).toMonoidHom
  let f₂ := (secondLeg k V.V W.V 𝓡.DiffOp).toMonoidHom
  let i : ∀ W : FDRep k U, (Module.End k W.V ⊗[k] U)ˣ →* (Module.End k W.V ⊗[k] 𝓡.DiffOp)ˣ :=
    fun W => Units.map (overU 𝓡 W).toMonoidHom
  have hl : i (V.tensor W) (𝓡.lMinus (V.tensor W) (𝓡.tensor_mem V W hV hW)) =
      Units.map f₂ (i W (𝓡.lMinus W hW)) * Units.map f₁ (i V (𝓡.lMinus V hV)) :=
    Units.ext ((congrArg (overU 𝓡 (V.tensor W)) (𝓡.lMinus_tensor V W hV hW)).trans
      ((map_mul _ _ _).trans (congrArg₂ (· * ·) (e₂ _) (e₁ _))))
  have hp : i (V.tensor W) (𝓡.lPlus (V.tensor W) (𝓡.tensor_mem V W hV hW)) =
      Units.map f₁ (i V (𝓡.lPlus V hV)) * Units.map f₂ (i W (𝓡.lPlus W hW)) :=
    Units.ext ((congrArg (overU 𝓡 (V.tensor W)) (𝓡.lPlus_tensor V W hV hW)).trans
      ((map_mul _ _ _).trans (congrArg₂ (· * ·) (e₁ _) (e₂ _))))
  have key := function_word (a₁ := Units.map f₁ (ha.unit V hV)) (a₂ := Units.map f₂ (ha.unit W hW))
    (a₁₂ := ha.unit (V.tensor W) (𝓡.tensor_mem V W hV hW))
    (l₁ := Units.map f₁ (i V (𝓡.lMinus V hV))) (l₂ := Units.map f₂ (i W (𝓡.lMinus W hW)))
    (p₁ := Units.map f₁ (i V (𝓡.lPlus V hV))) (p₂ := Units.map f₂ (i W (𝓡.lPlus W hW)))
    (r := scalarUnit 𝓡.DiffOp (𝓡.rMatrix V W hV hW))
    (Units.ext (ha.fusion V W hV hW))
    (Units.ext ((congrArg _ (map_mul f₂ _ _).symm).trans
      ((secondLeg_mul_lPlus 𝓡 V W hV hW).trans (congrArg (· * _) (map_mul f₂ _ _)))))
    (Units.ext ((congrArg _ (map_mul f₁ _ _).symm).trans
      ((firstLeg_mul_lMinus 𝓡 V W hV hW).trans (congrArg (· * _) (map_mul f₁ _ _)))))
  have h : functionUnit 𝓡 (V.tensor W) (𝓡.tensor_mem V W hV hW) =
      Units.map f₁ (functionUnit 𝓡 V hV) * Units.map f₂ (functionUnit 𝓡 W hW) := by
    change (i _ _)⁻¹ * _ * (i _ _)⁻¹ = _
    rw [hl, hp, key]
    simp only [functionUnit, map_mul, map_inv]
    rfl
  exact congrArg Units.val h

end Hopf.RibbonCompletion.DiffOp
