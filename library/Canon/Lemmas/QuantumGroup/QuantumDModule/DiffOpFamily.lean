/-
The canonical matrices of Jordan's algebra of differential operators.
-/
import Canon.QuantumGroup.QuantumDModule.DiffOp
import Canon.Lemmas.QuantumGroup.QuantumDModule.CanonicalMatrix
import Canon.Lemmas.QuantumGroup.QuantumDModule.CrossedFamily
import Canon.Lemmas.QuantumGroup.QuantumDModule.MonodromyFamily
import Canon.Lemmas.QuantumGroup.QuantumDModule.MonodromyRelations

/-!
# The canonical matrices of `D_U`

In Jordan's algebra `D_U` the matrices `A_W` and `B_W = (ρ_W ⊗ id)(R₂₁ R)` are fusion families
(`isFusionFamily_matA`, `isFusionFamily_matB`) with the cross relation
`R₂₁ B₁ R₁₂ A₂ = A₂ R₂₁ B₁ R₂₁⁻¹` (`isCrossed_matA_matB`): the rule for moving `U` past `A_W`
says that `A_W L⁻¹` intertwines the action on the last factor with the diagonal one, `L` being
the L-operator of `W`.
-/

open TensorProduct QuantumDModule

namespace Hopf.RibbonCompletion

variable {k U : Type*} [Field k] [Ring U] [HopfAlgebra k U]

namespace DiffOp

variable (𝓡 : RibbonCompletion k U) [𝓡.LOperators]

/-- The inclusion of `U` in `D_U`. -/
noncomputable def ofU : U →ₐ[k] 𝓡.DiffOp :=
  AlgHom.ofLinearMap ((proj 𝓡).toLinearMap ∘ₗ generatorU 𝓡)
    ((RingQuot.mkAlgHom_rel (s := Rel 𝓡) k (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))).trans (map_one _))
    fun x y => (RingQuot.mkAlgHom_rel (s := Rel 𝓡) k
      (Or.inr (Or.inr (Or.inr (Or.inl ⟨x, y, rfl, rfl⟩))))).symm.trans (map_mul _ _ _)

/-- The projection to `D_U` on matrices. -/
noncomputable def projMatrix (E : Type*) [AddCommGroup E] [Module k E] :
    Module.End k E ⊗[k] TensorAlgebra k (𝓡.coefficientSpace × U) →ₐ[k]
      Module.End k E ⊗[k] 𝓡.DiffOp :=
  Algebra.TensorProduct.map (AlgHom.id k _) (proj 𝓡)

/-- Relations between all entries give an equation of matrices. -/
theorem projMatrix_eq_of_rel {E : Type*} [AddCommGroup E] [Module k E] [FiniteDimensional k E]
    {s t : Module.End k E ⊗[k] TensorAlgebra k (𝓡.coefficientSpace × U)}
    (h : ∀ ω, Rel 𝓡 (entry _ ω s) (entry _ ω t)) : projMatrix 𝓡 E s = projMatrix 𝓡 E t :=
  lid_rTensor_ext fun ω => by
    change TensorProduct.lid k _ (ω.rTensor _ ((proj 𝓡).toLinearMap.lTensor _ s)) =
      TensorProduct.lid k _ (ω.rTensor _ ((proj 𝓡).toLinearMap.lTensor _ t))
    rw [lid_rTensor_lTensor, lid_rTensor_lTensor]
    exact RingQuot.mkAlgHom_rel k (h ω)

/-- The matrix `B_W` is the monodromy in `D_U`. -/
theorem matB_eq (W : FDRep k U) (hW : 𝓡.category W) :
    matB 𝓡 W hW = Algebra.TensorProduct.map (AlgHom.id k _) (ofU 𝓡) (𝓡.monodromy W hW) := rfl

/-- The family `B_W` is a fusion family. -/
theorem isFusionFamily_matB : 𝓡.IsFusionFamily (matB 𝓡) :=
  (isFusionFamily_monodromy 𝓡).map (ofU 𝓡)

variable (V W : FDRep k U) (hV : 𝓡.category V) (hW : 𝓡.category W)

/-- The family `A_W` is a fusion family. -/
theorem isFusionFamily_matA : 𝓡.IsFusionFamily (matA 𝓡) where
  trivial := (projMatrix_eq_of_rel 𝓡 (t := 1) fun ω => Or.inl ⟨ω, rfl, rfl⟩).trans (map_one _)
  natural V W hV hW f hf := by
    have e : ∀ (W : FDRep k U) (hW : 𝓡.category W), matA 𝓡 W hW =
        ((proj 𝓡).toLinearMap ∘ₗ TensorAlgebra.ι k ∘ₗ LinearMap.inl k _ _).lTensor _
          (𝓡.canonicalElement W hW) :=
      fun W hW => (LinearMap.lTensor_comp_apply _ _ _ _).symm
    rw [e, e]
    exact 𝓡.canonicalElement_natural _ V W hV hW f hf
  fusion V W hV hW := by
    have e₀ : ∀ T : Module.End k (V.V ⊗[k] W.V),
        projMatrix 𝓡 (V.V ⊗[k] W.V) (T ⊗ₜ[k] 1) = T ⊗ₜ[k] 1 := fun T => by
      rw [projMatrix, Algebra.TensorProduct.map_tmul, map_one, AlgHom.id_apply]
    have e₁ : ∀ t, projMatrix 𝓡 (V.V ⊗[k] W.V) (firstLeg k V.V W.V _ t) =
        firstLeg k V.V W.V _ (projMatrix 𝓡 V.V t) := fun t => by
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul f x => rfl
      | add p q hp hq => simp only [map_add, hp, hq]
    have e₂ : ∀ t, projMatrix 𝓡 (V.V ⊗[k] W.V) (secondLeg k V.V W.V _ t) =
        secondLeg k V.V W.V _ (projMatrix 𝓡 W.V t) := fun t => by
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul f x => rfl
      | add p q hp hq => simp only [map_add, hp, hq]
    have h := projMatrix_eq_of_rel 𝓡 fun ω =>
      Or.inr (Or.inl ⟨V, W, hV, hW, ω, rfl, rfl⟩)
    simp only [map_mul, e₁, e₂, e₀] at h
    exact h

/-- The L-operator of `W` in `D_U`. -/
private noncomputable def loopUnitL : (Module.End k W.V ⊗[k] 𝓡.DiffOp)ˣ :=
  Units.map (Algebra.TensorProduct.map (AlgHom.id k (Module.End k W.V)) (ofU 𝓡)).toMonoidHom
    (𝓡.lPlus W hW)

/-- The moving rule in `D_U`: `(1 ⊗ x) A_W = ∑ (ρ(S x₁) ⊗ 1) A_W L⁻¹ (1 ⊗ x₂) L`. -/
private theorem one_tmul_mul_matA (x : U) :
    ((1 : Module.End k W.V) ⊗ₜ[k] ofU 𝓡 x) * matA 𝓡 W hW =
      TensorProduct.lift ((LinearMap.mul k _).compl₁₂
        ((LinearMap.mulRight k (matA 𝓡 W hW)) ∘ₗ
          (TensorProduct.mk k _ _).flip 1 ∘ₗ W.ρ.toLinearMap ∘ₗ HopfAlgebra.antipode k)
        (LinearMap.mulLeft k ((loopUnitL 𝓡 W hW)⁻¹).val ∘ₗ
          LinearMap.mulRight k (loopUnitL 𝓡 W hW).val ∘ₗ
          (TensorProduct.mk k (Module.End k W.V) 𝓡.DiffOp 1) ∘ₗ (ofU 𝓡).toLinearMap))
        (Coalgebra.comul x) := by
  have h := projMatrix_eq_of_rel 𝓡 fun ω =>
    Or.inr (Or.inr (Or.inr (Or.inr ⟨W, hW, x, ω, rfl, rfl⟩)))
  rw [map_mul] at h
  refine h.trans ?_
  generalize (Coalgebra.comul x : U ⊗[k] U) = t
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a y =>
    have eU : ∀ s : Module.End k W.V ⊗[k] U,
        projMatrix 𝓡 W.V ((generatorU 𝓡).lTensor _ s) =
          Algebra.TensorProduct.map (AlgHom.id k _) (ofU 𝓡) s := fun s => by
      induction s using TensorProduct.induction_on with
      | zero => simp
      | tmul f u => rfl
      | add p q hp hq => simp only [map_add, hp, hq]
    simp only [moveRight, TensorProduct.lift.tmul, LinearMap.compl₁₂_apply, LinearMap.comp_apply,
      LinearMap.mul_apply', LinearMap.mulLeft_apply, LinearMap.mulRight_apply, map_mul, eU]
    refine congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ rfl) ?_
    · change Algebra.TensorProduct.map _ _ _ = _
      rw [LinearMap.flip_apply, TensorProduct.mk_apply, LinearMap.flip_apply,
        TensorProduct.mk_apply, Algebra.TensorProduct.map_tmul, map_one]
      rfl
    · rfl
  | add p q hp hq => simp only [map_add, hp, hq]

/-- `A_W L⁻¹` intertwines the action on the last factor with the diagonal one. -/
theorem diagHom_mul_matA_inv (x : U) :
    diagHom k W.ρ (ofU 𝓡) x * (matA 𝓡 W hW * ((loopUnitL 𝓡 W hW)⁻¹).val) =
      matA 𝓡 W hW * ((loopUnitL 𝓡 W hW)⁻¹).val * ((1 : Module.End k W.V) ⊗ₜ[k] ofU 𝓡 x) := by
  set P := matA 𝓡 W hW * ((loopUnitL 𝓡 W hW)⁻¹).val with hP
  let Φ : U ⊗[k] U →ₗ[k] Module.End k W.V ⊗[k] 𝓡.DiffOp :=
    TensorProduct.lift ((LinearMap.mul k _).compl₁₂
      (LinearMap.mulRight k P ∘ₗ (TensorProduct.mk k _ _).flip 1 ∘ₗ W.ρ.toLinearMap)
      ((TensorProduct.mk k (Module.End k W.V) 𝓡.DiffOp 1) ∘ₗ (ofU 𝓡).toLinearMap))
  have hΦ : ∀ a y, Φ (a ⊗ₜ[k] y) =
      (W.ρ a ⊗ₜ[k] 1) * P * ((1 : Module.End k W.V) ⊗ₜ[k] ofU 𝓡 y) := fun _ _ => rfl
  -- the moving rule after cancelling `L` on the right
  have step : ∀ y, ((1 : Module.End k W.V) ⊗ₜ[k] ofU 𝓡 y) * P =
      Φ ((HopfAlgebra.antipode k (A := U)).rTensor U (Coalgebra.comul y)) := by
    intro y
    rw [hP, ← mul_assoc, one_tmul_mul_matA 𝓡 W hW y]
    generalize (Coalgebra.comul y : U ⊗[k] U) = t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      simp [hΦ, hP, mul_assoc]
    | add p q hp hq => simp only [map_add, add_mul, hp, hq]
  let Ψ : U ⊗[k] (U ⊗[k] U) →ₗ[k] Module.End k W.V ⊗[k] 𝓡.DiffOp :=
    TensorProduct.lift ((LinearMap.mul k _).compl₁₂
      ((TensorProduct.mk k _ _).flip 1 ∘ₗ W.ρ.toLinearMap)
      (Φ ∘ₗ (HopfAlgebra.antipode k (A := U)).rTensor U))
  have hl : diagHom k W.ρ (ofU 𝓡) x * P =
      Ψ ((Coalgebra.comul (R := k) (A := U)).lTensor U (Coalgebra.comul x)) := by
    change Algebra.TensorProduct.map W.ρ (ofU 𝓡) (Coalgebra.comul x) * P = _
    generalize (Coalgebra.comul x : U ⊗[k] U) = t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      simp only [LinearMap.lTensor_tmul, Ψ, TensorProduct.lift.tmul, LinearMap.compl₁₂_apply,
        LinearMap.comp_apply, LinearMap.mul_apply', Algebra.TensorProduct.map_tmul, ← step]
      simp [hP, ← mul_assoc, AlgHom.toLinearMap_apply]
    | add p q hp hq => simp only [map_add, add_mul, hp, hq]
  rw [hl, show ((Coalgebra.comul (R := k) (A := U)).lTensor U (Coalgebra.comul x)) = _ from
    (LinearMap.congr_fun Coalgebra.coassoc x).symm, LinearMap.comp_apply, LinearMap.comp_apply]
  have e : ∀ t : U ⊗[k] U, Ψ (TensorProduct.assoc k U U U
      ((Coalgebra.comul (R := k) (A := U)).rTensor U t)) =
      Φ ((1 : U) ⊗ₜ[k] (TensorProduct.lid k U ((Coalgebra.counit (R := k)).rTensor U t))) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a c =>
      have e' : ∀ s : U ⊗[k] U, Ψ (TensorProduct.assoc k U U U (s ⊗ₜ[k] c)) =
          Φ (LinearMap.mul' k U ((HopfAlgebra.antipode k).lTensor U s) ⊗ₜ[k] c) := by
        intro s
        induction s using TensorProduct.induction_on with
        | zero => simp
        | tmul u v => simp [Ψ, hΦ, ← mul_assoc]
        | add p q hp hq => simp only [add_tmul, map_add, hp, hq]
      simp [e', HopfAlgebra.mul_antipode_lTensor_comul_apply, Algebra.algebraMap_eq_smul_one,
        smul_tmul]
    | add p q hp hq => simp only [map_add, tmul_add, hp, hq]
  rw [LinearEquiv.coe_coe, e, Coalgebra.rTensor_counit_comul, TensorProduct.lid_tmul, one_smul,
    hΦ, map_one, ← Algebra.TensorProduct.one_def, one_mul]

section Cross

variable {B : Type*} [Ring B] [Algebra k B]

/-- `(id ⊗ Δ) R = R₁₃ R₁₂` spread over two algebras. -/
theorem spreadLeg_lPlus {X : Type*} [Ring X] [Algebra k X] (π : U →ₐ[k] B) (σ : U →ₐ[k] X) :
    spreadLeg k (Module.End k V.V) π σ (𝓡.lPlus V hV).val =
      outerLeg k (Module.End k V.V) B X
          (Algebra.TensorProduct.map (AlgHom.id k _) σ (𝓡.lPlus V hV).val) *
        firstLegs k (Module.End k V.V) B X
          (Algebra.TensorProduct.map (AlgHom.id k _) π (𝓡.lPlus V hV).val) := by
  let Θ : Module.End k V.V ⊗[k] (U ⊗[k] U) →ₐ[k] (Module.End k V.V ⊗[k] B) ⊗[k] X :=
    (Algebra.TensorProduct.assoc k k k (Module.End k V.V) B X).symm.toAlgHom.comp
      (Algebra.TensorProduct.map (AlgHom.id k _) (Algebra.TensorProduct.map π σ))
  have e : ∀ t, spreadLeg k (Module.End k V.V) π σ t =
      Θ (Algebra.TensorProduct.map (AlgHom.id k _) (Bialgebra.comulAlgHom k U) t) := fun t => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul f u => rfl
    | add p q hp hq => simp only [map_add, hp, hq]
  rw [e, 𝓡.comul_lPlus V hV, map_mul]
  congr 1 <;>
    (generalize (𝓡.lPlus V hV).val = t
     induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul f u => simp [Θ, outerLeg, firstLegs]
      | add p q hp hq => simp only [map_add, hp, hq])

/-- `(Δ ⊗ id) R = R₁₃ R₂₃` spread over two algebras. -/
theorem spreadLeg_lMinus {X : Type*} [Ring X] [Algebra k X] (π : U →ₐ[k] B) (σ : U →ₐ[k] X) :
    spreadLeg k (Module.End k V.V) π σ (𝓡.lMinus V hV).val =
      firstLegs k (Module.End k V.V) B X
          (Algebra.TensorProduct.map (AlgHom.id k _) π (𝓡.lMinus V hV).val) *
        outerLeg k (Module.End k V.V) B X
          (Algebra.TensorProduct.map (AlgHom.id k _) σ (𝓡.lMinus V hV).val) := by
  let Θ : Module.End k V.V ⊗[k] (U ⊗[k] U) →ₐ[k] (Module.End k V.V ⊗[k] B) ⊗[k] X :=
    (Algebra.TensorProduct.assoc k k k (Module.End k V.V) B X).symm.toAlgHom.comp
      (Algebra.TensorProduct.map (AlgHom.id k _) (Algebra.TensorProduct.map π σ))
  have e : ∀ t, spreadLeg k (Module.End k V.V) π σ t =
      Θ (Algebra.TensorProduct.map (AlgHom.id k _) (Bialgebra.comulAlgHom k U) t) := fun t => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul f u => rfl
    | add p q hp hq => simp only [map_add, hp, hq]
  rw [e, 𝓡.comul_lMinus V hV, map_mul]
  congr 1 <;>
    (generalize (𝓡.lMinus V hV).val = t
     induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul f u => simp [Θ, outerLeg, firstLegs]
      | add p q hp hq => simp only [map_add, hp, hq])

/-- A tensor `End V ⊗ U` with its second leg on `W`, as an endomorphism of `V ⊗ W`. -/
theorem endTensorEnd_map_id (t : Module.End k V.V ⊗[k] U) :
    Module.endTensorEndAlgHom (R := k) (S := k) (A := k)
      (Algebra.TensorProduct.map (AlgHom.id k _) W.ρ t) = actOn k V.V U W.ρ t := rfl

/-- The two L-operators give the same matrix on a pair of modules. -/
theorem comm_map_lPlus :
    Algebra.TensorProduct.comm k (Module.End k W.V) (Module.End k V.V)
        (Algebra.TensorProduct.map (AlgHom.id k _) V.ρ (𝓡.lPlus W hW).val) =
      Algebra.TensorProduct.map (AlgHom.id k _) W.ρ (𝓡.lMinus V hV).val := by
  apply (homTensorHomEquiv k V.V W.V V.V W.V).injective
  rw [homTensorHomEquiv_apply, homTensorHomEquiv_apply]
  change Module.endTensorEndAlgHom (R := k) (S := k) (A := k) _ =
    Module.endTensorEndAlgHom (R := k) (S := k) (A := k) _
  rw [endTensorEnd_map_id, ← 𝓡.rMatrixSwap_eq V W hV hW]
  refine Eq.trans ?_
    (congrArg (TensorProduct.comm k W.V V.V).conj (𝓡.rMatrix_eq W V hW hV)).symm
  generalize (𝓡.lPlus W hW).val = t
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul g u =>
    exact TensorProduct.ext' fun v w => by
      simp [actOn, Module.endTensorEndAlgHom_apply, LinearEquiv.conj_apply]
  | add p q hp hq => simp only [map_add, hp, hq]

/-- The diagonal action commutes with the monodromy in `D_U`. -/
theorem commute_diagHom_monodromy (u : U) :
    Commute (diagHom k V.ρ (ofU 𝓡) u) (Algebra.TensorProduct.map (AlgHom.id k _) (ofU 𝓡)
      ((𝓡.lMinus V hV).val * (𝓡.lPlus V hV).val)) := by
  have e : diagHom k V.ρ (ofU 𝓡) u = Algebra.TensorProduct.map (AlgHom.id k _) (ofU 𝓡)
      (Algebra.TensorProduct.map V.ρ (AlgHom.id k U) (Coalgebra.comul u)) := by
    change Algebra.TensorProduct.map V.ρ (ofU 𝓡) (Coalgebra.comul u) = _
    generalize (Coalgebra.comul u : U ⊗[k] U) = t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => rfl
    | add p q hp hq => simp only [map_add, hp, hq]
  rw [e]
  exact (commute_monodromy_comul V hV u).map _

/-- Legs of three algebras on a tensor product of two modules. -/
theorem map_lastLegs_outerLeg {X : Type*} [Ring X] [Algebra k X] :
    (∀ t : Module.End k W.V ⊗[k] X, Algebra.TensorProduct.map
        (Module.endTensorEndAlgHom (R := k) (S := k) (A := k)) (AlgHom.id k X)
          (lastLegs k (Module.End k V.V) (Module.End k W.V) X t) = secondLeg k V.V W.V X t) ∧
      ∀ t : Module.End k V.V ⊗[k] X, Algebra.TensorProduct.map
        (Module.endTensorEndAlgHom (R := k) (S := k) (A := k)) (AlgHom.id k X)
          (outerLeg k (Module.End k V.V) (Module.End k W.V) X t) = firstLeg k V.V W.V X t := by
  refine ⟨fun t => ?_, fun t => ?_⟩ <;>
    (induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul f x => rfl
      | add p q hp hq => simp only [map_add, hp, hq])

/-- The cross relation before dividing by `R₂₁`. -/
private theorem cross_aux :
    (𝓡.rMatrixSwap V W hV hW).val ⊗ₜ[k] (1 : 𝓡.DiffOp) *
        firstLeg k V.V W.V 𝓡.DiffOp (matB 𝓡 V hV) * (𝓡.rMatrix V W hV hW).val ⊗ₜ[k] 1 *
        secondLeg k V.V W.V 𝓡.DiffOp (matA 𝓡 W hW) * (𝓡.rMatrixSwap V W hV hW).val ⊗ₜ[k] 1 =
      secondLeg k V.V W.V 𝓡.DiffOp (matA 𝓡 W hW) * (𝓡.rMatrixSwap V W hV hW).val ⊗ₜ[k] 1 *
        firstLeg k V.V W.V 𝓡.DiffOp (matB 𝓡 V hV) := by
  have key := monodromy_cross (π := W.ρ) (σ := ofU 𝓡) (π' := V.ρ)
    (spreadLeg_lPlus 𝓡 V hV W.ρ (ofU 𝓡)) (spreadLeg_lMinus 𝓡 V hV W.ρ (ofU 𝓡))
    (spreadLeg_lPlus 𝓡 W hW V.ρ (ofU 𝓡)) (comm_map_lPlus 𝓡 V W hV hW)
    (commute_diagHom_monodromy 𝓡 V hV) (diagHom_mul_matA_inv 𝓡 W hW)
  have ePL : matA 𝓡 W hW * ((loopUnitL 𝓡 W hW)⁻¹).val *
      Algebra.TensorProduct.map (AlgHom.id k _) (ofU 𝓡) (𝓡.lPlus W hW).val = matA 𝓡 W hW :=
    (mul_assoc _ _ _).trans
      ((congrArg (matA 𝓡 W hW * ·) (loopUnitL 𝓡 W hW).inv_mul).trans (mul_one _))
  rw [ePL] at key
  have h := congrArg (Algebra.TensorProduct.map
    (Module.endTensorEndAlgHom (R := k) (S := k) (A := k)) (AlgHom.id k 𝓡.DiffOp)) key
  rw [𝓡.rMatrixSwap_eq V W hV hW, 𝓡.rMatrix_eq V W hV hW, matB_eq]
  have e₁ : ∀ t, Algebra.TensorProduct.map
      (Module.endTensorEndAlgHom (R := k) (S := k) (A := k)) (AlgHom.id k 𝓡.DiffOp)
        (firstLegs k (Module.End k V.V) (Module.End k W.V) 𝓡.DiffOp
          (Algebra.TensorProduct.map (AlgHom.id k _) W.ρ t)) =
      actOn k V.V U W.ρ t ⊗ₜ[k] 1 := fun t => rfl
  simp only [map_mul (Algebra.TensorProduct.map
    (Module.endTensorEndAlgHom (R := k) (S := k) (A := k)) (AlgHom.id k 𝓡.DiffOp)), e₁,
    (map_lastLegs_outerLeg V W).1, (map_lastLegs_outerLeg V W).2] at h
  exact h

/-- **The cross relation** of the canonical matrices of `D_U`. -/
theorem isCrossed_matA_matB : 𝓡.IsCrossed (matA 𝓡) (matB 𝓡) := by
  intro V W hV hW
  have hs : (𝓡.rMatrixSwap V W hV hW).val ⊗ₜ[k] (1 : 𝓡.DiffOp) *
      ((𝓡.rMatrixSwap V W hV hW)⁻¹).val ⊗ₜ[k] 1 = 1 := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, Units.mul_inv, one_mul]
    rfl
  have h := congrArg (· * (((𝓡.rMatrixSwap V W hV hW)⁻¹).val ⊗ₜ[k] (1 : 𝓡.DiffOp)))
    (cross_aux 𝓡 V W hV hW)
  simp only [mul_assoc, hs, mul_one] at h ⊢
  exact h

end Cross

end DiffOp

end Hopf.RibbonCompletion
