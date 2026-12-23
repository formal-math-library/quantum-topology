/-
The matrix of the quantum moment map on a tensor product of modules.
-/
import Canon.Lemmas.QuantumGroup.EllipticTowerSites
import Canon.Lemmas.QuantumGroup.QuantumDModule.CounitLeg
import Canon.Lemmas.StatementNotions.JosephLetzter.RossoImage
import Canon.QuantumGroup.QuantumDModule.Operators

/-!
# The moment map in matrix form

Let `U'` act on a module `M` over `D_q(U)` so that `(ρ_W ⊗ id)(R₂₁ R)` acts as the matrix
`μ = ν² B A⁻¹ B⁻¹ A`.  On an invariant vector `z` of `Z ⊗ M` the operator `R₂₁ μ₁ R₁₂` on
`W ⊗ (Z ⊗ M)` is `1` (`momentOperator_apply_of_mem`), for every module `W` of the class.
-/

open TensorProduct

namespace Hopf.RibbonCompletion

variable {k U : Type*} [Field k] [Ring U] [HopfAlgebra k U] {𝓡 : RibbonCompletion k U}
  {X : Type*} [Ring X] [Algebra k X]

section Sites

variable (W P V : FDRep k U) {M : Type*} [AddCommGroup M] [Module k M]
  (α : X →ₐ[k] Module.End k M)

/-- An element of `End (W ⊗ Z) ⊗ X` as an operator on `W ⊗ (Z ⊗ M)`. -/
noncomputable def auxSite (Z : FDRep k U) :
    Module.End k (W.V ⊗[k] Z.V) ⊗[k] X →ₐ[k] Module.End k (W.V ⊗[k] (Z.V ⊗[k] M)) :=
  ((TensorProduct.assoc k W.V Z.V M).conjAlgEquiv k).toAlgHom.comp
    (actOn k (W.V ⊗[k] Z.V) X α)

/-- `W ⊗ ((P ⊗ V) ⊗ M) ≃ P ⊗ ((W ⊗ V) ⊗ M)`. -/
noncomputable def outerEquiv :
    W.V ⊗[k] ((P.V ⊗[k] V.V) ⊗[k] M) ≃ₗ[k] P.V ⊗[k] ((W.V ⊗[k] V.V) ⊗[k] M) :=
  LinearEquiv.lTensor W.V (TensorProduct.assoc k P.V V.V M) ≪≫ₗ
    TensorProduct.leftComm k W.V P.V (V.V ⊗[k] M) ≪≫ₗ
      LinearEquiv.lTensor P.V (TensorProduct.assoc k W.V V.V M).symm

/-- An element of `End (W ⊗ V) ⊗ X` on the outer factors of `W ⊗ ((P ⊗ V) ⊗ M)`. -/
noncomputable def outerSite :
    Module.End k (W.V ⊗[k] V.V) ⊗[k] X →ₐ[k]
      Module.End k (W.V ⊗[k] ((P.V ⊗[k] V.V) ⊗[k] M)) :=
  ((outerEquiv W P V).symm.conjAlgEquiv k).toAlgHom.comp
    ((Module.End.lTensorAlgHom k ((W.V ⊗[k] V.V) ⊗[k] M) P.V).comp
      (actOn k (W.V ⊗[k] V.V) X α))

/-- `W ⊗ ((P ⊗ V) ⊗ M) ≃ (W ⊗ P) ⊗ (V ⊗ M)`. -/
noncomputable def innerEquiv :
    W.V ⊗[k] ((P.V ⊗[k] V.V) ⊗[k] M) ≃ₗ[k] (W.V ⊗[k] P.V) ⊗[k] (V.V ⊗[k] M) :=
  LinearEquiv.lTensor W.V (TensorProduct.assoc k P.V V.V M) ≪≫ₗ
    (TensorProduct.assoc k W.V P.V (V.V ⊗[k] M)).symm

variable (M) in
/-- An endomorphism of `W ⊗ P` on the inner factors of `W ⊗ ((P ⊗ V) ⊗ M)`. -/
noncomputable def innerSite :
    Module.End k (W.V ⊗[k] P.V) →ₐ[k] Module.End k (W.V ⊗[k] ((P.V ⊗[k] V.V) ⊗[k] M)) :=
  ((innerEquiv W P V).symm.conjAlgEquiv k).toAlgHom.comp
    (Module.End.rTensorAlgHom k (W.V ⊗[k] P.V) (V.V ⊗[k] M))

variable (hW : 𝓡.category W) (hP : 𝓡.category P) (hV : 𝓡.category V)

/-- An operator on the outer two of three modules is an outer site. -/
private theorem auxSite_leftComm (T : Module.End k (W.V ⊗[k] V.V)) :
    auxSite W α (P.tensor V)
        ((TensorProduct.leftComm k P.V W.V V.V).conj (T.lTensor P.V) ⊗ₜ[k] 1) =
      outerSite W P V α (T ⊗ₜ[k] 1) := by
  refine TensorProduct.ext' fun w z => ?_
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul z m =>
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul p v =>
      simp [auxSite, outerSite, outerEquiv, actOn, EllipticTower.lTensorAlgHom_eq,
        LinearEquiv.conjAlgEquiv_apply_apply, LinearEquiv.conj_apply,
        Module.endTensorEndAlgHom_apply]
      generalize T (w ⊗ₜ[k] v) = t
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul a b => simp
      | add p q hp hq => simp only [tmul_add, add_tmul, map_add, hp, hq]
    | add p q hp hq => simp only [add_tmul, tmul_add, map_add, hp, hq]
  | add p q hp hq => simp only [tmul_add, map_add, hp, hq]

/-- An operator on the inner two of three modules is an inner site. -/
private theorem auxSite_assoc (T : Module.End k (W.V ⊗[k] P.V)) :
    auxSite W α (P.tensor V)
        ((TensorProduct.assoc k W.V P.V V.V).conj (T.rTensor V.V) ⊗ₜ[k] 1) =
      innerSite W P V M T := by
  refine TensorProduct.ext' fun w z => ?_
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul z m =>
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul p v =>
      simp [auxSite, innerSite, innerEquiv, actOn, EllipticTower.rTensorAlgHom_eq,
        LinearEquiv.conjAlgEquiv_apply_apply, LinearEquiv.conj_apply,
        Module.endTensorEndAlgHom_apply]
      generalize T (w ⊗ₜ[k] p) = t
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul a b => simp
      | add p q hp hq => simp only [add_tmul, map_add, hp, hq]
    | add p q hp hq => simp only [add_tmul, tmul_add, map_add, hp, hq]
  | add p q hp hq => simp only [tmul_add, map_add, hp, hq]

/-- `(id ⊗ Δ) R = R₁₃ R₁₂` on three modules. -/
theorem auxSite_rMatrix_tensor :
    auxSite W α (P.tensor V)
        ((𝓡.rMatrix W (P.tensor V) hW (𝓡.tensor_mem P V hP hV)).val ⊗ₜ[k] 1) =
      outerSite W P V α ((𝓡.rMatrix W V hW hV).val ⊗ₜ[k] 1) *
        innerSite W P V M (𝓡.rMatrix W P hW hP).val := by
  rw [← auxSite_leftComm, ← auxSite_assoc (V := V) (α := α), ← map_mul,
    Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  exact congrArg (fun T => auxSite W α (P.tensor V) (T ⊗ₜ[k] 1))
    (𝓡.rMatrix_tensor_right W P V hW hP hV)

/-- `(Δ ⊗ id) R = R₁₃ R₂₃` on three modules, read as `R₂₁`. -/
theorem auxSite_rMatrixSwap_tensor :
    auxSite W α (P.tensor V)
        ((𝓡.rMatrixSwap W (P.tensor V) hW (𝓡.tensor_mem P V hP hV)).val ⊗ₜ[k] 1) =
      innerSite W P V M (𝓡.rMatrixSwap W P hW hP).val *
        outerSite W P V α ((𝓡.rMatrixSwap W V hW hV).val ⊗ₜ[k] 1) := by
  rw [← auxSite_leftComm, ← auxSite_assoc (V := V) (α := α), ← map_mul,
    Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  exact congrArg (fun T => auxSite W α (P.tensor V) (T ⊗ₜ[k] 1))
    (𝓡.rMatrixSwap_tensor_right P V hP hV W hW)

/-- A matrix at the auxiliary module on `W ⊗ ((P ⊗ V) ⊗ M)` is an outer site. -/
theorem auxSite_firstLeg (t : Module.End k W.V ⊗[k] X) :
    auxSite W α (P.tensor V) (firstLeg k W.V (P.V ⊗[k] V.V) X t) =
      outerSite W P V α (firstLeg k W.V V.V X t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul f x =>
    refine TensorProduct.ext' fun w z => ?_
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul z m =>
      induction z using TensorProduct.induction_on with
      | zero => simp
      | tmul p v =>
        simp [auxSite, outerSite, outerEquiv, actOn, firstLeg_tmul,
          EllipticTower.lTensorAlgHom_eq, LinearEquiv.conjAlgEquiv_apply_apply,
          Module.endTensorEndAlgHom_apply]
      | add p q hp hq => simp only [add_tmul, tmul_add, map_add, hp, hq]
    | add p q hp hq => simp only [tmul_add, map_add, hp, hq]
  | add p q hp hq => simp only [map_add, hp, hq]

end Sites

section Moment

variable {M : Type*} [AddCommGroup M] [Module k M]
  (α : 𝓡.EllipticDouble →ₐ[k] Module.End k M)

/-- The moment map in matrix form: the operator `R₂₁ μ₁ R₁₂` on `W ⊗ (Z ⊗ M)`, for the matrix
`μ = ν² B A⁻¹ B⁻¹ A` of the module `W`. -/
noncomputable def momentOperator (W Z : FDRep k U) (hW : 𝓡.category W) (hZ : 𝓡.category Z) :
    Module.End k (W.V ⊗[k] (Z.V ⊗[k] M)) :=
  auxSite W α Z
    (((𝓡.rMatrixSwap W Z hW hZ).val ⊗ₜ[k] (1 : 𝓡.EllipticDouble)) *
      firstLeg k W.V Z.V 𝓡.EllipticDouble
        (𝓡.momentMatrix W hW (EllipticDouble.matA 𝓡 W hW) (EllipticDouble.matB 𝓡 W hW)) *
      ((𝓡.rMatrix W Z hW hZ).val ⊗ₜ[k] 1))

end Moment

section Coaction

variable [𝓡.LOperators]

/-- The coaction on a matrix over `U'` with the values `(ρ_W ⊗ id)(R₂₁ R)`. -/
theorem coact_monodromy (W : FDRep k U) (hW : 𝓡.category W)
    {t : Module.End k W.V ⊗[k] (locallyFinitePart k U).1}
    (ht : (locallyFinitePart k U).1.val.toLinearMap.lTensor _ t = 𝓡.monodromy W hW) :
    Algebra.TensorProduct.map (AlgHom.id k (Module.End k W.V)) (locallyFinitePart k U).2.1.coact t =
      Algebra.TensorProduct.map (AlgHom.id k _) Algebra.TensorProduct.includeLeft
          (𝓡.lMinus W hW).val *
        Algebra.TensorProduct.map (AlgHom.id k _) Algebra.TensorProduct.includeRight t *
        Algebra.TensorProduct.map (AlgHom.id k _) Algebra.TensorProduct.includeLeft
          (𝓡.lPlus W hW).val := by
  let i := AlgHom.id k (Module.End k W.V)
  let v := (locallyFinitePart k U).1.val
  let j := Algebra.TensorProduct.map (AlgHom.id k U) v
  have e₁ : j.comp (locallyFinitePart k U).2.1.coact = (Bialgebra.comulAlgHom k U).comp v :=
    AlgHom.ext (FurtherTheory.CoidealSubalgebra.map_coact
      FurtherTheory.CoidealSubalgebra.isCoidealSubalgebra_adLocallyFinite)
  have e₂ : j.comp Algebra.TensorProduct.includeLeft = Algebra.TensorProduct.includeLeft :=
    AlgHom.ext fun u => congrArg (u ⊗ₜ[k] ·) (map_one v)
  have e₃ : j.comp Algebra.TensorProduct.includeRight =
      Algebra.TensorProduct.includeRight.comp v := AlgHom.ext fun _ => rfl
  have hv : Algebra.TensorProduct.map i v t = 𝓡.monodromy W hW := ht
  have hj : Function.Injective (Algebra.TensorProduct.map i j) :=
    Module.Flat.lTensor_preserves_injective_linearMap j.toLinearMap
      (FurtherTheory.CoidealSubalgebra.map_val_injective _)
  refine hj ?_
  rw [map_mul, map_mul]
  simp only [← AlgHom.comp_apply, i, ← Algebra.TensorProduct.map_id_comp, e₁, e₂, e₃]
  rw [Algebra.TensorProduct.map_id_comp, Algebra.TensorProduct.map_id_comp, AlgHom.comp_apply,
    AlgHom.comp_apply, hv, monodromy, map_mul, map_mul, comul_lMinus, comul_lPlus]
  simp only [mul_assoc]

/-- The entries of `(ρ_W ⊗ id)(R₂₁ R)` lie in `U'`. -/
theorem exists_lTensor_eq_monodromy (W : FDRep k U) (hW : 𝓡.category W) :
    ∃ t : Module.End k W.V ⊗[k] (locallyFinitePart k U).1,
      (locallyFinitePart k U).1.val.toLinearMap.lTensor _ t = 𝓡.monodromy W hW := by
  let γ : Module.Dual k (Module.End k W.V) →ₗ[k] (locallyFinitePart k U).1 :=
    (StatementNotions.entryMap (𝓡.monodromy W hW)).codRestrict
      (Subalgebra.toSubmodule (locallyFinitePart k U).1) fun ω =>
        StatementNotions.rossoImage_le_adLocallyFinitePart
          (StatementNotions.entry_mem_rossoImage W hW ω)
  refine ⟨γ.lTensor _ (_root_.coevaluation k (Module.End k W.V) 1), lid_rTensor_ext fun φ => ?_⟩
  rw [lid_rTensor_lTensor, lid_rTensor_lTensor, lid_rTensor_coevaluation]
  rfl

variable {M : Type*} [AddCommGroup M] [Module k M] {α : 𝓡.EllipticDouble →ₐ[k] Module.End k M}
  {σ : (locallyFinitePart k U).1 →ₐ[k] Module.End k M}

/-- The moment operator is the action of the matrix `(ρ_W ⊗ id)(R₂₁ R)` over `U'`. -/
theorem momentOperator_eq_momentAction (W Z : FDRep k U) (hW : 𝓡.category W) (hZ : 𝓡.category Z)
    {t : Module.End k W.V ⊗[k] (locallyFinitePart k U).1}
    (ht : (locallyFinitePart k U).1.val.toLinearMap.lTensor _ t = 𝓡.monodromy W hW)
    (hval : σ.toLinearMap.lTensor _ t = α.toLinearMap.lTensor _
      (𝓡.momentMatrix W hW (EllipticDouble.matA 𝓡 W hW) (EllipticDouble.matB 𝓡 W hW))) :
    𝓡.momentOperator α W Z hW hZ =
      actOn k W.V (locallyFinitePart k U).1 (momentAction σ Z) t := by
  let β : U ⊗[k] (locallyFinitePart k U).1 →ₐ[k] Module.End k (Z.V ⊗[k] M) :=
    (Module.endTensorEndAlgHom (R := k) (S := k) (A := k)).comp (Algebra.TensorProduct.map Z.ρ σ)
  let γ : Module.End k W.V ⊗[k] Module.End k M →ₗ[k] Module.End k (W.V ⊗[k] (Z.V ⊗[k] M)) :=
    (actOn k W.V _ (Module.End.lTensorAlgHom k M Z.V)).toLinearMap
  have e₁ : ∀ t : Module.End k W.V ⊗[k] U,
      actOn k W.V _ β (Algebra.TensorProduct.map (AlgHom.id k _)
          Algebra.TensorProduct.includeLeft t) =
        auxSite W α Z (actOn k W.V U Z.ρ t ⊗ₜ[k] 1) := fun t => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul f u =>
      refine TensorProduct.ext' fun w s => ?_
      induction s using TensorProduct.induction_on with
      | zero => simp
      | tmul z m =>
        simp [auxSite, β, actOn, LinearEquiv.conjAlgEquiv_apply_apply,
          Module.endTensorEndAlgHom_apply]
      | add p q hp hq => simp only [tmul_add, map_add, hp, hq]
    | add p q hp hq => simp only [map_add, add_tmul, hp, hq]
  have e₂ : ∀ t : Module.End k W.V ⊗[k] (locallyFinitePart k U).1,
      actOn k W.V _ β (Algebra.TensorProduct.map (AlgHom.id k _)
          Algebra.TensorProduct.includeRight t) = γ (σ.toLinearMap.lTensor _ t) := fun t => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul f x =>
      change TensorProduct.map f (TensorProduct.map (Z.ρ 1) (σ x)) = _
      rw [map_one]
      rfl
    | add p q hp hq => simp only [map_add, hp, hq]
  have e₄ : ∀ s : Module.End k W.V ⊗[k] 𝓡.EllipticDouble,
      auxSite W α Z (firstLeg k W.V Z.V 𝓡.EllipticDouble s) = γ (α.toLinearMap.lTensor _ s) :=
    fun s => by
      induction s using TensorProduct.induction_on with
      | zero => simp
      | tmul f x =>
        refine TensorProduct.ext' fun w s => ?_
        induction s using TensorProduct.induction_on with
        | zero => simp
        | tmul z m =>
          simp [auxSite, γ, actOn, firstLeg_tmul, EllipticTower.lTensorAlgHom_eq,
            LinearEquiv.conjAlgEquiv_apply_apply, Module.endTensorEndAlgHom_apply]
        | add p q hp hq => simp only [tmul_add, map_add, hp, hq]
      | add p q hp hq => simp only [map_add, hp, hq]
  have e₃ : ∀ t : Module.End k W.V ⊗[k] (locallyFinitePart k U).1,
      actOn k W.V _ (momentAction σ Z) t = actOn k W.V _ β
        (Algebra.TensorProduct.map (AlgHom.id k _) (locallyFinitePart k U).2.1.coact t) :=
    fun t => by
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul f x => rfl
      | add p q hp hq => simp only [map_add, hp, hq]
  rw [e₃, coact_monodromy W hW ht, map_mul, map_mul, e₁, e₁, e₂, hval, ← e₄, ← rMatrixSwap_eq,
    ← rMatrix_eq, ← map_mul, ← map_mul]
  rfl

omit [𝓡.LOperators] in
/-- On an invariant vector a matrix over `U'` acts by its counit. -/
theorem actOn_momentAction_apply_of_mem (W Z : FDRep k U)
    (t : Module.End k W.V ⊗[k] (locallyFinitePart k U).1) {z : Z.V ⊗[k] M}
    (hz : z ∈ momentInvariants σ Z) (w : W.V) :
    actOn k W.V _ (momentAction σ Z) t (w ⊗ₜ[k] z) =
      counitLeg W.V ((locallyFinitePart k U).1.val.toLinearMap.lTensor _ t) w ⊗ₜ[k] z := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul f x =>
    rw [actOn_tmul, TensorProduct.map_tmul, hz x, LinearMap.lTensor_tmul, counitLeg_tmul]
    exact (TensorProduct.smul_tmul _ _ _).symm
  | add p q hp hq => simp only [map_add, LinearMap.add_apply, add_tmul, hp, hq]

/-- **On an invariant vector the moment operator is `1`.** -/
theorem momentOperator_apply_of_mem (W Z : FDRep k U) (hW : 𝓡.category W) (hZ : 𝓡.category Z)
    (hval : ∀ t : Module.End k W.V ⊗[k] (locallyFinitePart k U).1,
      (locallyFinitePart k U).1.val.toLinearMap.lTensor _ t = 𝓡.monodromy W hW →
        σ.toLinearMap.lTensor _ t = α.toLinearMap.lTensor _
          (𝓡.momentMatrix W hW (EllipticDouble.matA 𝓡 W hW) (EllipticDouble.matB 𝓡 W hW)))
    {z : Z.V ⊗[k] M} (hz : z ∈ momentInvariants σ Z) (w : W.V) :
    𝓡.momentOperator α W Z hW hZ (w ⊗ₜ[k] z) = w ⊗ₜ[k] z := by
  obtain ⟨t, ht⟩ := exists_lTensor_eq_monodromy (𝓡 := 𝓡) W hW
  rw [momentOperator_eq_momentAction W Z hW hZ ht (hval t ht),
    actOn_momentAction_apply_of_mem W Z t hz, ht, counitLeg_monodromy]
  rfl

end Coaction

end Hopf.RibbonCompletion
