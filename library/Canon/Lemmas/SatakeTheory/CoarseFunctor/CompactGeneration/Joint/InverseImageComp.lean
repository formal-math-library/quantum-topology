import Canon.Lemmas.DerivedGeometry.SmoothCrystals.InverseImage

/-!
# Inverse images of modules over the operators compose

For maps of algebras `R → S → T` and a module `M` over the operators of `R` the isomorphism
`T ⊗_S (S ⊗_R M) ≃ T ⊗_R M` is linear over the operators of `T`, and `R ⊗_R M ≃ M` over those
of `R`.

## Main definitions

* `SatakeTheory.CoarseFunctor.Joint.inverseImageCompIso`
* `SatakeTheory.CoarseFunctor.Joint.inverseImageSelfIso`
-/

noncomputable section

universe u

open CategoryTheory TensorProduct DerivedGeometry DerivedGeometry.SmoothCrystals

namespace SatakeTheory.CoarseFunctor.Joint

attribute [local instance] functionsModule

variable {k R S T : Type u} [CommRing k] [CommRing R] [CommRing S] [CommRing T] [Algebra k R]
  [Algebra k S] [Algebra k T] [Algebra R S] [Algebra R T] [Algebra S T] [IsScalarTower k R S]
  [IsScalarTower k R T] [IsScalarTower k S T] [IsScalarTower R S T]
  [∀ n, Module.Finite R (PrincipalParts k R n)] [∀ n, Module.Projective R (PrincipalParts k R n)]

/-- An operator of `S` applied to `1 ⊗ m` in the inverse image, read over `T`. -/
theorem exists_inverseImageCancel_lTensor_actionMap
    (M : ModuleCat.{u} (differentialOperators k R)) (m : M) (w : T ⊗[S] operators k S S) :
    ∃ y : T ⊗[R] operators k R R,
      (∀ r, contract k R T y r = contract k S T w (algebraMap R S r)) ∧
      inverseImageCancel M (LinearMap.lTensor T (actionMap ((inverseImage k R S).obj M)
        (mulOperator_smul _) ((1 : S) ⊗ₜ[R] m)) w) =
          LinearMap.lTensor T (actionMap M (mulOperator_smul M) m) y := by
  induction w using TensorProduct.induction_on with
  | zero => exact ⟨0, fun r => by simp, by simp⟩
  | add x x' hx hx' =>
    obtain ⟨y, hy, hy'⟩ := hx
    obtain ⟨z, hz, hz'⟩ := hx'
    exact ⟨y + z, fun r => by simp only [map_add, LinearMap.add_apply, hy, hz],
      by simp only [map_add, hy', hz']⟩
  | tmul a Q =>
    have hpush : ∀ v : S ⊗[R] operators k R R, ∃ y : T ⊗[R] operators k R R,
        (∀ r, contract k R T y r = a * algebraMap S T (contract k R S v r)) ∧
        TensorProduct.AlgebraTensorModule.cancelBaseChange R S T T M
          (a ⊗ₜ[S] LinearMap.lTensor S (actionMap M (mulOperator_smul M) m) v) =
          LinearMap.lTensor T (actionMap M (mulOperator_smul M) m) y := by
      intro v
      induction v using TensorProduct.induction_on with
      | zero => exact ⟨0, fun r => by simp, by simp⟩
      | add v v' hv hv' =>
        obtain ⟨y, hy, hy'⟩ := hv
        obtain ⟨z, hz, hz'⟩ := hv'
        exact ⟨y + z, fun r => by simp only [map_add, LinearMap.add_apply, hy, hz, mul_add],
          by simp only [map_add, TensorProduct.tmul_add, hy', hz']⟩
      | tmul s P =>
        refine ⟨(s • a) ⊗ₜ[R] P, fun r => ?_, by simp⟩
        simp only [contractOn_tmul, Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply]
        ring
    obtain ⟨y, hy, hy'⟩ :=
      hpush (postcompose k R S (toDifferentialOperator k S Q) (1 ⊗ₜ[R] oneOperator k R))
    refine ⟨y, fun r => ?_, ?_⟩
    · rw [hy, contract_postcompose]
      simp [oneOperator, Algebra.smul_def, mul_comm]
    · rw [LinearMap.lTensor_tmul, ← hy']
      rfl

variable [∀ n, Module.Finite S (PrincipalParts k S n)]
  [∀ n, Module.Projective S (PrincipalParts k S n)]

/-- The operators of `T` act on both inverse images in the same way. -/
theorem inverseImageCancel_inducedAction (M : ModuleCat.{u} (differentialOperators k R))
    (P : differentialOperators k T) (x : T ⊗[S] ((inverseImage k R S).obj M)) :
    inverseImageCancel M (inducedAction ((inverseImage k R S).obj M) (mulOperator_smul _) P x) =
      inducedAction M (mulOperator_smul M) P (inverseImageCancel M x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul t v =>
    let ι := (inverseImageFunctions (S := S) M).symm
    obtain ⟨z, rfl⟩ := ι.surjective v
    induction z using TensorProduct.induction_on with
    | zero => simp only [map_zero, TensorProduct.tmul_zero]
    | add z z' hz hz' => simp only [map_add, TensorProduct.tmul_add, hz, hz']
    | tmul s m =>
      have hs : t ⊗ₜ[S] ι (s ⊗ₜ[R] m) = (s • t) ⊗ₜ[S] ι ((1 : S) ⊗ₜ[R] m) := by
        rw [TensorProduct.smul_tmul, ← map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [hs, inducedAction_tmul]
      obtain ⟨y, hy, hy'⟩ := exists_inverseImageCancel_lTensor_actionMap M m
        (postcompose k S T P ((s • t) ⊗ₜ[S] oneOperator k S))
      refine hy'.trans ?_
      have hc : inverseImageCancel M ((s • t) ⊗ₜ[S] ι ((1 : S) ⊗ₜ[R] m)) = (s • t) ⊗ₜ[R] m :=
        (TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul _ _ _ _ _ _).trans
          (congrArg (· ⊗ₜ[R] m) (one_smul S (s • t)))
      rw [hc, inducedAction_tmul]
      refine congrArg _ (transfer_ext fun r => ?_)
      rw [hy, contract_postcompose, contract_postcompose]
      simp [oneOperator, ← IsScalarTower.algebraMap_apply, Algebra.smul_def]

/-- The inverse image of an inverse image, as one inverse image. -/
def inverseImageCompEquiv (M : ModuleCat.{u} (differentialOperators k R)) :
    inverseImageObj T ((inverseImage k R S).obj M) ≃ₗ[differentialOperators k T]
      inverseImageObj T M where
  toFun x := inverseImageCancel (A := T) M (toTensor _ x)
  map_add' x y := map_add (inverseImageCancel (A := T) M) (toTensor _ x) (toTensor _ y)
  map_smul' P x := inverseImageCancel_inducedAction M P (toTensor _ x)
  invFun y := (inverseImageCancel (A := T) (S := S) M).symm (toTensor _ y)
  left_inv x := (inverseImageCancel (A := T) M).left_inv (toTensor _ x)
  right_inv y := (inverseImageCancel (A := T) M).right_inv (toTensor _ y)

variable (k R S T) in
/-- **Inverse images compose.** -/
def inverseImageCompIso : inverseImage k R S ⋙ inverseImage k S T ≅ inverseImage k R T :=
  NatIso.ofComponents (fun M => (inverseImageCompEquiv M).toModuleIso) fun {M N} u =>
    ModuleCat.hom_ext (LinearMap.ext fun x => by
      let y := toTensor _ x
      have h := inverseImageCancel_transport (S := S) (AlgHom.id k T)
        (algebraMap_mem_operators (k := k) (R := S) (A := T))
        (algebraMap_mem_operators (k := k) (R := R) (A := T)) u y
      have e₁ := transport_refl (k := k) (R := S) (A := T) ((inverseImage k R S).obj M)
        (mulOperator_smul _) algebraMap_mem_operators y
      have e₂ := transport_refl (k := k) (R := R) (A := T) M (mulOperator_smul _)
        algebraMap_mem_operators (inverseImageCancel M y)
      exact (congrArg (fun z => inverseImageCancel N (LinearMap.lTensor T
        (functionsMap ((inverseImage k R S).map u)) z)) e₁).symm.trans
          (h.trans (congrArg (LinearMap.lTensor T (functionsMap u)) e₂)))

/-- The inverse image along the identity acts as the module. -/
theorem inducedAction_self (M : ModuleCat.{u} (differentialOperators k R))
    (P : differentialOperators k R) (x : R ⊗[R] M) :
    TensorProduct.lid R M (inducedAction M (mulOperator_smul M) P x) =
      P • (TensorProduct.lid R M x : M) := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero, smul_zero]
  | add x y hx hy => simp only [map_add, smul_add, hx, hy]
  | tmul r m =>
    let Q : operators k R R := ⟨(P * mulOperator r : differentialOperators k R).1,
      (mem_operators k R R).2 (P * mulOperator r : differentialOperators k R).2⟩
    have h : postcompose k R R P (r ⊗ₜ[R] oneOperator k R) = (1 : R) ⊗ₜ[R] Q :=
      transfer_ext fun t => by
        rw [contract_postcompose]
        simp [oneOperator, Q, mul_comm]
    rw [inducedAction_tmul, h, LinearMap.lTensor_tmul, TensorProduct.lid_tmul,
      TensorProduct.lid_tmul, one_smul, actionMap_apply, ← mulOperator_smul M r m]
    exact mul_smul P (mulOperator r) m

/-- The inverse image along the identity is the module. -/
def inverseImageSelfEquiv (M : ModuleCat.{u} (differentialOperators k R)) :
    inverseImageObj R M ≃ₗ[differentialOperators k R] M where
  toFun x := TensorProduct.lid R M (toTensor M x)
  map_add' x y := map_add (TensorProduct.lid R M) (toTensor M x) (toTensor M y)
  map_smul' P x := inducedAction_self M P (toTensor M x)
  invFun y := (TensorProduct.lid R M).symm y
  left_inv x := (TensorProduct.lid R M).left_inv (toTensor M x)
  right_inv y := (TensorProduct.lid R M).right_inv y

variable (k R) in
/-- **The inverse image along the identity** is the identity. -/
def inverseImageSelfIso : inverseImage k R R ≅ 𝟭 _ :=
  NatIso.ofComponents (fun M => (inverseImageSelfEquiv M).toModuleIso) fun {M N} u =>
    ModuleCat.hom_ext (LinearMap.ext fun x => by
      show TensorProduct.lid R N (LinearMap.lTensor R (functionsMap u) (toTensor M x)) =
        functionsMap u (TensorProduct.lid R M (toTensor M x))
      induction toTensor M x using TensorProduct.induction_on with
      | zero => simp only [map_zero]
      | add x y hx hy => simp only [map_add, hx, hy]
      | tmul r m => simp)

end SatakeTheory.CoarseFunctor.Joint

end
