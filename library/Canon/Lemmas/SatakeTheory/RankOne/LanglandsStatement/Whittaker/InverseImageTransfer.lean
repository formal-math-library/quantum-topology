import Canon.Lemmas.DerivedGeometry.SmoothCrystals.InverseImage
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.DifferentialFrame.DerivedTransfer
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.Whittaker.ShriekTransfer

/-!
# Inverse image is the tensor product with the transfer module

Along a map `R → S` of algebras with finite projective principal parts the operators from `R` to
`S` are `S ⊗ D_R`. So the inverse image `S ⊗ M` of a module over the operators of `R` is the
tensor product of `M` with the transfer module, naturally and with the action of operators of `S`.

## Main results

* `DerivedGeometry.inverseImageTransferIso`: the natural isomorphism.
-/

noncomputable section

open CategoryTheory MulOpposite BalancedTensorProduct SatakeTheory.RankOne.BalancedTensorProduct
open scoped TensorProduct

universe u

namespace SatakeTheory.RankOne.DerivedGeometry

open _root_.DerivedGeometry
open SmoothCrystals

attribute [local instance] functionsModule

variable {k R S : Type u} [CommRing k] [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]
  [Algebra R S] [IsScalarTower k R S] [∀ n, Module.Finite R (PrincipalParts k R n)]
  [∀ n, Module.Projective R (PrincipalParts k R n)]

/-- An element of the transfer module comes from one element of `S ⊗ D_R`. -/
theorem exists_contract_eq (t : transferOperators k R S) :
    ∃ x : S ⊗[R] operators k R R, ∀ r, contract k R S x r = t.1 r := by
  obtain ⟨x, hx⟩ : t.1 ∈ LinearMap.range (contract k R S) := by
    rw [(contract_bijective k R S).2, mem_operators]
    exact t.2
  exact ⟨x, fun r => DFunLike.congr_fun hx r⟩

/-- The element of `S ⊗ D_R` of an element of the transfer module. -/
def transferTensor : transferOperators k R S →+ S ⊗[R] operators k R R where
  toFun t := (exists_contract_eq t).choose
  map_zero' := transfer_ext fun r => by
    rw [(exists_contract_eq 0).choose_spec r, map_zero]
    rfl
  map_add' t t' := transfer_ext fun r => by
    rw [map_add, LinearMap.add_apply, (exists_contract_eq (t + t')).choose_spec r,
      (exists_contract_eq t).choose_spec r, (exists_contract_eq t').choose_spec r]
    rfl

@[simp]
theorem contract_transferTensor (t : transferOperators k R S) (r : R) :
    contract k R S (transferTensor t) r = t.1 r :=
  (exists_contract_eq t).choose_spec r

variable (M : ModuleCat.{u} (differentialOperators k R))

/-- The tensor product with the transfer module maps to the inverse image. -/
def transferToInverseImage : BalancedTensorProduct (differentialOperators k R)
    (transferOperators k R S) M →+ S ⊗[R] M :=
  BalancedTensorProduct.lift
    (AddMonoidHom.mk' (fun t => AddMonoidHom.mk'
        (fun m => LinearMap.lTensor S (actionMap M (mulOperator_smul M) m) (transferTensor t))
        fun m m' => by
          rw [← LinearMap.add_apply, ← LinearMap.lTensor_add]
          exact LinearMap.congr_fun (congrArg (LinearMap.lTensor S)
            (LinearMap.ext fun Q => smul_add _ m m')) _)
      fun t t' => AddMonoidHom.ext fun m => by
        simp only [AddMonoidHom.mk'_apply, AddMonoidHom.add_apply, map_add])
    fun t Q m => by
      simp only [AddMonoidHom.mk'_apply]
      rw [actionMap_smul, LinearMap.lTensor_comp_apply]
      exact congrArg _ (transfer_ext fun r => by
        rw [contract_lTensor_composeRight, contract_transferTensor, contract_transferTensor]
        rfl)

/-- The map on elementary tensors. -/
theorem transferToInverseImage_leftTmul (t : transferOperators k R S) (m : M) :
    transferToInverseImage M (leftTmul (E := differentialOperators k S) t m) =
      LinearMap.lTensor S (actionMap M (mulOperator_smul M) m) (transferTensor t) :=
  rfl

/-- The inverse image maps to the tensor product with the transfer module. -/
def inverseImageToTransfer : S ⊗[R] M →+
    BalancedTensorProduct (differentialOperators k R) (transferOperators k R S) M :=
  TensorProduct.liftAddHom
    (AddMonoidHom.mk' (fun s => AddMonoidHom.mk'
        (fun m => tmulHom _ _ _ (s • transferUnit k R S) m)
        fun m m' => map_add (tmulHom _ _ _ (s • transferUnit k R S)) m m')
      fun s s' => AddMonoidHom.ext fun m => by
        simp only [AddMonoidHom.mk'_apply, AddMonoidHom.add_apply, add_smul]
        exact congrArg (fun φ : M →+ _ => φ m) (map_add (tmulHom _ _ _) _ _))
    fun r s m => by
      simp only [AddMonoidHom.mk'_apply]
      refine Eq.trans ?_ (tmulHom_balanced (s • transferUnit k R S) (mulOperator (k := k) r) m)
      refine congrArg (fun t => tmulHom _ _ M t m) (Subtype.ext (LinearMap.ext fun x => ?_))
      show (r • s) * algebraMap R S x = s * algebraMap R S (r * x)
      rw [Algebra.smul_def, map_mul]
      ring

/-- The map on images of orbits. -/
theorem inverseImageToTransfer_lTensor (m : M) (x : S ⊗[R] operators k R R) :
    ∀ t : transferOperators k R S, (∀ r, t.1 r = contract k R S x r) →
      inverseImageToTransfer M (LinearMap.lTensor S (actionMap M (mulOperator_smul M) m) x) =
        tmulHom _ _ M t m := by
  induction x using TensorProduct.induction_on with
  | zero =>
    intro t ht
    rw [map_zero, map_zero, show t = 0 from Subtype.ext (LinearMap.ext fun r => by
      rw [ht r, map_zero]
      rfl)]
    exact (congrArg (fun φ : M →+ _ => φ m) (map_zero (tmulHom _ _ _))).symm
  | tmul s Q =>
    intro t ht
    refine Eq.trans ?_ (congrArg (fun t => tmulHom _ _ M t m)
      (Subtype.ext (LinearMap.ext fun r => ?_) :
        op (toDifferentialOperator k R Q) • (s • transferUnit k R S) = t))
    · exact (tmulHom_balanced (s • transferUnit k R S) (toDifferentialOperator k R Q) m).symm
    · rw [ht r, contractOn_tmul]
      show s * algebraMap R S (Q.1 r) = Q.1 r • s
      rw [Algebra.smul_def, mul_comm]
  | add x y hx hy =>
    intro t ht
    have hm : ∀ z, contract k R S z ∈ operators k R S := fun z => by
      rw [← (contract_bijective k R S).2]
      exact ⟨z, rfl⟩
    rw [map_add, map_add, hx ⟨_, (mem_operators k R S).1 (hm x)⟩ fun r => rfl,
      hy ⟨_, (mem_operators k R S).1 (hm y)⟩ fun r => rfl,
      show t = ⟨_, (mem_operators k R S).1 (hm x)⟩ + ⟨_, (mem_operators k R S).1 (hm y)⟩ from
        Subtype.ext (LinearMap.ext fun r => by rw [ht r, map_add]; rfl)]
    exact (congrArg (fun φ : M →+ _ => φ m) (map_add (tmulHom _ _ _) _ _)).symm

/-- The map commutes with the operators of `S`. -/
theorem transferToInverseImage_leftAction (P : differentialOperators k S)
    (z : BalancedTensorProduct (differentialOperators k R) (transferOperators k R S) M) :
    transferToInverseImage M (leftAction (differentialOperators k S) (differentialOperators k R)
        (transferOperators k R S) M P z) =
      inducedAction M (mulOperator_smul M) P (transferToInverseImage M z) :=
  DFunLike.congr_fun (BalancedTensorProduct.addHom_ext
    (φ := (transferToInverseImage M).comp
      (leftAction (differentialOperators k S) (differentialOperators k R)
        (transferOperators k R S) M P))
    (ψ := (inducedAction M (mulOperator_smul M) P).comp (transferToInverseImage M))
    fun t m => by
      show LinearMap.lTensor S (actionMap M (mulOperator_smul M) m) (transferTensor (P • t)) =
        inducedAction M (mulOperator_smul M) P
          (LinearMap.lTensor S (actionMap M (mulOperator_smul M) m) (transferTensor t))
      rw [inducedAction_lTensor]
      refine congrArg _ (transfer_ext fun r => ?_)
      rw [contract_postcompose, contract_transferTensor, contract_transferTensor]
      rfl) z

/-- The maps compose to the identity. -/
theorem inverseImageToTransfer_transferToInverseImage
    (z : BalancedTensorProduct (differentialOperators k R) (transferOperators k R S) M) :
    inverseImageToTransfer M (transferToInverseImage M z) = z :=
  DFunLike.congr_fun (BalancedTensorProduct.addHom_ext
    (φ := (inverseImageToTransfer M).comp (transferToInverseImage M))
    (ψ := AddMonoidHom.id _) fun t m =>
      inverseImageToTransfer_lTensor M m (transferTensor t) t
        fun r => (contract_transferTensor t r).symm) z

/-- The maps compose to the identity on the inverse image. -/
theorem transferToInverseImage_inverseImageToTransfer (z : S ⊗[R] M) :
    transferToInverseImage M (inverseImageToTransfer M z) = z := by
  induction z using TensorProduct.induction_on with
  | zero => rw [map_zero]; exact map_zero (transferToInverseImage M)
  | add x y hx hy =>
    rw [map_add]
    exact (map_add (transferToInverseImage M) _ _).trans (congrArg₂ (· + ·) hx hy)
  | tmul s m =>
    refine (transferToInverseImage_leftTmul M (s • transferUnit k R S) m).trans ?_
    rw [show transferTensor (s • transferUnit k R S) = s ⊗ₜ[R] oneOperator k R from
      transfer_ext fun r => by
        rw [contract_transferTensor, contractOn_tmul]
        show s * algebraMap R S r = (1 : Module.End k R) r • s
        rw [Module.End.one_apply, Algebra.smul_def, mul_comm],
      LinearMap.lTensor_tmul, actionMap_apply,
      show toDifferentialOperator k R (oneOperator k R) = 1 from rfl, one_smul]

/-- The tensor product with the transfer module is the inverse image of a module. -/
def inverseImageTransferAppIso :
    (leftTensor (differentialOperators k S) (differentialOperators k R)
      (transferOperators k R S)).obj M ≅ (inverseImage k R S).obj M :=
  LinearEquiv.toModuleIso (show (leftTensor (differentialOperators k S)
      (differentialOperators k R) (transferOperators k R S)).obj M ≃ₗ[differentialOperators k S]
        (inverseImage k R S).obj M from
    { toFun := transferToInverseImage M
      invFun := inverseImageToTransfer M
      map_add' := map_add (transferToInverseImage M)
      map_smul' := transferToInverseImage_leftAction M
      left_inv := inverseImageToTransfer_transferToInverseImage M
      right_inv := transferToInverseImage_inverseImageToTransfer M })

variable (k R S) in
/-- **Inverse image is the tensor product with the transfer module.** -/
def inverseImageTransferIso :
    leftTensor (differentialOperators k S) (differentialOperators k R) (transferOperators k R S) ≅
      inverseImage k R S :=
  NatIso.ofComponents inverseImageTransferAppIso fun {M N} f => leftTensor_hom_ext fun t m => by
    show LinearMap.lTensor S (actionMap N (mulOperator_smul N) (f.hom m)) (transferTensor t) =
      LinearMap.lTensor S (functionsMap f)
        (LinearMap.lTensor S (actionMap M (mulOperator_smul M) m) (transferTensor t))
    rw [← LinearMap.lTensor_comp_apply]
    exact LinearMap.congr_fun (congrArg (LinearMap.lTensor S) (LinearMap.ext fun Q =>
      (f.hom.map_smul (toDifferentialOperator k R Q) m).symm)) _

end SatakeTheory.RankOne.DerivedGeometry

end
