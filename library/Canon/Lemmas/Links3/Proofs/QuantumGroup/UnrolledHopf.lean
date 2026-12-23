/-
The two presentations of the restricted unrolled quantum group of `sl(2)` agree as Hopf algebras.
-/
import Canon.Lemmas.LinearAlgebra.SpectralProjection
import Canon.Lemmas.QuantumSl2.Unrolled.WeightVector
import Canon.Other.Proofs.QuantumGroup.Unrolled.RMatrix
import Canon.RepresentationTheory.QuantumGroup.Unrolled.BraidingTwist
import Canon.RingTheory.HopfAlgebra.Spherical.HopfLaws

/-!
# The restricted unrolled quantum group of `sl(2)`, twice presented

`Canon.UnrolledQuantumGroup.Carrier r` and the official `QuantumSl2.Restricted ℂ q r`, at
`q = exp (π i / r)`, are presented by the same generators and relations.  The algebra isomorphism
that matches the generators respects the coproducts, the counits and the antipodes.  Along it the
weight modules of the two algebras correspond, and so do the operators `q ^ (H ⊗ H / 2)`.

## Main definitions

* `Published3.Links.unrolledEquiv r`: the isomorphism of algebras.
* `Published3.Links.weightModuleEquiv r`: the bijection of the weight modules.

## Main results

* `Published3.Links.existsUnique_unrolledEquiv`: the isomorphism is the only algebra map that
  matches the generators.
* `Published3.Links.unrolledEquiv_comul`, `Published3.Links.unrolledEquiv_counit`,
  `Published3.Links.unrolledEquiv_antipode`: it respects the structure maps.
* `Published3.Links.qPowHH_eq_qHH`: the operators `q ^ (H ⊗ H / 2)` agree.
-/

noncomputable section

open scoped TensorProduct
open QuantumSl2 QuantumSl2.Restricted

namespace Published3.Links

variable (r : ℕ)

/-- The square of `q = exp (π i / r)` is `q ^ 2` as a complex power. -/
theorem qRootUnit_sq : ((qRootUnit r : ℂˣ) : ℂ) ^ 2 = Canon.qPow r 2 := by
  simpa [qRootUnit, qPow, Canon.qPow] using (Canon.qPow_nat_mul r 2 1).symm

/-- The square of `q⁻¹` is `q ^ (-2)` as a complex power. -/
theorem qRootUnit_inv_sq : (((qRootUnit r)⁻¹ : ℂˣ) : ℂ) ^ 2 = Canon.qPow r (-2) := by
  rw [Units.val_inv_eq_inv_val, inv_pow, qRootUnit_sq, Canon.qPow_neg]

/-- The difference `q - q⁻¹` is the bracket `{1}`. -/
theorem qRootUnit_sub_inv :
    ((qRootUnit r : ℂˣ) : ℂ) - (((qRootUnit r)⁻¹ : ℂˣ) : ℂ) = Canon.qBracket r 1 := by
  rw [Units.val_inv_eq_inv_val, Canon.qBracket, Canon.qPow_neg]
  rfl

/-- The five generators in the second presentation. -/
def unrolledGen : GeneratorH → Canon.UnrolledQuantumGroup.Carrier r
  | .E => Canon.UnrolledQuantumGroup.E
  | .F => Canon.UnrolledQuantumGroup.F
  | .K => Canon.UnrolledQuantumGroup.K
  | .Kinv => Canon.UnrolledQuantumGroup.Kinv
  | .H => Canon.UnrolledQuantumGroup.H

/-- The algebra map from the official presentation that matches the generators. -/
def unrolledHom : Restricted ℂ (qRootUnit r) r →ₐ[ℂ] Canon.UnrolledQuantumGroup.Carrier r :=
  lift (unrolledGen r) fun a b h => by
    open Canon.UnrolledQuantumGroup in
    cases h <;> simp only [map_mul, map_sub, map_neg, map_smul, map_pow, map_one, map_zero,
      FreeAlgebra.lift_ι_apply, unrolledGen, qRootUnit_sq, qRootUnit_inv_sq, qRootUnit_sub_inv]
    exacts [eq_of_rel .H_mul_K, eq_of_rel .H_mul_Kinv, eq_of_rel .H_E, eq_of_rel .H_F,
      eq_of_rel .K_mul_Kinv, eq_of_rel .Kinv_mul_K, eq_of_rel .K_E, eq_of_rel .K_F,
      eq_of_rel .E_F, eq_of_rel .E_pow, eq_of_rel .F_pow]

/-- The algebra map to the official presentation that matches the generators. -/
def unrolledInv : Canon.UnrolledQuantumGroup.Carrier r →ₐ[ℂ] Restricted ℂ (qRootUnit r) r :=
  Canon.UnrolledQuantumGroup.lift (gen .E) (gen .F) (gen .H) (gen .K) (gen .Kinv) fun a b h => by
    cases h
    exacts [KKinv, KinvK, HK, HKinv, HE_sub, HF_sub, (qRootUnit_sq r) ▸ KEKinv,
      (qRootUnit_inv_sq r) ▸ KFKinv, (qRootUnit_sub_inv r) ▸ EF_sub, E_pow, F_pow]

/-- **The two presentations of the restricted unrolled quantum group of `sl(2)` agree**: the
isomorphism of algebras that takes `E`, `F`, `K`, `K⁻¹` and `H` to the generators of the same
name. -/
def unrolledEquiv : Restricted ℂ (qRootUnit r) r ≃ₐ[ℂ] Canon.UnrolledQuantumGroup.Carrier r :=
  AlgEquiv.ofAlgHom (unrolledHom r) (unrolledInv r)
    (by ext <;> simp [unrolledHom, unrolledInv, unrolledGen])
    (algHom_ext_gen fun x => by cases x <;> simp [unrolledHom, unrolledInv, unrolledGen])

variable {r}

/-- The isomorphism takes each generator to the generator of the same name. -/
theorem unrolledEquiv_gen (x : GeneratorH) : unrolledEquiv r (gen x) = unrolledGen r x :=
  lift_gen _ _ x

/-- **The generator `E`**: the isomorphism of the two presentations takes the official generator
`E` to `Canon.UnrolledQuantumGroup.E`. -/
theorem unrolledEquiv_E : unrolledEquiv r (gen .E) = Canon.UnrolledQuantumGroup.E :=
  unrolledEquiv_gen _

/-- The generator `F` goes to the generator `F`. -/
theorem unrolledEquiv_F : unrolledEquiv r (gen .F) = Canon.UnrolledQuantumGroup.F :=
  unrolledEquiv_gen _

/-- **The generator `K`**: the isomorphism of the two presentations takes the official generator
`K` to `Canon.UnrolledQuantumGroup.K`. -/
theorem unrolledEquiv_K : unrolledEquiv r (gen .K) = Canon.UnrolledQuantumGroup.K :=
  unrolledEquiv_gen _

/-- The generator `K⁻¹` goes to the generator `K⁻¹`. -/
theorem unrolledEquiv_Kinv : unrolledEquiv r (gen .Kinv) = Canon.UnrolledQuantumGroup.Kinv :=
  unrolledEquiv_gen _

/-- **The generator `H`**: the isomorphism of the two presentations takes the official generator
`H` to `Canon.UnrolledQuantumGroup.H`. -/
theorem unrolledEquiv_H : unrolledEquiv r (gen .H) = Canon.UnrolledQuantumGroup.H :=
  unrolledEquiv_gen _

variable (r) in
/-- The isomorphism of the two presentations is the only algebra map between them that matches the
generators. -/
theorem existsUnique_unrolledEquiv :
    ∃! φ : Restricted ℂ (qRootUnit r) r →ₐ[ℂ] Canon.UnrolledQuantumGroup.Carrier r,
      φ (gen .E) = Canon.UnrolledQuantumGroup.E ∧ φ (gen .F) = Canon.UnrolledQuantumGroup.F ∧
      φ (gen .K) = Canon.UnrolledQuantumGroup.K ∧
      φ (gen .Kinv) = Canon.UnrolledQuantumGroup.Kinv ∧
      φ (gen .H) = Canon.UnrolledQuantumGroup.H := by
  refine ⟨unrolledEquiv r, ⟨unrolledEquiv_E, unrolledEquiv_F, unrolledEquiv_K, unrolledEquiv_Kinv,
    unrolledEquiv_H⟩, fun φ ⟨hE, hF, hK, hK', hH⟩ => algHom_ext_gen fun x => ?_⟩
  cases x
  exacts [hE.trans unrolledEquiv_E.symm, hF.trans unrolledEquiv_F.symm,
    hK.trans unrolledEquiv_K.symm, hK'.trans unrolledEquiv_Kinv.symm,
    hH.trans unrolledEquiv_H.symm]

/-! ### The structure maps -/

section AtLeastTwo

variable [r.AtLeastTwo]

/-- **The coproducts agree**: the isomorphism of the two presentations takes the official coproduct
`QuantumSl2.Restricted.comulHom` to `Canon.UnrolledQuantumGroup.comulHom`. -/
theorem unrolledEquiv_comul (hr : 0 < r) (hq : IsPrimitiveRoot ((qRootUnit r : ℂˣ) : ℂ) (2 * r))
    (a : Restricted ℂ (qRootUnit r) r) :
    Canon.UnrolledQuantumGroup.comulHom r (unrolledEquiv r a) =
      Algebra.TensorProduct.map (unrolledEquiv r).toAlgHom (unrolledEquiv r).toAlgHom
        (comulHom hr hq a) := by
  refine DFunLike.congr_fun (f := (Canon.UnrolledQuantumGroup.comulHom r).comp
    (unrolledEquiv r).toAlgHom) (g := (Algebra.TensorProduct.map (unrolledEquiv r).toAlgHom
      (unrolledEquiv r).toAlgHom).comp _) (algHom_ext_gen fun x => ?_) a
  have h : comulHom hr hq (gen x) = comulGen (qRootUnit r) r x := lift_gen _ _ x
  cases x <;> simp [h, comulGen, unrolledEquiv_gen, unrolledGen,
    Canon.UnrolledQuantumGroup.comulHom]

/-- **The counits agree**: the isomorphism of the two presentations takes the official counit
`QuantumSl2.Restricted.counitHom` to `Canon.UnrolledQuantumGroup.counitHom`. -/
theorem unrolledEquiv_counit (hr : 0 < r) (a : Restricted ℂ (qRootUnit r) r) :
    Canon.UnrolledQuantumGroup.counitHom r (unrolledEquiv r a) = counitHom (qRootUnit r) hr a := by
  refine DFunLike.congr_fun (f := (Canon.UnrolledQuantumGroup.counitHom r).comp
    (unrolledEquiv r).toAlgHom) (algHom_ext_gen fun x => ?_) a
  refine Eq.trans ?_ (lift_gen _ _ x).symm
  cases x <;> simp [unrolledEquiv_gen, unrolledGen, Canon.UnrolledQuantumGroup.counitHom]

omit [r.AtLeastTwo] in
/-- **The antipodes agree**: the isomorphism of the two presentations takes the official antipode
`QuantumSl2.Restricted.antipodeHom` to `Canon.UnrolledQuantumGroup.antipodeHom`, both read as maps
to the opposite algebra. -/
theorem unrolledEquiv_antipode (a : Restricted ℂ (qRootUnit r) r) :
    Canon.UnrolledQuantumGroup.antipodeHom r (unrolledEquiv r a) =
      (unrolledEquiv r).op (antipodeHom (qRootUnit r) r a) := by
  refine DFunLike.congr_fun (f := (Canon.UnrolledQuantumGroup.antipodeHom r).comp
    (unrolledEquiv r).toAlgHom) (g := (unrolledEquiv r).op.toAlgHom.comp _)
    (algHom_ext_gen fun x => ?_) a
  have h : antipodeHom (qRootUnit r) r (gen x) = antipodeGen (qRootUnit r) r x := lift_gen _ _ x
  cases x <;> simp [h, antipodeGen, unrolledEquiv_gen, unrolledGen,
    Canon.UnrolledQuantumGroup.antipodeHom]

/-- The isomorphism of the two presentations is one of Hopf algebras, for the official Hopf
structure `QuantumSl2.Restricted.hopfStructureExpPi` and `Canon.UnrolledQuantumGroup`. -/
theorem unrolledEquiv_hopf (a : Restricted ℂ (qRootUnit r) r) :
    Coalgebra.comul (R := ℂ) (unrolledEquiv r a) =
      Algebra.TensorProduct.map (unrolledEquiv r).toAlgHom (unrolledEquiv r).toAlgHom
        ((hopfStructureExpPi r Nat.AtLeastTwo.prop).comul a) ∧
    Coalgebra.counit (R := ℂ) (unrolledEquiv r a) =
      (hopfStructureExpPi r Nat.AtLeastTwo.prop).counit a ∧
    HopfAlgebra.antipode ℂ (unrolledEquiv r a) =
      unrolledEquiv r ((hopfStructureExpPi r Nat.AtLeastTwo.prop).antipode a).unop :=
  ⟨unrolledEquiv_comul (NeZero.pos r) (isPrimitiveRoot_qRootUnit (NeZero.ne r)) a,
    unrolledEquiv_counit (NeZero.pos r) a, congrArg MulOpposite.unop (unrolledEquiv_antipode a)⟩

/-! ### Weight modules -/

omit [r.AtLeastTwo] in
/-- The action of the second presentation on an official weight module. -/
def weightAction (M : WeightModule.{0} r) :
    Canon.UnrolledQuantumGroup.Carrier r →ₐ[ℂ] Module.End ℂ M :=
  M.ρ.comp (unrolledEquiv r).symm.toAlgHom

omit [r.AtLeastTwo] in
/-- An element of the official algebra acts as its image in the second presentation. -/
theorem weightAction_unrolledEquiv (M : WeightModule.{0} r) (a : Restricted ℂ (qRootUnit r) r) :
    weightAction M (unrolledEquiv r a) = M.ρ a :=
  congrArg M.ρ ((unrolledEquiv r).symm_apply_apply a)

/-- An official weight module as a weight module over the second presentation: the same space, with
the generators acting in the same way. -/
def toOtherWeightModule (M : WeightModule.{0} r) : Canon.UnrolledWeightModule r :=
  ⟨⟨FGModuleCat.of ℂ M, weightAction M⟩, by
    have hH : weightAction M Canon.UnrolledQuantumGroup.H = M.ρ (gen .H) := by
      rw [← unrolledEquiv_H, weightAction_unrolledEquiv]
    have hK : weightAction M Canon.UnrolledQuantumGroup.K = M.ρ (gen .K) := by
      rw [← unrolledEquiv_K, weightAction_unrolledEquiv]
    refine ⟨?_, fun μ x hx => ?_⟩
    · change ⨆ μ, Module.End.eigenspace (weightAction M Canon.UnrolledQuantumGroup.H) μ = ⊤
      rw [hH]
      exact M.iSup_eigenspace
    · change weightAction M Canon.UnrolledQuantumGroup.K x = _
      rw [hK]
      exact M.k_eq_qPow μ x (hH ▸ hx)⟩

/-- A weight module over the second presentation as an official weight module. -/
def ofOtherWeightModule (Y : Canon.UnrolledWeightModule r) : WeightModule.{0} r where
  carrier := Y.obj
  ρ := Y.obj.action.comp (unrolledEquiv r).toAlgHom
  iSup_eigenspace := by
    change ⨆ μ, Module.End.eigenspace (Y.obj.action (unrolledEquiv r (gen .H))) μ = ⊤
    rw [unrolledEquiv_H]
    exact Y.property.1
  k_eq_qPow μ v hv := by
    change Y.obj.action (unrolledEquiv r (gen .K)) v = _
    rw [unrolledEquiv_K]
    change v ∈ Module.End.eigenspace (Y.obj.action (unrolledEquiv r (gen .H))) μ at hv
    rw [unrolledEquiv_H] at hv
    exact Y.property.2 μ v hv

variable (r) in
/-- The weight modules over the two presentations correspond bijectively: the spaces are the same,
and the generators act in the same way. -/
def weightModuleEquiv : WeightModule.{0} r ≃ Canon.UnrolledWeightModule r where
  toFun := toOtherWeightModule
  invFun := ofOtherWeightModule
  left_inv M := by
    have h : ∀ σ (_ : σ = M.ρ) h₁ h₂, (⟨M.carrier, σ, h₁, h₂⟩ : WeightModule.{0} r) = M := by
      rintro _ rfl _ _; rfl
    exact h _ (AlgHom.ext (weightAction_unrolledEquiv M)) _ _
  right_inv Y := by
    refine CategoryTheory.ObjectProperty.FullSubcategory.ext ?_
    refine congrArg (fun σ => Canon.FinDimModule.mk Y.obj.toFGModuleCat σ) (AlgHom.ext fun a => ?_)
    exact congrArg Y.obj.action ((unrolledEquiv r).apply_symm_apply a)

/-- **The operators `q ^ (H ⊗ H / 2)` agree**: on the tensor product of two weight modules,
`Canon.UnrolledQuantumGroup.qPowHH` is the official operator `QuantumSl2.WeightModule.qHH` of the
corresponding official weight modules. -/
theorem qPowHH_eq_qHH (M N : WeightModule.{0} r) :
    Canon.UnrolledQuantumGroup.qPowHH (weightModuleEquiv r M).obj (weightModuleEquiv r N).obj =
      WeightModule.qHH M N := by
  have hH : ∀ (X : WeightModule.{0} r) {μ : ℂ} {v : X}, v ∈ (X.ρ (gen .H)).eigenspace μ →
      v ∈ Canon.UnrolledQuantumGroup.weightSpace (weightModuleEquiv r X).obj μ := fun X μ v hv => by
    change v ∈ Module.End.eigenspace (weightAction X Canon.UnrolledQuantumGroup.H) μ
    rwa [← unrolledEquiv_H, weightAction_unrolledEquiv]
  refine Module.End.ext_tmul_of_iSup_eigenspace M.iSup_eigenspace N.iSup_eigenspace
    fun μ ν v w hv hw => ?_
  rw [← Module.End.mem_eigenspace_iff] at hv hw
  exact (Canon.UnrolledQuantumGroup.qPowHH_tmul (hH M hv) (hH N hw)).trans
    (WeightModule.toModule_directSum_tmul M N (fun i => qPow r (i.1 * i.2 / 2)) μ ν v hv w hw).symm

end AtLeastTwo

end Published3.Links

end
