/-
The twist of an object from the R-matrix with one leg in the quantum group.
-/
import Canon.Lemmas.StatementNotions.GenusOne.TorusMatrixAction
import Canon.Lemmas.StatementNotions.SmallHopf.Drag
import Canon.Lemmas.StatementNotions.SmallHopf.Ribbon

/-!
# The twist of an object from the R-matrix with one leg in the quantum group

The quantum group `U` acts on a dual object through the antipode `S`.  So the contraction
`x ⊗ u ↦ x ρ(S u)` of `R₂₁ R`, with one leg on an object and the other in `U`, is the double
braiding of the object and its dual at the coevaluation, and this is the inverse square of the
twist.

* `StatementNotions.GenusOne.weightAction_dualObj`: the action on a dual object.
* `StatementNotions.GenusOne.contractLegs_mul`, `HalfRMatrix.IsQuasi.contractLegs_matrix`: the twist
  of an object.
-/

open TensorProduct QuantumGroup ChainFactorization
open ShortProofs.CharacterVariety.Model (dualObj)

noncomputable section

namespace StatementNotions.GenusOne

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {G : ReductiveDatum I Λ} {q : ℂˣ} [Fact (G.IsFrobeniusOrder q)]

/-- The quantum group acts on a dual object through the antipode. -/
theorem weightAction_dualObj (D : RibbonDatum G ℂ q) (V : FreeLusztigRep G ℂ q)
    (u : Uq.latticeSpecialization ℂ G.weightDatum q) : weightAction D (dualObj V).obj u =
      Module.Dual.transpose (R := ℂ) (weightAction D V.obj (HopfAlgebra.antipode ℂ u)) := by
  classical
  obtain ⟨hE, hF, hK⟩ := (Uq.latticeSpecialization.exists_antipode q
    (injective_rootSum_weightDatum G) (k := ℂ)).choose_spec
  set S := (Uq.latticeSpecialization.exists_antipode q
    (injective_rootSum_weightDatum G) (k := ℂ)).choose
  let φ : Uq.latticeSpecialization ℂ G.weightDatum q →ₐ[ℂ]
      Module.End ℂ (Module.Dual ℂ V.obj.V) :=
    AlgHom.ofLinearMap (Module.Dual.transpose (R := ℂ) ∘ₗ (weightAction D V.obj).toLinearMap ∘ₗ
        (MulOpposite.opLinearEquiv ℂ).symm.toLinearMap ∘ₗ S.toLinearMap)
      (by ext f v; simp [Module.Dual.transpose_apply])
      (fun a b => by ext f v; simp [Module.Dual.transpose_apply])
  have hφ (u f v) : φ u f v = f (weightAction D V.obj (MulOpposite.unop (S u)) v) := rfl
  suffices h : weightAction D (dualObj V).obj = φ from DFunLike.congr_fun h u
  have hr (ν : I →₀ ℤ) : weightAction D V.obj (Uq.latticeSpecialization.K ℂ _ q
      (Uq.rootSum G.weightDatum ν)) =
        V.obj.ρ (RestrictedUq.K _ ℂ q (Uq.rootSum G.latticeDatum ν)) := by
    rw [weightAction_K]
    refine V.obj.linearMap_ext fun z v hv => ?_
    rw [V.obj.K_apply _ _ _ hv, V.obj.scale_apply_of_mem _ hv, rootSum_weightDatum,
      (bicharacter_linearCombination D z ν).2]
  have hr1 (i) : weightAction D V.obj (Uq.latticeSpecialization.K ℂ _ q (G.weightDatum.root i)) =
      V.obj.ρ (RestrictedUq.K _ ℂ q (G.latticeDatum.root i)) := by
    have h := hr (Finsupp.single i 1)
    rwa [show Uq.rootSum _ (Finsupp.single i 1) = _ from Uq.rootSum_root G.weightDatum i,
      show Uq.rootSum _ (Finsupp.single i 1) = _ from Uq.rootSum_root G.latticeDatum i] at h
  have hr2 (i) : weightAction D V.obj (Uq.latticeSpecialization.K ℂ _ q (-G.weightDatum.root i)) =
      V.obj.ρ (RestrictedUq.K _ ℂ q (-G.latticeDatum.root i)) := by
    have h := hr (-Finsupp.single i 1)
    rwa [map_neg, map_neg,
      show Uq.rootSum _ (Finsupp.single i 1) = _ from Uq.rootSum_root G.weightDatum i,
      show Uq.rootSum _ (Finsupp.single i 1) = _ from Uq.rootSum_root G.latticeDatum i] at h
  refine Uq.latticeSpecialization.hom_ext (fun i => ?_) (fun i => ?_) fun x => ?_
  · refine (weightAction_E D _ i).trans (?_ : RestrictedUq.contragredient V.obj.ρ _ = φ _)
    refine LinearMap.ext fun f => LinearMap.ext fun v => ?_
    rw [hφ, hE, MulOpposite.unop_op, map_neg, map_mul, weightAction_E, hr2,
      RestrictedUq.contragredient_apply_apply, RestrictedUq.antipodeHom_E]
    simp
  · refine (weightAction_F D _ i).trans (?_ : RestrictedUq.contragredient V.obj.ρ _ = φ _)
    refine LinearMap.ext fun f => LinearMap.ext fun v => ?_
    rw [hφ, hF, MulOpposite.unop_op, map_neg, map_mul, weightAction_F, hr1,
      RestrictedUq.contragredient_apply_apply, RestrictedUq.antipodeHom_F]
    simp
  · refine (weightAction_K D _ x).trans ?_
    refine LusztigRep.linearMap_ext _ fun y (f : Module.Dual ℂ V.obj.V) hf => ?_
    refine (LusztigRep.scale_apply_of_mem _ _ hf).trans (V.obj.linearMap_ext fun z v hv => ?_)
    have h2 := V.obj.scale_apply_of_mem (fun y => (D.bicharacter (-x) y : ℂ)) hv
    refine Eq.trans ?_ (hφ _ _ _).symm
    rw [hK, MulOpposite.unop_op, weightAction_K, h2]
    refine Eq.trans ?_ (map_smul f _ v).symm
    change (D.bicharacter x y : ℂ) • f v = _
    by_cases h : y + z = 0
    · rw [eq_neg_of_add_eq_zero_left h, RibbonDatum.bicharacter, RibbonDatum.bicharacter, map_neg,
        map_neg]
      rfl
    · rw [V.obj.apply_eq_zero_of_mem_dualWeight h hf hv, smul_zero, smul_zero]

/-- The contraction of `x ⊗ u` with the coevaluation of an object, where `u` acts on the dual. -/
theorem coevContract_secondLeg (D : RibbonDatum G ℂ q) (V : FreeLusztigRep G ℂ q)
    (m : Module.End ℂ V.obj.V ⊗[ℂ] Uq.latticeSpecialization ℂ G.weightDatum q) :
    haveI : Module.Finite ℂ V.obj.V := V.property.1
    QuantumDModule.coevContract ℂ V.obj.V (Module.endTensorEndAlgHom (R := ℂ) (S := ℂ) (A := ℂ)
      (secondLeg _ (weightAction D (dualObj V).obj) m)) =
        contractLegs (weightAction D V.obj) m := by
  have : Module.Finite ℂ V.obj.V := V.property.1
  let φ : Module.End ℂ V.obj.V ⊗[ℂ] Uq.latticeSpecialization ℂ G.weightDatum q →ₐ[ℂ]
      Module.End ℂ (V.obj.V ⊗[ℂ] Module.Dual ℂ V.obj.V) :=
    (Module.endTensorEndAlgHom (R := ℂ) (S := ℂ) (A := ℂ)).comp
      (secondLeg _ (weightAction D (dualObj V).obj))
  suffices h : QuantumDModule.coevContract ℂ V.obj.V ∘ₗ φ.toLinearMap =
    contractLegs (weightAction D V.obj) from LinearMap.congr_fun h m
  refine TensorProduct.ext' fun x u => ?_
  have h := QuantumDModule.coevContract_map_mul x
    (Module.Dual.transpose (R := ℂ) (weightAction D V.obj (HopfAlgebra.antipode ℂ u))) 1
  rw [mul_one, QuantumDModule.coevContract_one, mul_one, QuantumDModule.untranspose_transpose,
    ← weightAction_dualObj] at h
  exact h

/-- **The twist of an object** from the R-matrices of the object and its dual, with one leg in the
quantum group. -/
theorem contractLegs_mul {D : RibbonDatum G ℂ q}
    (hD : ∀ x y : Λ, D.bicharacter (orderOf q • x) y = 1) (V : FreeLusztigRep G ℂ q)
    {L L' : Module.End ℂ V.obj.V ⊗[ℂ] Uq.latticeSpecialization ℂ G.weightDatum q}
    (hL : Module.endTensorEndAlgHom (R := ℂ) (S := ℂ) (A := ℂ)
      (secondLeg _ (weightAction D (dualObj V).obj) L) = rMatrix D V (dualObj V))
    (hL' : Module.endTensorEndAlgHom (R := ℂ) (S := ℂ) (A := ℂ)
      (secondLeg _ (weightAction D (dualObj V).obj) L') = rMatrixOp D V (dualObj V)) :
    contractLegs (weightAction D V.obj) (L' * L) = twistSqInv D V := by
  have : Module.Finite ℂ V.obj.V := V.property.1
  have h0 := (((Module.endTensorEndAlgHom (R := ℂ) (S := ℂ) (A := ℂ)).comp
    (secondLeg _ (weightAction D (dualObj V).obj))).map_mul L' L).trans
      (congrArg₂ (· * ·) hL' hL)
  refine (coevContract_secondLeg D V (L' * L)).symm.trans ((congrArg _ h0).trans ?_)
  have h := SmallHopf.coevContract_rTensor_mul V (twistSqInv D V) 1
  rw [mul_one] at h
  refine Eq.trans ?_ (h.trans ?_)
  · exact congrArg (LinearMap.tensorDualToEnd ℂ V.obj.V) (SmallHopf.isDoubleBraidingTwist hD V)
  · exact (congrArg _ QuantumDModule.coevContract_one).trans (mul_one _)

/-- **The twist of an object** from its half R-matrices. -/
theorem HalfRMatrix.IsQuasi.contractLegs_matrix {P : HalfRMatrix G q} (hP : P.IsQuasi)
    {D : RibbonDatum G ℂ q} (hD : ∀ x y : Λ, D.bicharacter (orderOf q • x) y = 1)
    (V : FreeLusztigRep G ℂ q) :
    contractLegs (weightAction D V.obj) (P.matrix V) = twistSqInv D V :=
  contractLegs_mul hD V (hP.act_lowerMatrix D V _) (hP.act_upperMatrix D V _)

end StatementNotions.GenusOne

end
