import Canon.Other.Proofs.Lemmas.Algebra.Adic.SeriesEnd
import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldKohno.FormalMonodromy
import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldKohno.FormalSpace
import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldKohno.NestedCoproduct
import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldKohno.TensorComparison
import Canon.Other.Proofs.Lemmas.LinearAlgebra.TensorPower.BaseChangeSnoc
import Canon.Other.Proofs.Lemmas.QuantumGroup.TensorPower

/-!
# Tensor powers of the formal deformation

The tensor power of the formal deformation of a module `V` has the space `ℂ⟦ℏ⟧ ⊗ V^{⊗n}`. On it
the nested sum of `x` in one leg and `κ` in the legs after it acts by the recursion that defines
the action of `E i` on a tensor product, `x` and `κ` acting as on the deformation.

## Main definitions

* `Canon.WeightRepresentation.formalPowerEquiv`: the identification of the spaces.

## Main results

* `Canon.WeightRepresentation.formalPowerEquiv_nestedSum`
* `Canon.WeightRepresentation.formalPowerEquiv_nestedSum_E`
* `Canon.WeightRepresentation.formalPowerEquiv_nestedSum_H`
-/

noncomputable section

open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Canon

namespace FiniteType.KZ

variable {g : Type} [LieRing g] [LieAlgebra ℂ g] {V : Type} [AddCommGroup V] [Module ℂ V]
  [LieRingModule g V] [LieModule ℂ g V] {n : ℕ}

open EnvelopingPower

/-- An operator at one place as the map with that factor. -/
theorem placeEnd_eq_map (j : Fin n) (f : Module.End ℂ V) :
    placeEnd V j f = PiTensorProduct.map (Pi.mulSingle j f : Fin n → Module.End ℂ V) :=
  PiTensorProduct.ext (MultilinearMap.ext fun v => by
    simp only [LinearMap.compMultilinearMap_apply, placeEnd_tprod, PiTensorProduct.map_tprod]
    refine congrArg _ (funext fun b => ?_)
    rcases eq_or_ne b j with rfl | h
    · simp
    · simp [h])

/-- Elements of the first legs act on the first factors. -/
theorem placeAction_initialLegs (u : EnvelopingPower ℂ g n) :
    placeAction g V (legMap (initialLegs n) u) ∘ₗ (tensorSnoc ℂ V n).toLinearMap =
      (tensorSnoc ℂ V n).toLinearMap ∘ₗ (placeAction g V u).rTensor V := by
  have h : (placeAction g V).comp (legMap (initialLegs n)) =
      (LinearEquiv.conjAlgEquiv ℂ (tensorSnoc ℂ V n)).toAlgHom.comp
        ((Module.End.rTensorAlgHom ℂ (⨂[ℂ] _ : Fin n, V) V).comp (placeAction g V)) := by
    refine algHom_ext_leg fun i x => LinearMap.ext fun z => ?_
    obtain ⟨z, rfl⟩ := (tensorSnoc ℂ V n).surjective z
    simp only [AlgHom.comp_apply, legMap_apply_leg, AlgEquiv.coe_toAlgHom,
      LinearEquiv.conjAlgEquiv_apply, LinearMap.comp_apply,
      LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    rw [Finset.sum_eq_single i.castSucc, placeAction, lift_leg, placeAction, lift_leg,
      placeLie_apply, placeLie_apply, placeEnd_eq_map, placeEnd_eq_map]
    · exact (LinearMap.congr_fun (map_mulSingle_tensorSnoc _ i) z).symm
    · intro j hj hne
      refine absurd ?_ hne
      have hj := (Finset.mem_filter.1 hj).2
      simp only [initialLegs] at hj
      split_ifs at hj with hjn
      exact Fin.ext (by simp [← Fin.ext_iff.1 (Option.some_injective _ hj)])
    · simp [initialLegs]
  refine LinearMap.ext fun z => ?_
  refine (LinearMap.congr_fun (AlgHom.congr_fun h u) (tensorSnoc ℂ V n z)).trans ?_
  simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, LinearEquiv.conjAlgEquiv_apply,
    LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  rfl

/-- Elements of the last leg act on the last factor. -/
theorem placeAction_onlyLastLeg (u : UniversalEnvelopingAlgebra ℂ g) :
    placeAction g V (legMap (onlyLastLeg n) (PiTensorProduct.singleAlgHom (R := ℂ)
        (A := fun _ : Fin 1 => UniversalEnvelopingAlgebra ℂ g) 0 u)) ∘ₗ
        (tensorSnoc ℂ V n).toLinearMap =
      (tensorSnoc ℂ V n).toLinearMap ∘ₗ
        (UniversalEnvelopingAlgebra.lift ℂ (LieModule.toEnd ℂ g V) u).lTensor
          (⨂[ℂ] _ : Fin n, V) := by
  have h : ((placeAction g V).comp (legMap (onlyLastLeg n))).comp
        (PiTensorProduct.singleAlgHom (R := ℂ)
          (A := fun _ : Fin 1 => UniversalEnvelopingAlgebra ℂ g) 0) =
      (LinearEquiv.conjAlgEquiv ℂ (tensorSnoc ℂ V n)).toAlgHom.comp
        ((Module.End.lTensorAlgHom ℂ V (⨂[ℂ] _ : Fin n, V)).comp
          (UniversalEnvelopingAlgebra.lift ℂ (LieModule.toEnd ℂ g V))) := by
    refine UniversalEnvelopingAlgebra.hom_ext ℂ (LieHom.ext fun x => LinearMap.ext fun z => ?_)
    obtain ⟨z, rfl⟩ := (tensorSnoc ℂ V n).surjective z
    change placeAction g V (legMap (onlyLastLeg n) (leg (0 : Fin 1) x)) (tensorSnoc ℂ V n z) = _
    rw [legMap_apply_leg, Finset.sum_eq_single (Fin.last n), placeAction, lift_leg, placeLie_apply,
      placeEnd_eq_map]
    · simp only [LieHom.comp_apply, AlgHom.toLieHom_apply, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
        LinearEquiv.conjAlgEquiv_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
        LinearEquiv.symm_apply_apply, UniversalEnvelopingAlgebra.lift_ι_apply]
      exact (LinearMap.congr_fun (map_mulSingle_tensorSnoc_last _) z).symm
    · intro j hj hne
      refine absurd ?_ hne
      have hj := (Finset.mem_filter.1 hj).2
      simp only [onlyLastLeg] at hj
      split_ifs at hj with hjn
      exact Fin.ext (by have := j.isLt; simp; omega)
    · simp [onlyLastLeg]
  refine LinearMap.ext fun z => ?_
  refine (LinearMap.congr_fun (AlgHom.congr_fun h u) (tensorSnoc ℂ V n z)).trans ?_
  simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, LinearEquiv.conjAlgEquiv_apply,
    LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  rfl

variable [FiniteDimensional ℂ V]

omit [FiniteDimensional ℂ V] in
/-- The coefficients after the last factor is split off. -/
theorem tensorCoeff_baseChangeSnoc (z : PowerSeries ℂ ⊗[ℂ] (⨂[ℂ] _ : Fin n, V)) (v : V) (m : ℕ) :
    tensorCoeff ℂ _ m (baseChangeSnoc (PowerSeries ℂ) V n (z ⊗ₜ ((1 : PowerSeries ℂ) ⊗ₜ v))) =
      tensorSnoc ℂ V n (tensorCoeff ℂ _ m z ⊗ₜ v) := by
  induction z with
  | zero => simp
  | tmul f x =>
    rw [baseChangeSnoc_tmul, tensorCoeff_tmul, tensorCoeff_tmul, ← TensorProduct.smul_tmul',
      map_smul]
  | add x y hx hy => simp [TensorProduct.add_tmul, hx, hy]

omit [FiniteDimensional ℂ V] in
/-- The coefficients after the last factor is split off, on a constant first part. -/
theorem tensorCoeff_baseChangeSnoc_one (x : ⨂[ℂ] _ : Fin n, V) (w : PowerSeries ℂ ⊗[ℂ] V) (m : ℕ) :
    tensorCoeff ℂ _ m (baseChangeSnoc (PowerSeries ℂ) V n (((1 : PowerSeries ℂ) ⊗ₜ x) ⊗ₜ w)) =
      tensorSnoc ℂ V n (x ⊗ₜ tensorCoeff ℂ V m w) := by
  induction w with
  | zero => simp
  | add w w' hx hy => simp [TensorProduct.tmul_add, hx, hy]
  | tmul f v =>
    rw [← mul_one f, ← smul_eq_mul, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, map_smul,
      tensorCoeff_smul, tensorCoeff_smul, TensorProduct.tmul_sum, map_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [baseChangeSnoc_tmul, tensorCoeff_tmul, tensorCoeff_tmul, TensorProduct.tmul_smul, map_smul,
      TensorProduct.tmul_smul, map_smul]

/-- A series in the first legs acts on the first factors. -/
theorem seriesAction_initialLegs (u : PowerSeries (EnvelopingPower ℂ g n))
    (z : PowerSeries ℂ ⊗[ℂ] (⨂[ℂ] _ : Fin n, V)) (w : PowerSeries ℂ ⊗[ℂ] V) :
    seriesEnd ℂ _ (seriesAction V (n + 1) (legMapSeries (initialLegs n) u))
        (baseChangeSnoc (PowerSeries ℂ) V n (z ⊗ₜ w)) =
      baseChangeSnoc (PowerSeries ℂ) V n (seriesEnd ℂ _ (seriesAction V n u) z ⊗ₜ w) := by
  induction w with
  | zero => simp
  | add w w' hw hw' => simp only [TensorProduct.tmul_add, map_add, hw, hw']
  | tmul f v =>
    rw [← mul_one f, ← smul_eq_mul, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul,
      TensorProduct.tmul_smul, map_smul, map_smul, map_smul]
    congr 1
    refine tensorCoeff_ext fun m => ?_
    rw [tensorCoeff_seriesEnd, tensorCoeff_baseChangeSnoc, tensorCoeff_seriesEnd,
      TensorProduct.sum_tmul, map_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [tensorCoeff_baseChangeSnoc, coeff_seriesAction, coeff_seriesAction, coeff_legMapSeries]
    exact LinearMap.congr_fun (placeAction_initialLegs _) (tensorCoeff ℂ _ p.2 z ⊗ₜ v)

/-- A series in the last leg acts on the last factor. -/
theorem seriesAction_onlyLastLeg (u : PowerSeries (UniversalEnvelopingAlgebra ℂ g))
    (z : PowerSeries ℂ ⊗[ℂ] (⨂[ℂ] _ : Fin n, V)) (w : PowerSeries ℂ ⊗[ℂ] V) :
    seriesEnd ℂ _ (seriesAction V (n + 1) (legMapSeries (onlyLastLeg n) (legSeries (0 : Fin 1) u)))
        (baseChangeSnoc (PowerSeries ℂ) V n (z ⊗ₜ w)) =
      baseChangeSnoc (PowerSeries ℂ) V n (z ⊗ₜ seriesEnd ℂ V
        (PowerSeries.map (UniversalEnvelopingAlgebra.lift ℂ (LieModule.toEnd ℂ g V)).toRingHom u)
          w) := by
  induction z with
  | zero => simp
  | add z z' hz hz' => simp only [TensorProduct.add_tmul, map_add, hz, hz']
  | tmul f x =>
    rw [← mul_one f, ← smul_eq_mul, ← TensorProduct.smul_tmul', ← TensorProduct.smul_tmul',
      ← TensorProduct.smul_tmul', map_smul, map_smul, map_smul]
    congr 1
    refine tensorCoeff_ext fun m => ?_
    rw [tensorCoeff_seriesEnd, tensorCoeff_baseChangeSnoc_one, tensorCoeff_seriesEnd,
      TensorProduct.tmul_sum, map_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [tensorCoeff_baseChangeSnoc_one, coeff_seriesAction, coeff_legMapSeries, legSeries,
      PowerSeries.mapAlgHom_apply, PowerSeries.coeff_map, PowerSeries.coeff_map]
    exact LinearMap.congr_fun (placeAction_onlyLastLeg _) (x ⊗ₜ tensorCoeff ℂ _ p.2 w)

end FiniteType.KZ

namespace WeightRepresentation

open FormalQuantumGroup QuantumGroup FiniteType
open Canon.FormalQuantumGroup.Classical (serreGen)
open CartanMatrix (Generators)

attribute [local instance] endAlgebra endAlgebra_isScalarTower

variable {I : Type} [DecidableEq I] {D : CartanDatum I} {V : Type} [AddCommGroup V] [Module ℂ V]
  [LieRingModule (D.lieAlgebra ℂ) V] [LieModule ℂ (D.lieAlgebra ℂ) V]
  [FiniteDimensional ℂ V] {d : I → ℂˣ} (τ : EnvelopingTrivialisation D d) (hD : D.IsFiniteType)
  {q : (PowerSeries ℂ)ˣ} (hq : ∀ i, q ^ D.d i = FormalQuantumGroup.q d i)

variable (V) in
/-- The tensor power of the deformation has the space `ℂ⟦ℏ⟧ ⊗ V^{⊗n}`. -/
def formalPowerEquiv (n : ℕ) : PowerSeries ℂ ⊗[ℂ] (⨂[ℂ] _ : Fin n, V) ≃ₗ[PowerSeries ℂ]
    ((formalDeformation V τ hD hq).tensorPower n).space :=
  (baseChangeTensorPower (PowerSeries ℂ) V n).trans
    ((formalDeformation V τ hD hq).tensorPowerEquiv n).symm

/-- The identification splits off the last factor. -/
theorem formalPowerEquiv_baseChangeSnoc (n : ℕ) (z : PowerSeries ℂ ⊗[ℂ] (⨂[ℂ] _ : Fin n, V))
    (w : PowerSeries ℂ ⊗[ℂ] V) :
    formalPowerEquiv V τ hD hq (n + 1) (baseChangeSnoc (PowerSeries ℂ) V n (z ⊗ₜ w)) =
      (formalPowerEquiv V τ hD hq n z ⊗ₜ[PowerSeries ℂ] w :
        ((formalDeformation V τ hD hq).tensorPower n).space ⊗[PowerSeries ℂ]
          (formalDeformation V τ hD hq).space) := by
  refine ((formalDeformation V τ hD hq).tensorPowerEquiv (n + 1)).symm_apply_eq.2 ?_
  refine (baseChangeTensorPower_baseChangeSnoc (PowerSeries ℂ) V n z w).trans ?_
  exact congrArg (fun t => tensorSnoc (PowerSeries ℂ) (formalDeformation V τ hD hq).space n
      (t ⊗ₜ[PowerSeries ℂ] w))
    (((formalDeformation V τ hD hq).tensorPowerEquiv n).apply_symm_apply _).symm

/-- A series of the enveloping algebra acts on `ℂ⟦ℏ⟧ ⊗ V` as the series of its actions on `V`. -/
theorem adicEval_envelopingAction_baseChangeOne
    (u : PowerSeries (UniversalEnvelopingAlgebra ℂ (D.lieAlgebra ℂ)))
    (w : PowerSeries ℂ ⊗[ℂ] V) :
    adicEval ((ofLieModule V hD).baseChangeOne (PowerSeries ℂ)).envelopingAction u w =
      seriesEnd ℂ V (PowerSeries.map (UniversalEnvelopingAlgebra.lift ℂ
        (LieModule.toEnd ℂ (D.lieAlgebra ℂ) V)).toRingHom u) w := by
  set π := UniversalEnvelopingAlgebra.lift ℂ (LieModule.toEnd ℂ (D.lieAlgebra ℂ) V)
  refine LinearMap.congr_fun (adicEval_eq_conj_seriesEnd
    ((ofLieModule V hD).baseChangeOne (PowerSeries ℂ)).envelopingAction π
    (LinearEquiv.refl (PowerSeries ℂ) _) (fun a => ?_) u) w
  refine LinearMap.ext fun (z : PowerSeries ℂ ⊗[ℂ] V) => ?_
  induction z with
  | zero => exact (map_zero _).trans (map_zero _).symm
  | add z z' hz hz' =>
    exact (map_add _ z z').trans ((congrArg₂ (· + ·) hz hz').trans (map_add _ z z').symm)
  | tmul f v =>
    exact (envelopingAction_baseChangeOne (ofLieModule V hD) a f v).trans
      (by rw [serreAction_ofLieModule]; rfl)

/-- The nested sum of `x` and `κ` acts by the recursion of their actions on the factors. -/
theorem formalPowerEquiv_nestedSum
    (T : ∀ n, Module.End (PowerSeries ℂ) ((formalDeformation V τ hD hq).tensorPower n).space)
    (κ x : PowerSeries (UniversalEnvelopingAlgebra ℂ (D.lieAlgebra ℂ))) (h₀ : T 0 = 0)
    (hT : ∀ n (z : ((formalDeformation V τ hD hq).tensorPower n).space)
      (w : (formalDeformation V τ hD hq).space),
      T (n + 1) (z ⊗ₜ[PowerSeries ℂ] w) =
        (T n z ⊗ₜ[PowerSeries ℂ]
            adicEval ((ofLieModule V hD).baseChangeOne (PowerSeries ℂ)).envelopingAction κ w +
          z ⊗ₜ[PowerSeries ℂ]
            adicEval ((ofLieModule V hD).baseChangeOne (PowerSeries ℂ)).envelopingAction x w :
          ((formalDeformation V τ hD hq).tensorPower n).space ⊗[PowerSeries ℂ]
            (formalDeformation V τ hD hq).space)) :
    ∀ n y, formalPowerEquiv V τ hD hq n
        (seriesEnd ℂ _ (seriesAction V n
          (nestedSum (legSeries (0 : Fin 1) κ) (legSeries (0 : Fin 1) x) n)) y) =
      T n (formalPowerEquiv V τ hD hq n y)
  | 0, y => by simp [nestedSum, h₀]
  | n + 1, y => by
    obtain ⟨y, rfl⟩ := (baseChangeSnoc (PowerSeries ℂ) V n).surjective y
    induction y with
    | zero => simp
    | add y y' hy hy' => simp only [map_add, hy, hy']
    | tmul z w =>
      rw [nestedSum, map_add, map_mul, map_add, map_mul, LinearMap.add_apply, Module.End.mul_apply,
        KZ.seriesAction_onlyLastLeg, KZ.seriesAction_initialLegs, KZ.seriesAction_onlyLastLeg,
        ← adicEval_envelopingAction_baseChangeOne hD, ← adicEval_envelopingAction_baseChangeOne hD,
        map_add]
      refine (congrArg₂ (· + ·) (formalPowerEquiv_baseChangeSnoc τ hD hq n _ _)
        (formalPowerEquiv_baseChangeSnoc τ hD hq n _ _)).trans ?_
      rw [formalPowerEquiv_nestedSum T κ x h₀ hT n z]
      exact ((congrArg (T (n + 1)) (formalPowerEquiv_baseChangeSnoc τ hD hq n z w)).trans
        (hT n _ w)).symm

/-- The nested sum of the images of `K i` and `E i` acts as `E i` of the power. -/
theorem formalPowerEquiv_nestedSum_E (i : I) (n : ℕ)
    (y : PowerSeries ℂ ⊗[ℂ] (⨂[ℂ] _ : Fin n, V)) :
    formalPowerEquiv V τ hD hq n (seriesEnd ℂ _ (seriesAction V n
        (nestedSum (legSeries (0 : Fin 1)
            (kSeries d i (UniversalEnvelopingAlgebra.ι ℂ (serreGen D ℂ (.H i)))))
          (legSeries (0 : Fin 1) (τ.series (freeE i))) n)) y) =
      ((formalDeformation V τ hD hq).tensorPower n).E i (formalPowerEquiv V τ hD hq n y) := by
  refine formalPowerEquiv_nestedSum τ hD hq (fun n => ((formalDeformation V τ hD hq).tensorPower
    n).E i) _ _ rfl (fun n z w => ?_) n y
  rw [τ.adicEval_kSeries_eq_K hD hq]
  rfl

/-- The nested sum of the image of `h i` acts as the coroot of the weight. -/
theorem formalPowerEquiv_nestedSum_H (i : I) (n : ℕ)
    (y : PowerSeries ℂ ⊗[ℂ] (⨂[ℂ] _ : Fin n, V)) :
    formalPowerEquiv V τ hD hq n (seriesEnd ℂ _ (seriesAction V n
        (nestedSum (legSeries (0 : Fin 1) 1) (legSeries (0 : Fin 1)
          (PowerSeries.C (UniversalEnvelopingAlgebra.ι ℂ (serreGen D ℂ (.H i))))) n)) y) =
      ((formalDeformation V τ hD hq).tensorPower n).weightScalar
        (fun μ => (D.weightLattice.coroot i μ : PowerSeries ℂ))
        (formalPowerEquiv V τ hD hq n y) := by
  set W := formalDeformation V τ hD hq
  refine formalPowerEquiv_nestedSum τ hD hq (fun n => (W.tensorPower n).weightScalar fun μ =>
    (D.weightLattice.coroot i μ : PowerSeries ℂ)) _ _ ?_ (fun n z w => ?_) n y
  · refine (W.tensorPower 0).ext_weight fun μ v hv => ?_
    rcases eq_or_ne μ 0 with rfl | hμ
    · simp [(W.tensorPower 0).weightScalar_apply _ hv]
    · obtain rfl : v = 0 := (Submodule.mem_bot _).1
        ((unit_weightSpace_eq_bot D.weightLattice q hμ).le hv)
      simp
  · rw [map_one, adicEval_C, (envelopingAction_gen _ i).1]
    exact LinearMap.congr_fun
      (f := (tensor (W.tensorPower n) W).weightScalar fun μ =>
        (D.weightLattice.coroot i μ : PowerSeries ℂ))
      (g := ((W.tensorPower n).weightScalar fun μ =>
          (D.weightLattice.coroot i μ : PowerSeries ℂ)).rTensor W.space +
        (W.weightScalar fun μ =>
          (D.weightLattice.coroot i μ : PowerSeries ℂ)).lTensor (W.tensorPower n).space)
      ((W.tensorPower n).ext_tensor W fun μ ν v hv u hu => by
        refine ((tensor (W.tensorPower n) W).weightScalar_apply _
          ((W.tensorPower n).tmul_mem_tensorWeightSpace W hv hu)).trans ?_
        simp [(W.tensorPower n).weightScalar_apply _ hv, W.weightScalar_apply _ hu, map_add,
          add_smul, TensorProduct.smul_tmul', TensorProduct.tmul_smul])
      (z ⊗ₜ w)

end WeightRepresentation

end Canon

end
