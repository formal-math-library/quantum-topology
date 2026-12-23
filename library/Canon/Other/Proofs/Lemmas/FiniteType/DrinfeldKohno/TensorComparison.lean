import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldKohno.NestedCoproduct
import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldKohno.PairEnveloping
import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldKohno.WeightFunctor

/-!
# The comparison of tensor products of deformed representations

A twist `F` that preserves the comultiplication of `U_ℏ` and commutes with the Cartan subalgebra
gives, by the value of `G⁻¹` for `G = F₂₁`, an isomorphism between the tensor product of two
deformed weight representations and the deformation of their tensor product.

## Main definitions

* `Canon.FormalQuantumGroup.EnvelopingTrivialisation.tensorComparison`: the isomorphism.

## Main results

* `Canon.FormalQuantumGroup.EnvelopingTrivialisation.tensorComparison_inv`: its inverse is `G`.
-/

noncomputable section

open scoped TensorProduct
open CategoryTheory
open CartanMatrix (Generators)

attribute [local instance 100] LieRing.ofAssociativeRing

set_option maxSynthPendingDepth 3

namespace Canon

universe u v

namespace FiniteType

open EnvelopingPower

variable {k : Type u} [CommRing k] {g : Type u} [LieRing g] [LieAlgebra k g] {x : g}

/-- A twist of weight zero is of weight zero with the legs exchanged. -/
theorem commute_coeff_swap {u : (PowerSeries (EnvelopingPower k g 2))ˣ}
    (h : ∀ n, Commute (leg (0 : Fin 2) x + leg 1 x) (PowerSeries.coeff n u.val)) (n : ℕ) :
    Commute (leg (0 : Fin 2) x + leg 1 x)
      (PowerSeries.coeff n (legUnit ![some 1, some 0] u).val) := by
  have e : legMap ![some (1 : Fin 2), some 0] (leg (0 : Fin 2) x + leg 1 x) =
      leg (k := k) 0 x + leg 1 x := by
    rw [map_add, legMap_apply_leg, legMap_apply_leg]
    simp [Finset.sum_filter, Fin.sum_univ_two, add_comm]
  rw [coe_legUnit, coeff_legMapSeries]
  exact e ▸ (h n).map (legMap ![some 1, some 0])

/-- The inverse of a series of weight zero has weight zero. -/
theorem commute_coeff_inv {u : (PowerSeries (EnvelopingPower k g 2))ˣ}
    (h : ∀ n, Commute (leg (0 : Fin 2) x + leg 1 x) (PowerSeries.coeff n u.val)) (n : ℕ) :
    Commute (leg (0 : Fin 2) x + leg 1 x) (PowerSeries.coeff n u⁻¹.val) := by
  have hc : Commute (PowerSeries.C (leg (0 : Fin 2) x + leg (k := k) 1 x)) u.val :=
    PowerSeries.ext fun m => by
      rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_C]
      exact (h m).eq
  have e := congrArg (PowerSeries.coeff n) hc.units_inv_right.eq
  rwa [PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_C] at e

end FiniteType

namespace WeightRepresentation

open FiniteType EnvelopingPower FormalQuantumGroup FormalQuantumGroup.Classical

attribute [local instance] endAlgebra endAlgebra_isScalarTower

variable {k : Type u} [Field k] [CharZero k] {I : Type} [DecidableEq I] {D : CartanDatum I}
  {X : Type v} [AddCommGroup X] {R : RootDatum D X}
  (V W : WeightRepresentation R (1 : (PowerSeries k)ˣ))

omit [CharZero k] in
/-- A series in the first leg acts on the left factor. -/
theorem adicEval_pairEnvAction_legSeries_zero
    (u : PowerSeries (UniversalEnvelopingAlgebra k (D.lieAlgebra k))) :
    adicEval (pairEnvAction V W) (legSeries 0 u) =
      (adicEval V.envelopingAction u).rTensor W.space := by
  rw [legSeries, adicEval_map, adicEval_rTensor]
  refine congrArg (adicEval · u) (UniversalEnvelopingAlgebra.hom_ext k (LieHom.ext fun x => ?_))
  change pairEnvAction V W (leg 0 x) =
    rightFactor (N := W.space) (V.envelopingAction (UniversalEnvelopingAlgebra.ι k x))
  rw [(pairEnvAction_leg V W x).1, envelopingAction, UniversalEnvelopingAlgebra.lift_ι_apply]
  rfl

omit [CharZero k] in
/-- A series in the second leg acts on the right factor. -/
theorem adicEval_pairEnvAction_legSeries_one
    (u : PowerSeries (UniversalEnvelopingAlgebra k (D.lieAlgebra k))) :
    adicEval (pairEnvAction V W) (legSeries 1 u) =
      (adicEval W.envelopingAction u).lTensor V.space := by
  rw [legSeries, adicEval_map, adicEval_lTensor]
  refine congrArg (adicEval · u) (UniversalEnvelopingAlgebra.hom_ext k (LieHom.ext fun x => ?_))
  change pairEnvAction V W (leg 1 x) =
    leftFactor (M := V.space) (W.envelopingAction (UniversalEnvelopingAlgebra.ι k x))
  rw [(pairEnvAction_leg V W x).2, envelopingAction, UniversalEnvelopingAlgebra.lift_ι_apply]
  rfl

omit [CharZero k] in
/-- The coproduct acts as the tensor product. -/
theorem adicEval_pairEnvAction_comul
    (u : PowerSeries (UniversalEnvelopingAlgebra k (D.lieAlgebra k))) :
    adicEval (pairEnvAction V W) (HAdic.extend (envelopingComul k (D.lieAlgebra k)) u) =
      adicEval (tensor V W).envelopingAction u := by
  refine AlgHom.congr_fun (adicEval_eq (tensor V W).envelopingAction
    ((adicEval (pairEnvAction V W)).comp (HAdic.extend (envelopingComul k _))) (fun a => ?_)
    (by rw [AlgHom.comp_apply, HAdic.extend_X, adicEval_X])) u
  rw [AlgHom.comp_apply, HAdic.extend_apply_C]
  refine AlgHom.congr_fun (φ₁ := (adicEval (pairEnvAction V W)).comp (envelopingComul k _))
    (UniversalEnvelopingAlgebra.hom_ext k (LieHom.ext fun x => ?_)) a
  change adicEval (pairEnvAction V W) (envelopingComul k _ (UniversalEnvelopingAlgebra.ι k x)) =
    (tensor V W).envelopingAction (UniversalEnvelopingAlgebra.ι k x)
  rw [envelopingComul_ι, adicEval_C, map_add, (pairEnvAction_leg V W x).1,
    (pairEnvAction_leg V W x).2, envelopingAction, UniversalEnvelopingAlgebra.lift_ι_apply]
  exact (lieAction_tensor V W x).symm

/-- On a weight vector the exponential of a multiple of `h i` is the exponential of that multiple
of the coroot. -/
theorem adicEval_expSeries_H (c : k) (i : I) {μ : X} {v : V.space} (hv : v ∈ V.weightSpace μ) :
    adicEval V.envelopingAction (expSeries (k := k)
        (c • UniversalEnvelopingAlgebra.ι k (serreGen D k (.H i)))) v =
      (QuantumGroup.formalExp ((R.coroot i μ : k) * c) : PowerSeries k) • v := by
  have hH : V.envelopingAction (UniversalEnvelopingAlgebra.ι k (serreGen D k (.H i))) v =
      PowerSeries.C ((R.coroot i μ : ℤ) : k) • v := by
    rw [(envelopingAction_gen V i).1, map_intCast]
    exact V.weightScalar_apply _ hv
  have e := adicEval_map_apply_eigenvector _ hH
    (expSeries (k := k) (c • (Polynomial.X : Polynomial k)))
  rw [mapAlgHom_expSeries_apply, map_smul, Polynomial.aeval_X] at e
  refine e.trans (congrArg (· • v) ?_)
  rw [mapAlgHom_expSeries_apply, map_smul, Polynomial.aeval_X, expSeries_scalar, smul_eq_mul,
    mul_comm]

omit [CharZero k] in
/-- Coset functions of the weights commute with series in the two legs. -/
theorem commute_weightScalar_pairEnvAction {f : X → PowerSeries k}
    (hf : ∀ μ i, f (μ + R.root i) = f μ)
    (u : PowerSeries (EnvelopingPower k (D.lieAlgebra k) 2)) :
    Commute ((tensor V W).weightScalar f) (adicEval (pairEnvAction V W) u) := by
  refine adicEval_intertwine (pairEnvAction V W) (pairEnvAction V W)
    ((tensor V W).weightScalar f) (intertwine_of_legs fun i x => ?_) u
  have hl : ∀ (U : WeightRepresentation R (1 : (PowerSeries k)ˣ)) (g : X → PowerSeries k),
      (∀ μ i, g (μ + R.root i) = g μ) → ∀ v,
        U.weightScalar g (lieAction U x v) = lieAction U x (U.weightScalar g v) :=
      fun U g hg v => by
    have h := LinearMap.congr_fun
      (U.commute_weightScalar_envelopingAction hg (UniversalEnvelopingAlgebra.ι k x)).eq v
    simpa [envelopingAction] using h
  refine V.ext_tensor W fun μ ν v hv w hw => ?_
  have hfv : ∀ z, (tensor V W).weightScalar f (z ⊗ₜ[PowerSeries k] w) =
      V.weightScalar (fun l => f (l + ν)) z ⊗ₜ w := fun z =>
    LinearMap.congr_fun (f := (tensor V W).weightScalar f ∘ₗ
        (TensorProduct.mk (PowerSeries k) V.space W.space).flip w)
      (g := (TensorProduct.mk (PowerSeries k) V.space W.space).flip w ∘ₗ
        V.weightScalar fun l => f (l + ν))
      (V.ext_weight fun l z hz => by
        refine ((tensor V W).weightScalar_apply _ (V.tmul_mem_tensorWeightSpace W hz hw)).trans ?_
        simp [V.weightScalar_apply _ hz, TensorProduct.smul_tmul']) z
  have hfw : ∀ z, (tensor V W).weightScalar f (v ⊗ₜ[PowerSeries k] z) =
      v ⊗ₜ W.weightScalar (fun l => f (μ + l)) z := fun z =>
    LinearMap.congr_fun (f := (tensor V W).weightScalar f ∘ₗ
        TensorProduct.mk (PowerSeries k) V.space W.space v)
      (g := TensorProduct.mk (PowerSeries k) V.space W.space v ∘ₗ
        W.weightScalar fun l => f (μ + l))
      (W.ext_weight fun l z hz => by
        refine ((tensor V W).weightScalar_apply _ (V.tmul_mem_tensorWeightSpace W hv hz)).trans ?_
        simp [W.weightScalar_apply _ hz]) z
  fin_cases i
  · simp only [Fin.zero_eta, (pairEnvAction_leg V W x).1, LinearMap.comp_apply,
      LinearMap.rTensor_tmul, hfv, hl V (fun l => f (l + ν))
        fun l j => by simp only [add_right_comm l, hf]]
  · simp only [Fin.mk_one, (pairEnvAction_leg V W x).2, LinearMap.comp_apply,
      LinearMap.lTensor_tmul, hfw, hl W (fun l => f (μ + l))
        fun l j => by simp only [← add_assoc, hf]]

/-- A series in the two legs commuting with every `h i` keeps the weights. -/
theorem adicEval_pairEnvAction_mem (hD : D.IsFiniteType)
    {u : PowerSeries (EnvelopingPower k (D.lieAlgebra k) 2)}
    (hu : ∀ i n, Commute (leg (0 : Fin 2) (serreGen D k (.H i)) + leg 1 (serreGen D k (.H i)))
      (PowerSeries.coeff n u))
    {μ : X} {z : (tensor V W).space} (hz : z ∈ (tensor V W).weightSpace μ) :
    adicEval (pairEnvAction V W) u z ∈ (tensor V W).weightSpace μ := by
  have h := (tensor V W).mem_weightSpace_of_commute_of_lie hD
    (x := adicEval (pairEnvAction V W) u) (0 : I →₀ ℤ)
    (fun f hf => commute_weightScalar_pairEnvAction V W hf u) (fun i => ?_) hz
  · rwa [map_zero, add_zero] at h
  · rw [map_zero, Int.cast_zero, zero_smul, sub_eq_zero]
    have e : (tensor V W).weightScalar (fun μ => (R.coroot i μ : PowerSeries k)) =
        pairEnvAction V W (leg 0 (serreGen D k (.H i)) + leg 1 (serreGen D k (.H i))) := by
      rw [map_add, (pairEnvAction_leg V W _).1, (pairEnvAction_leg V W _).2]
      exact (lieAction_gen (tensor V W) i).1.symm.trans (lieAction_tensor V W _)
    rw [e]
    exact (commute_adicEval _ (hu i)).eq

end WeightRepresentation

namespace FormalQuantumGroup.EnvelopingTrivialisation

open FiniteType EnvelopingPower WeightRepresentation FormalQuantumGroup.Classical

attribute [local instance] endAlgebra endAlgebra_isScalarTower

variable {k : Type u} [Field k] [CharZero k] {I : Type} [DecidableEq I] {D : CartanDatum I}
  {d : I → kˣ} (τ : EnvelopingTrivialisation D d) {X : Type v} [AddCommGroup X]
  {R : RootDatum D X} (hD : D.IsFiniteType) {q : (PowerSeries k)ˣ}
  (hq : ∀ i, q ^ D.d i = FormalQuantumGroup.q d i)
  {F : (PowerSeries (EnvelopingPower k (D.lieAlgebra k) 2))ˣ}
  (hs : PreservesComul d τ.series
    (HAdic.twistComul (envelopingComul k (D.lieAlgebra k)) F))

include hs in
/-- The exchanged twist carries the coproduct of the image of `E i` to the opposite coproduct. -/
theorem swap_mul_comul_E (i : I) :
    (legUnit ![some 1, some 0] F).val *
        HAdic.extend (envelopingComul k (D.lieAlgebra k)) (τ.series (freeE i)) =
      (legSeries 1 (τ.series (freeE i)) +
        legSeries 1 (kSeries d i (UniversalEnvelopingAlgebra.ι k (serreGen D k (.H i)))) *
          legSeries 0 (τ.series (freeE i))) * (legUnit ![some 1, some 0] F).val := by
  have e₀ : ![some (0 : Fin 1), none] = fun j : Fin 2 => if j = 0 then some 0 else none :=
    funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
  have e₁ : ![none, some (0 : Fin 1)] = fun j : Fin 2 => if j = 1 then some 0 else none :=
    funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
  have h := swap_mul_diagonal_series hs τ.series_H i
  rwa [e₀, e₁, ← extend_envelopingComul_eq, ← legSeries_eq_legMapSeries,
    ← legSeries_eq_legMapSeries, ← legSeries_eq_legMapSeries] at h

include hs in
/-- The exchanged twist carries the coproduct of the image of `F i` to the opposite coproduct. -/
theorem swap_mul_comul_F (i : I) :
    (legUnit ![some 1, some 0] F).val *
        HAdic.extend (envelopingComul k (D.lieAlgebra k)) (τ.series (freeF i)) =
      (legSeries 1 (τ.series (freeF i)) *
          legSeries 0 (kSeries d i (-UniversalEnvelopingAlgebra.ι k (serreGen D k (.H i)))) +
        legSeries 0 (τ.series (freeF i))) * (legUnit ![some 1, some 0] F).val := by
  have h := hs (PowerSeries.C (freeF i))
  rw [HAdic.extend_apply_C, HAdic.extend_apply_C,
    show comul d (freeF i : Free I k) = legSeries 0 (PowerSeries.C (freeF i)) *
        legSeries 1 (kSeries d i (-freeH i)) + legSeries 1 (PowerSeries.C (freeF i)) by
      rw [comul, freeF, FreeAlgebra.lift_ι_apply]; rfl,
    map_add, map_mul, HAdic.extend_powerMap_legSeries, HAdic.extend_powerMap_legSeries,
    HAdic.extend_powerMap_legSeries, HAdic.extend_apply_C,
    show HAdic.extend τ.series (kSeries d i (-freeH i)) =
        kSeries d i (-UniversalEnvelopingAlgebra.ι k (serreGen D k (.H i))) by
      refine extend_expSeries_of_apply τ.series ?_
      rw [map_smul, map_neg, τ.series_H, ← map_neg (PowerSeries.C)]
      exact (map_smul (constSeries k _) (half d i) _).symm] at h
  rw [← flip_extend_twistComul_mul_swap, ← h, map_add, map_mul]
  simp only [HAdic.flip, HAdic.mapAlgHom_placeLegs_legSeries]
  rfl

variable (V W : WeightRepresentation R (1 : (PowerSeries k)ˣ))

/-- The image of `K i` acts as `K i`. -/
theorem adicEval_kSeries_eq_K (i : I) :
    adicEval W.envelopingAction
        (kSeries d i (UniversalEnvelopingAlgebra.ι k (serreGen D k (.H i)))) =
      (τ.deform W hD hq).K i :=
  W.ext_weight fun μ v hv => by
    refine Eq.trans ?_ ((τ.deform W hD hq).K_apply i hv).symm
    rw [kSeries, adicEval_expSeries_H W _ i hv, KValue, hq, FormalQuantumGroup.q,
      QuantumGroup.formalExp_zpow]
    rfl

/-- The image of `K i⁻¹` acts as `K i⁻¹`. -/
theorem adicEval_kSeries_neg_eq_Kinv (i : I) :
    adicEval W.envelopingAction
        (kSeries d i (-UniversalEnvelopingAlgebra.ι k (serreGen D k (.H i)))) =
      (τ.deform W hD hq).Kinv i :=
  W.ext_weight fun μ v hv => by
    refine Eq.trans ?_ ((τ.deform W hD hq).Kinv_apply i hv).symm
    rw [kSeries, smul_neg, ← neg_smul, adicEval_expSeries_H W _ i hv, KValue, hq,
      FormalQuantumGroup.q, ← zpow_neg, QuantumGroup.formalExp_zpow, Int.cast_neg, neg_mul, mul_neg]
    rfl

include hs in
/-- The exchanged twist intertwines the operators `E i` and `F i`. -/
theorem adicEval_swap_intertwine (i : I) :
    adicEval (pairEnvAction V W) (legUnit ![some 1, some 0] F).val ∘ₗ
        (τ.deform (tensor V W) hD hq).E i =
      (tensor (τ.deform V hD hq) (τ.deform W hD hq)).E i ∘ₗ
        adicEval (pairEnvAction V W) (legUnit ![some 1, some 0] F).val ∧
    adicEval (pairEnvAction V W) (legUnit ![some 1, some 0] F).val ∘ₗ
        (τ.deform (tensor V W) hD hq).F i =
      (tensor (τ.deform V hD hq) (τ.deform W hD hq)).F i ∘ₗ
        adicEval (pairEnvAction V W) (legUnit ![some 1, some 0] F).val := by
  have hE := congrArg (adicEval (pairEnvAction V W)) (τ.swap_mul_comul_E hs i)
  have hF := congrArg (adicEval (pairEnvAction V W)) (τ.swap_mul_comul_F hs i)
  simp only [map_mul, map_add, adicEval_pairEnvAction_comul, adicEval_pairEnvAction_legSeries_zero,
    adicEval_pairEnvAction_legSeries_one, τ.adicEval_kSeries_eq_K hD hq W,
    τ.adicEval_kSeries_neg_eq_Kinv hD hq V] at hE hF
  refine ⟨LinearMap.ext fun z => ?_, LinearMap.ext fun z => ?_⟩
  · refine (LinearMap.congr_fun hE z).trans ?_
    refine LinearMap.congr_fun (f := ((adicEval W.envelopingAction (τ.series (freeE i))).lTensor
        V.space + (show Module.End (PowerSeries k) W.space from (τ.deform W hD hq).K i).lTensor
          V.space *
          (adicEval V.envelopingAction (τ.series (freeE i))).rTensor W.space) ∘ₗ
        adicEval (pairEnvAction V W) (legUnit ![some 1, some 0] F).val)
      (g := (tensor (τ.deform V hD hq) (τ.deform W hD hq)).E i ∘ₗ
        adicEval (pairEnvAction V W) (legUnit ![some 1, some 0] F).val) ?_ z
    refine congrArg (· ∘ₗ adicEval (pairEnvAction V W) _) (TensorProduct.ext' fun v w => ?_)
    exact add_comm (G := V.space ⊗[PowerSeries k] W.space) _ _
  · refine (LinearMap.congr_fun hF z).trans ?_
    refine LinearMap.congr_fun (f := ((adicEval W.envelopingAction (τ.series (freeF i))).lTensor
        V.space * (show Module.End (PowerSeries k) V.space from (τ.deform V hD hq).Kinv i).rTensor
          W.space +
          (adicEval V.envelopingAction (τ.series (freeF i))).rTensor W.space) ∘ₗ
        adicEval (pairEnvAction V W) (legUnit ![some 1, some 0] F).val)
      (g := (tensor (τ.deform V hD hq) (τ.deform W hD hq)).F i ∘ₗ
        adicEval (pairEnvAction V W) (legUnit ![some 1, some 0] F).val) ?_ z
    refine congrArg (· ∘ₗ adicEval (pairEnvAction V W) _) (TensorProduct.ext' fun v w => ?_)
    exact add_comm (G := V.space ⊗[PowerSeries k] W.space) _ _

variable (hF : ∀ (i : I) n, Commute
  (leg (0 : Fin 2) (serreGen D k (.H i)) + leg 1 (serreGen D k (.H i)))
  (PowerSeries.coeff n F.val))

/-- The tensor product of the deformations is the deformation of the tensor product, by the
exchanged twist. -/
def tensorComparison : tensor (τ.deform V hD hq) (τ.deform W hD hq) ≅ τ.deform (tensor V W) hD hq :=
  (isoOfLinearEquiv (V := τ.deform (tensor V W) hD hq)
    (W := tensor (τ.deform V hD hq) (τ.deform W hD hq))
    (LinearMap.GeneralLinearGroup.generalLinearEquiv (PowerSeries k) (tensor V W).space
      (Units.map (adicEval (pairEnvAction V W)).toMonoidHom (legUnit ![some 1, some 0] F)))
    (fun _ _ hz => adicEval_pairEnvAction_mem V W hD (fun i n => commute_coeff_swap (hF i) n) hz)
    (fun _ _ hz => adicEval_pairEnvAction_mem V W hD
      (fun i n => commute_coeff_inv (fun n => commute_coeff_swap (hF i) n) n) hz)
    (fun i z => LinearMap.congr_fun (τ.adicEval_swap_intertwine hD hq hs V W i).1 z)
    fun i z => LinearMap.congr_fun (τ.adicEval_swap_intertwine hD hq hs V W i).2 z).symm

/-- The inverse of the comparison is the value of the exchanged twist. -/
theorem tensorComparison_inv :
    (τ.tensorComparison hD hq hs V W hF).inv.toLinearMap =
      adicEval (pairEnvAction V W) (legUnit ![some 1, some 0] F).val := rfl

end FormalQuantumGroup.EnvelopingTrivialisation

end Canon

end
