import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldKohno.Reductive
import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldKohno.TensorBraiding
import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldKohno.TensorComparison

/-!
# Coherence of the comparison of tensor products

The comparison of tensor products of deformed weight representations by the exchanged twist is
natural, is the identity at the unit, carries the associator that the twist gauges to `1` to the
rebracketing and the exponential of half the tensor to the scalar of the Cartan part.

## Main results

* `Canon.FormalQuantumGroup.EnvelopingTrivialisation.exists_tensorComparison`
-/

noncomputable section

open scoped TensorProduct
open PowerSeries (C)
open CartanMatrix (Generators)
open Canon.QuantumGroup (formalExp)
open CategoryTheory

attribute [local instance 100] LieRing.ofAssociativeRing

set_option maxSynthPendingDepth 3

namespace Canon.WeightRepresentation

open FiniteType EnvelopingPower FormalQuantumGroup FormalQuantumGroup.Classical

attribute [local instance] endAlgebra endAlgebra_isScalarTower

universe u v

variable {k : Type u} [Field k] {I : Type} [DecidableEq I] {D : CartanDatum I} {X : Type v}
  [AddCommGroup X] {R : RootDatum D X}

variable (V : WeightRepresentation R (1 : (PowerSeries k)ˣ))

/-- A series with trivial counit is the identity at the unit. -/
theorem adicEval_pairEnvAction_unit {u : (PowerSeries (EnvelopingPower k (D.lieAlgebra k) 2))ˣ}
    (h₀ : legUnit ![some 0] u = 1) (h₁ : legUnit ![some 1] u = 1) :
    adicEval (pairEnvAction (unit R 1) V) u.val = 1 ∧
      adicEval (pairEnvAction V (unit R 1)) u.val = 1 := by
  have hl : lieAction (unit R (1 : (PowerSeries k)ˣ)) = 0 :=
    SerreAlgebra.lieHom_ext (fun i => (lieAction_gen _ i).2.1.trans rfl)
      fun i => (lieAction_gen _ i).2.2.trans rfl
  have key : ∀ (A B : WeightRepresentation R (1 : (PowerSeries k)ˣ)) (p : Fin 1 → Option (Fin 2))
      (p' : Fin 2 → Option (Fin 1)), legUnit p u = 1 →
      (∀ i x, pairEnvAction A B (legMap (fun j => (p' j).bind p) (leg i x)) =
        pairEnvAction A B (leg i x)) → adicEval (pairEnvAction A B) u.val = 1 :=
      fun A B p p' hp h => by
    have e : legUnit (fun j => (p' j).bind p) u = 1 := by
      rw [← legUnit_legUnit (f := p) (f' := fun j => (p' j).bind p) (fun j => rfl), hp, map_one]
    have e' := congrArg (fun w : (PowerSeries (EnvelopingPower k (D.lieAlgebra k) 2))ˣ =>
      adicEval (pairEnvAction A B) w.val) e
    simp only [coe_legUnit, Units.val_one, map_one] at e'
    rw [show legMapSeries (fun j => (p' j).bind p) u.val =
      PowerSeries.mapAlgHom (legMap fun j => (p' j).bind p) u.val from
        PowerSeries.ext fun l => by simp [legMapSeries, PowerSeries.mapAlgHom_apply],
      adicEval_map] at e'
    rwa [show (pairEnvAction A B).comp (legMap fun j => (p' j).bind p) = pairEnvAction A B from
      algHom_ext_leg h] at e'
  constructor
  · refine key _ _ ![some 1] ![none, some 0] h₁ fun i x => ?_
    rw [legMap_apply_leg]
    fin_cases i
    · simp [Finset.sum_filter, Fin.sum_univ_two, (pairEnvAction_leg _ _ x).1, hl]
    · simp [Finset.sum_filter, Fin.sum_univ_two]
  · refine key _ _ ![some 0] ![some 0, none] h₀ fun i x => ?_
    rw [legMap_apply_leg]
    fin_cases i
    · simp [Finset.sum_filter, Fin.sum_univ_two]
    · simp [Finset.sum_filter, Fin.sum_univ_two, (pairEnvAction_leg _ _ x).2, hl]

/-- The value of a gauged series on three factors carries the nested comparisons into each
other. -/
theorem adicEval_extendEval_assoc {G : (PowerSeries (EnvelopingPower k (D.lieAlgebra k) 2))ˣ}
    {Φ : (PowerSeries (EnvelopingPower k (D.lieAlgebra k) 3))ˣ}
    (hG : legUnit ![some 0, some 1, none] G * legUnit ![some 0, some 0, some 1] G =
      legUnit ![none, some 0, some 1] G * legUnit ![some 0, some 1, some 1] G * Φ)
    (U V W : WeightRepresentation R (1 : (PowerSeries k)ˣ)) (u : U.space) (v : V.space)
    (w : W.space) :
    TensorProduct.assoc _ U.space V.space W.space
        (adicEval (extendEval (pairEnvAction U V) (lieAction W)) Φ.val
          (adicEval (pairEnvAction (tensor U V) W) G⁻¹.val
            (adicEval (pairEnvAction U V) G⁻¹.val (u ⊗ₜ v) ⊗ₜ[PowerSeries k] w))) =
      adicEval (pairEnvAction U (tensor V W)) G⁻¹.val
        (u ⊗ₜ[PowerSeries k] adicEval (pairEnvAction V W) G⁻¹.val (v ⊗ₜ w)) := by
  set T := extendEval (pairEnvAction U V) (lieAction W) with hT
  have h0 : ∀ x, T (leg 0 x) = ((lieAction U x).rTensor V.space).rTensor W.space := fun x =>
    (extendEval_leg_castSucc _ _ (0 : Fin 2) x).trans (by rw [(pairEnvAction_leg U V x).1])
  have h1 : ∀ x, T (leg 1 x) = ((lieAction V x).lTensor U.space).rTensor W.space := fun x =>
    (extendEval_leg_castSucc _ _ (1 : Fin 2) x).trans (by rw [(pairEnvAction_leg U V x).2])
  have h2 : ∀ x, T (leg 2 x) = (lieAction W x).lTensor (U.space ⊗[PowerSeries k] V.space) :=
    extendEval_leg_last _ _
  have a₁ := LinearMap.congr_fun (adicEval_legMapSeries_intertwine T (pairEnvAction (tensor U V) W)
    ![some 0, some 0, some 1] LinearMap.id (fun i x => by
      fin_cases i
      · simp [Finset.sum_filter, Fin.sum_univ_three, h0, h1, (pairEnvAction_leg _ _ x).1]
        rw [lieAction_tensor, LinearMap.rTensor_add]
      · simp [Finset.sum_filter, Fin.sum_univ_three, h2, (pairEnvAction_leg _ _ x).2])
    G⁻¹.val) (adicEval (pairEnvAction U V) G⁻¹.val (u ⊗ₜ v) ⊗ₜ[PowerSeries k] w)
  have a₂ : adicEval T (legMapSeries ![some 0, some 1, none] G⁻¹.val) =
      (adicEval (pairEnvAction U V) G⁻¹.val).rTensor W.space := by
    rw [adicEval_rTensor]
    refine (LinearMap.id_comp _).symm.trans ((adicEval_legMapSeries_intertwine T
      (rightFactor.comp (pairEnvAction U V)) _ LinearMap.id (fun i x => ?_) G⁻¹.val).trans
      (LinearMap.comp_id _))
    fin_cases i <;>
      simp [Finset.sum_filter, Fin.sum_univ_three, h0, h1, pairEnvAction_leg]
  have a₃ := adicEval_legMapSeries_intertwine T (pairEnvAction U (tensor V W))
    ![some 0, some 1, some 1]
    (TensorProduct.assoc (PowerSeries k) U.space V.space W.space).toLinearMap
    (fun i x => TensorProduct.ext_threefold fun u v w => by
      fin_cases i
      · simp [Finset.sum_filter, Fin.sum_univ_three, h0, (pairEnvAction_leg _ _ x).1]
      · simp [Finset.sum_filter, Fin.sum_univ_three, h1, h2, (pairEnvAction_leg _ _ x).2]
        rw [show lieAction (tensor V W) x (v ⊗ₜ[PowerSeries k] w) = _ from
          LinearMap.congr_fun (lieAction_tensor V W x) (v ⊗ₜ w)]
        simp [TensorProduct.tmul_add]) G⁻¹.val
  have a₄ := adicEval_legMapSeries_intertwine T (leftFactor.comp (pairEnvAction V W))
    ![none, some 0, some 1]
    (TensorProduct.assoc (PowerSeries k) U.space V.space W.space).toLinearMap
    (fun i x => TensorProduct.ext_threefold fun u v w => by
      fin_cases i <;>
        simp [Finset.sum_filter, Fin.sum_univ_three, h1, h2, pairEnvAction_leg]) G⁻¹.val
  rw [← adicEval_lTensor] at a₄
  have e : Φ.val * legMapSeries ![some 0, some 0, some 1] G⁻¹.val *
        legMapSeries ![some 0, some 1, none] G⁻¹.val =
      legMapSeries ![some 0, some 1, some 1] G⁻¹.val *
        legMapSeries ![none, some 0, some 1] G⁻¹.val := by
    have hu : Φ * legUnit ![some 0, some 0, some 1] G⁻¹ * legUnit ![some 0, some 1, none] G⁻¹ =
        legUnit ![some 0, some 1, some 1] G⁻¹ * legUnit ![none, some 0, some 1] G⁻¹ := by
      rw [map_inv, map_inv, map_inv, map_inv, ← mul_inv_rev, mul_assoc, ← mul_inv_rev, hG]
      group
    simpa [coe_legUnit] using congrArg Units.val hu
  simp only [LinearMap.comp_apply, LinearMap.id_apply] at a₁
  rw [← a₁, ← LinearMap.rTensor_tmul W.space (adicEval (pairEnvAction U V) G⁻¹.val), ← a₂,
    ← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul, mul_assoc, ← mul_assoc,
    e, map_mul, Module.End.mul_apply]
  exact (LinearMap.congr_fun a₃ _).trans (congrArg _ ((LinearMap.congr_fun a₄ _).trans rfl))

variable {t : D.lieAlgebra k ⊗[k] D.lieAlgebra k} {Φ : FreeSeries k (Fin 2)}

/-- The value of the associator is the sum of its series at the actions on the pairs. -/
theorem isAdicSum_seriesTerm_pairAction (U V W : WeightRepresentation R (1 : (PowerSeries k)ˣ)) :
    IsAdicSum (seriesTerm Φ ((pairAction U V t).rTensor W.space)
        (lastPair U V W (pairAction V W t)))
      (adicEval (extendEval (pairEnvAction U V) (lieAction W)) (associatorAt t Φ)) := by
  set T := extendEval (pairEnvAction U V) (lieAction W) with hT
  have ha : ∀ t, T (placeTwo 0 1 t) = (pairAction U V t).rTensor W.space := fun t => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add a c ha hc => simp only [map_add, ha, hc, LinearMap.rTensor_add]
    | tmul a c =>
      rw [placeTwo_tmul, map_mul, hT, show leg (k := k) (0 : Fin 3) a = leg (0 : Fin 2).castSucc a
        from rfl, show leg (k := k) (1 : Fin 3) c = leg (1 : Fin 2).castSucc c from rfl,
        extendEval_leg_castSucc, extendEval_leg_castSucc, (pairEnvAction_leg U V a).1,
        (pairEnvAction_leg U V c).2, pairAction_tmul, LinearMap.rTensor_mul]
  have hb : ∀ t, T (placeTwo 1 2 t) = lastPair U V W (pairAction V W t) := fun t => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add a c ha hc => simp only [map_add, ha, hc]
    | tmul a c =>
      rw [placeTwo_tmul, map_mul, hT, show leg (k := k) (1 : Fin 3) a = leg (1 : Fin 2).castSucc a
        from rfl, show leg (k := k) (2 : Fin 3) c = leg (Fin.last 2) c from rfl,
        extendEval_leg_castSucc, extendEval_leg_last, (pairEnvAction_leg U V a).2,
        pairAction_tmul]
      exact TensorProduct.ext_threefold fun u v w => by simp [lastPair_apply]
  intro N m
  obtain ⟨r, hr⟩ := adicSum_spec (k := k)
    (fun n => T (PowerSeries.coeff n (associatorAt t Φ))) N
  have hterm : ∀ n, T (PowerSeries.coeff n (associatorAt t Φ)) =
      seriesTerm Φ ((pairAction U V t).rTensor W.space)
        (lastPair U V W (pairAction V W t)) n := fun n => by
    rw [seriesTerm_eq_lift, associatorAt, PowerSeries.coeff_mk]
    refine AlgHom.congr_fun (φ₁ := T.comp (FreeAlgebra.lift k _))
      (FreeAlgebra.hom_ext (funext fun i => ?_)) _
    fin_cases i <;> simp [ha, hb]
  refine ⟨r m, ?_⟩
  rw [← adicEval_apply] at hr
  simp only [hterm] at hr
  simpa [LinearMap.sum_apply] using LinearMap.congr_fun hr m

end Canon.WeightRepresentation

namespace Canon.FormalQuantumGroup.EnvelopingTrivialisation

open FiniteType EnvelopingPower WeightRepresentation FormalQuantumGroup.Classical

attribute [local instance] endAlgebra endAlgebra_isScalarTower

universe u v

variable {k : Type u} [Field k] [CharZero k] {I : Type} [DecidableEq I] {D : CartanDatum I}
  {d : I → kˣ} (τ : EnvelopingTrivialisation D d) {X : Type v} [AddCommGroup X]
  {R : RootDatum D X} (hD : D.IsFiniteType) {q : (PowerSeries k)ˣ}
  (hq : ∀ i, q ^ D.d i = FormalQuantumGroup.q d i)
  {F : (PowerSeries (EnvelopingPower k (D.lieAlgebra k) 2))ˣ}
  (hs : PreservesComul d τ.series
    (HAdic.twistComul (envelopingComul k (D.lieAlgebra k)) F))
  (hF : ∀ (i : I) n, Commute
    (leg (0 : Fin 2) (serreGen D k (.H i)) + leg 1 (serreGen D k (.H i)))
    (PowerSeries.coeff n F.val))
  {t : D.lieAlgebra k ⊗[k] D.lieAlgebra k} {Φ : FreeSeries k (Fin 2)}

variable {R₀ : PowerSeries (⨂[k] _ : Fin 2, Free I k)}
  {Rm E : (PowerSeries (EnvelopingPower k (D.lieAlgebra k) 2))ˣ}

include hs hF in
/-- Natural isomorphisms of the deformed tensor product with the tensor product of the
deformations, the identity at the unit, which carry the associator to the rebracketing and the
exponential of half the tensor to the scalar of the Cartan part on highest vectors. -/
theorem exists_tensorComparison [Fintype I]
    (hd : ∀ i j, (d i : k) * (D.a i j : k) = d j * (D.a j i : k))
    (hF₀ : legUnit ![some 0] F = 1) (hF₁ : legUnit ![some 1] F = 1)
    (hR₀ : IsStandardRMatrix D.a d R₀) (hRm : Rm.val = HAdic.extend (powerMap τ.series 2) R₀)
    (hE : E.val = halfExp t) (hgauge : gaugedRMatrix F Rm = E)
    (hswap : legUnit ![some 1, some 0] E = E)
    (hΦ : (gaugedAssociator F).val = associatorAt t Φ)
    (hskew : legUnit ![some 2, some 1, some 0] (gaugedAssociator F) = (gaugedAssociator F)⁻¹) :
    ∃ J : ∀ V W : WeightRepresentation R (1 : (PowerSeries k)ˣ),
      tensor (τ.deform V hD hq) (τ.deform W hD hq) ≅ τ.deform (tensor V W) hD hq,
      (∀ {V V' W W' : WeightRepresentation R (1 : (PowerSeries k)ˣ)} (f : V ⟶ V')
        (g : W ⟶ W'),
        tensorHom ((τ.deformFunctor hD hq).map f) ((τ.deformFunctor hD hq).map g) ≫ (J V' W').hom =
          (J V W).hom ≫ (τ.deformFunctor hD hq).map (tensorHom f g)) ∧
      (∀ V : WeightRepresentation R (1 : (PowerSeries k)ˣ),
        (J (unit R 1) V).hom.toLinearMap = LinearMap.id ∧
          (J V (unit R 1)).hom.toLinearMap = LinearMap.id) ∧
      (∀ (U V W : WeightRepresentation R (1 : (PowerSeries k)ˣ))
        (P : Module.End (PowerSeries k)
          ((U.space ⊗[PowerSeries k] V.space) ⊗[PowerSeries k] W.space)),
        IsAdicSum (seriesTerm Φ ((pairAction U V t).rTensor W.space)
          (lastPair U V W (pairAction V W t))) P →
        ∀ (u : U.space) (v : V.space) (w : W.space),
          TensorProduct.assoc _ U.space V.space W.space
              (P ((J (tensor U V) W).hom.toLinearMap
                ((J U V).hom.toLinearMap (u ⊗ₜ v) ⊗ₜ w))) =
            (J U (tensor V W)).hom.toLinearMap (u ⊗ₜ (J V W).hom.toLinearMap (v ⊗ₜ w))) ∧
      (∀ (V W : WeightRepresentation R (1 : (PowerSeries k)ˣ))
        (P : Module.End (PowerSeries k) (V.space ⊗[PowerSeries k] W.space)),
        IsAdicSum (expTerm (C (algebraMap ℚ k (1 / 2)) • pairAction V W t)) P →
          ∀ μ, ∀ u ∈ V.weightSpace μ, (∀ i, (τ.deform V hD hq).E i u = 0) →
            ∀ ν, ∀ y ∈ W.weightSpace ν,
              (J W V).inv.toLinearMap (TensorProduct.comm _ V.space W.space
                (P ((J V W).hom.toLinearMap (u ⊗ₜ y)))) =
                (formalExp (algebraMap ℚ k (1 / 2) * ∑ j, rootCoefficient R hD μ j *
                  (R.coroot j ν : k) * d j) : PowerSeries k) • (y ⊗ₜ[PowerSeries k] u)) := by
  refine ⟨fun V W => τ.tensorComparison hD hq hs V W hF, fun {V V' W W'} f g => hom_ext ?_,
    fun V => ?_,
    fun U V W P hP u v w => ?_, fun V W P hP μ u hu hu0 ν y hy =>
      braiding_value τ hD hd hR₀ hRm hE hgauge hswap hq V W hP hu hu0 hy⟩
  · refine (adicEval_intertwine (pairEnvAction V W) (pairEnvAction V' W')
      (TensorProduct.map f.toLinearMap g.toLinearMap) (intertwine_of_legs fun i x => ?_) _).symm
    refine TensorProduct.ext' fun v w => ?_
    fin_cases i
    · simp only [Fin.zero_eta, (pairEnvAction_leg _ _ x).1, LinearMap.comp_apply,
        LinearMap.rTensor_tmul, TensorProduct.map_tmul]
      exact congrArg (· ⊗ₜ _) (LinearMap.congr_fun (lieAction_natural f x) v)
    · simp only [Fin.mk_one, (pairEnvAction_leg _ _ x).2, LinearMap.comp_apply,
        LinearMap.lTensor_tmul, TensorProduct.map_tmul]
      exact congrArg (_ ⊗ₜ ·) (LinearMap.congr_fun (lieAction_natural g x) w)
  · have c₀ : legUnit ![some (0 : Fin 2)] (legUnit ![some 1, some 0] F)⁻¹ = 1 := by
      rw [map_inv, legUnit_legUnit (f' := ![some 1]) (by decide), hF₁, inv_one]
    have c₁ : legUnit ![some (1 : Fin 2)] (legUnit ![some 1, some 0] F)⁻¹ = 1 := by
      rw [map_inv, legUnit_legUnit (f' := ![some 0]) (by decide), hF₀, inv_one]
    exact ⟨(adicEval_pairEnvAction_unit V c₀ c₁).1, (adicEval_pairEnvAction_unit V c₀ c₁).2⟩
  · rw [IsAdicSum.unique hP (isAdicSum_seriesTerm_pairAction U V W), ← hΦ]
    exact adicEval_extendEval_assoc (cocycle_swap hskew) U V W u v w

end Canon.FormalQuantumGroup.EnvelopingTrivialisation

end
