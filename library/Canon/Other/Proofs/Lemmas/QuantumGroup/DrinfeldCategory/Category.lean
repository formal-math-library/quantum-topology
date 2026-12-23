import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldTwist.DrinfeldValue
import Canon.Other.Proofs.Lemmas.QuantumGroup.DrinfeldCategory.LegEval

/-!
# Constraints given by invariant series in several legs

An invertible invariant series in three legs gives an associativity constraint on weight
representations at parameter one, one in two legs a braiding, the flip after its action. The
pentagon, the counit condition and the two hexagons of the series make them a braided monoidal
category.

## Main definitions

* `Canon.WeightRepresentation.seriesAssociator`: the constraint of a series in three legs.
* `Canon.WeightRepresentation.seriesBraiding`: the braiding of a series in two legs.
* `Canon.WeightRepresentation.seriesMonoidal`: the monoidal category of a series.

## Main results

* `Canon.WeightRepresentation.exists_braided_seriesMonoidal`
-/

noncomputable section

open scoped TensorProduct
open CategoryTheory
open TensorProduct (assoc comm)

attribute [local instance 100] LieRing.ofAssociativeRing

set_option maxSynthPendingDepth 3

namespace Canon.WeightRepresentation

open FiniteType EnvelopingPower SerreAlgebra

attribute [local instance] endAlgebra endAlgebra_isScalarTower


universe u v w

variable {k : Type u} [Field k] [CharZero k] {I : Type w} [DecidableEq I] [Fintype I]
  {D : CartanDatum I} {X : Type v} [AddCommGroup X] {R : RootDatum D X}
  {ι : Type*} [Fintype ι] (b : Module.Basis ι ℤ X) (hD : D.IsFiniteType)

/-- An invertible invariant series acting through legs that sum to the extended action is an
automorphism of the weight representation. -/
def seriesAut {n : ℕ} (V : WeightRepresentation R (1 : (PowerSeries k)ˣ))
    (ρ : EnvelopingPower k (D.lieAlgebra k × (ι → k)) n →ₐ[k] Module.End (PowerSeries k) V.space)
    (hρ : ∀ x, ρ (∑ i, leg i x) = extendedAction V b hD x)
    (u : (PowerSeries (EnvelopingPower k (D.lieAlgebra k × (ι → k)) n))ˣ)
    (hu : IsInvariantSeries u.val) : V ≅ V :=
  have hc : ∀ x, Commute (extendedAction V b hD x) (adicEval ρ u.val) := fun x =>
    hρ x ▸ commute_adicEval ρ fun l => hu l x
  have hc' : ∀ x, Commute (extendedAction V b hD x) (adicEval ρ (u⁻¹).val) := fun x =>
    Commute.units_inv_right (u := Units.map (adicEval ρ).toRingHom.toMonoidHom u) (hc x)
  { hom := homOfExtended b hD (adicEval ρ u.val) fun x => (hc x).eq.symm
    inv := homOfExtended b hD (adicEval ρ (u⁻¹).val) fun x => (hc' x).eq.symm
    hom_inv_id := hom_ext (by
      change adicEval ρ (u⁻¹).val * adicEval ρ u.val = 1
      rw [← map_mul, u.inv_mul, map_one])
    inv_hom_id := hom_ext (by
      change adicEval ρ u.val * adicEval ρ (u⁻¹).val = 1
      rw [← map_mul, u.mul_inv, map_one]) }

variable (U V W Z : WeightRepresentation R (1 : (PowerSeries k)ˣ))

/-- Three legs sum to the action on the tensor product. -/
theorem tripleEval_sum (x : D.lieAlgebra k × (ι → k)) :
    tripleEval b hD U V W (∑ i, leg i x) = extendedAction (tensor (tensor U V) W) b hD x := by
  rw [Fin.sum_univ_three, map_add, map_add, (tripleEval_leg b hD x).1,
    (tripleEval_leg b hD x).2.1, (tripleEval_leg b hD x).2.2]
  exact TensorProduct.ext_threefold fun u v w => by
    simp [extendedAction_tensor_tmul b hD, TensorProduct.add_tmul]

/-- Two legs sum to the action on the tensor product. -/
theorem pairEval_sum (x : D.lieAlgebra k × (ι → k)) :
    pairEval b hD V W (∑ i, leg i x) = extendedAction (tensor V W) b hD x := by
  rw [Fin.sum_univ_two, map_add, (pairEval_leg V W x).1, (pairEval_leg V W x).2,
    extendedAction_tensor]

/-- The flip at parameter one. -/
def flipIso : tensor V W ≅ tensor W V :=
  have h : ∀ (A B : WeightRepresentation R (1 : (PowerSeries k)ˣ)) x,
      (comm (PowerSeries k) A.space B.space).toLinearMap ∘ₗ extendedAction (tensor A B) b hD x =
        extendedAction (tensor B A) b hD x ∘ₗ (comm (PowerSeries k) A.space B.space).toLinearMap :=
    fun A B x => TensorProduct.ext' fun a c => by
      refine (congrArg (comm (PowerSeries k) A.space B.space)
        (extendedAction_tensor_tmul b hD x a c)).trans
          (Eq.trans ?_ (extendedAction_tensor_tmul b hD x c a).symm)
      simp [add_comm]
  { hom := homOfExtended b hD _ (h V W)
    inv := homOfExtended b hD _ (h W V)
    hom_inv_id := hom_ext (TensorProduct.ext' fun _ _ => rfl)
    inv_hom_id := hom_ext (TensorProduct.ext' fun _ _ => rfl) }

variable (Φ : (PowerSeries (EnvelopingPower k (D.lieAlgebra k × (ι → k)) 3))ˣ)
  (hΦ : IsInvariantSeries Φ.val)
  (E : (PowerSeries (EnvelopingPower k (D.lieAlgebra k × (ι → k)) 2))ˣ)
  (hE : IsInvariantSeries E.val)

/-- The associativity constraint of an invariant series in three legs: its action, then the
rebracketing. -/
def seriesAssociator : tensor (tensor U V) W ≅ tensor U (tensor V W) :=
  seriesAut b hD _ (tripleEval b hD U V W) (tripleEval_sum b hD U V W) Φ hΦ ≪≫ associator U V W

/-- The braiding of an invariant series in two legs: its action, then the flip. -/
def seriesBraiding : tensor V W ≅ tensor W V :=
  seriesAut b hD _ (pairEval b hD V W) (pairEval_sum b hD V W) E hE ≪≫ flipIso b hD V W

variable {U V W Z}

/-- The associativity constraint is natural. -/
theorem seriesAssociator_natural {U' V' W' : WeightRepresentation R (1 : (PowerSeries k)ˣ)}
    (f : U ⟶ U') (g : V ⟶ V') (h : W ⟶ W') :
    tensorHom (tensorHom f g) h ≫ (seriesAssociator b hD U' V' W' Φ hΦ).hom =
      (seriesAssociator b hD U V W Φ hΦ).hom ≫ tensorHom f (tensorHom g h) := by
  refine hom_ext (LinearMap.ext fun y => ?_)
  let F := TensorProduct.map (TensorProduct.map f.toLinearMap g.toLinearMap) h.toLinearMap
  have key : ∀ z, F (adicEval (tripleEval b hD U V W) Φ.val z) =
      adicEval (tripleEval b hD U' V' W') Φ.val (F z) := LinearMap.congr_fun <|
    adicEval_intertwine (tripleEval b hD U V W) (tripleEval b hD U' V' W') F
      (intertwine_of_legs fun i x => by
        have hf := fun u => LinearMap.congr_fun (extendedAction_natural b hD f x) u
        have hg := fun u => LinearMap.congr_fun (extendedAction_natural b hD g x) u
        have hh := fun u => LinearMap.congr_fun (extendedAction_natural b hD h x) u
        simp only [LinearMap.comp_apply] at hf hg hh
        fin_cases i <;> exact TensorProduct.ext_threefold fun u v w => by
          simp [F, tripleEval_leg b hD, hf, hg, hh]) Φ.val
  change assoc (PowerSeries k) U'.space V'.space W'.space
      (adicEval (tripleEval b hD U' V' W') Φ.val (F y)) =
    TensorProduct.map f.toLinearMap (TensorProduct.map g.toLinearMap h.toLinearMap)
      (assoc (PowerSeries k) U.space V.space W.space (adicEval (tripleEval b hD U V W) Φ.val y))
  rw [← key]
  exact (LinearMap.congr_fun (TensorProduct.ext_threefold fun _ _ _ => rfl :
    (assoc (PowerSeries k) U'.space V'.space W'.space).toLinearMap ∘ₗ F =
      TensorProduct.map f.toLinearMap (TensorProduct.map g.toLinearMap h.toLinearMap) ∘ₗ
        (assoc (PowerSeries k) U.space V.space W.space).toLinearMap) _)

/-- The braiding is natural. -/
theorem seriesBraiding_natural {V' W' : WeightRepresentation R (1 : (PowerSeries k)ˣ)}
    (f : V ⟶ V') (g : W ⟶ W') :
    tensorHom f g ≫ (seriesBraiding b hD V' W' E hE).hom =
      (seriesBraiding b hD V W E hE).hom ≫ tensorHom g f := by
  refine hom_ext (LinearMap.ext fun y => ?_)
  let F := TensorProduct.map f.toLinearMap g.toLinearMap
  have key : ∀ z, F (adicEval (pairEval b hD V W) E.val z) =
      adicEval (pairEval b hD V' W') E.val (F z) := LinearMap.congr_fun <|
    adicEval_intertwine (pairEval b hD V W) (pairEval b hD V' W') F
      (intertwine_of_legs fun i x => by
        have hf := fun u => LinearMap.congr_fun (extendedAction_natural b hD f x) u
        have hg := fun u => LinearMap.congr_fun (extendedAction_natural b hD g x) u
        simp only [LinearMap.comp_apply] at hf hg
        fin_cases i <;> exact TensorProduct.ext' fun v w => by
          simp [F, pairEval_leg (b := b) (hD := hD), hf, hg]) E.val
  change comm (PowerSeries k) V'.space W'.space (adicEval (pairEval b hD V' W') E.val (F y)) =
    TensorProduct.map g.toLinearMap f.toLinearMap
      (comm (PowerSeries k) V.space W.space (adicEval (pairEval b hD V W) E.val y))
  rw [← key]
  exact (TensorProduct.map_comm g.toLinearMap f.toLinearMap _).symm

/-- The constraint next to the unit is trivial. -/
theorem seriesAssociator_triangle (hε : legMapSeries ![some 0, some 2] Φ.val = 1) :
    (seriesAssociator b hD U (unit R 1) W Φ hΦ).hom ≫ tensorHom (𝟙 U) (leftUnitor W).hom =
      tensorHom (rightUnitor U).hom (𝟙 W) := by
  refine hom_ext (LinearMap.ext fun y => ?_)
  let f := (TensorProduct.rid (PowerSeries k) U.space).toLinearMap.rTensor W.space
  have key := adicEval_intertwine_legMapSeries (tripleEval b hD U (unit R 1) W)
    (pairEval b hD U W) ![some 0, some 2] f (fun i x => by
      fin_cases i <;> exact TensorProduct.ext_threefold fun u r w => by
        simp [f, tripleEval_leg b hD, pairEval_leg (b := b) (hD := hD), Finset.sum_filter,
          Fin.sum_univ_two, extendedAction_unit R b hD]) Φ.val
  rw [hε, map_one] at key
  change TensorProduct.map LinearMap.id (TensorProduct.lid (PowerSeries k) W.space).toLinearMap
      (assoc (PowerSeries k) U.space (PowerSeries k) W.space
        (adicEval (tripleEval b hD U (unit R 1) W) Φ.val y)) = f y
  refine Eq.trans ?_ (LinearMap.congr_fun key y)
  exact LinearMap.congr_fun (TensorProduct.ext_threefold fun u r w =>
      (TensorProduct.smul_tmul r u w).symm :
    TensorProduct.map LinearMap.id (TensorProduct.lid (PowerSeries k) W.space).toLinearMap ∘ₗ
      (assoc (PowerSeries k) U.space (PowerSeries k) W.space).toLinearMap = f) _

/-- The constraint of the first three factors acts through the first three legs. -/
theorem quadEval_whiskerRight :
    (adicEval (tripleEval b hD U V W) Φ.val).rTensor Z.space =
      adicEval (quadEval b hD U V W Z) (legMapSeries ![some 0, some 1, some 2, none] Φ.val) := by
  rw [adicEval_rTensor]
  refine (adicEval_legMapSeries_intertwine (quadEval b hD U V W Z) _
    ![some 0, some 1, some 2, none] LinearMap.id (fun i x => ?_) Φ.val).symm
  fin_cases i <;> exact TensorProduct.ext_fourfold fun _ _ _ _ => by
    simp [quadEval_leg b hD, tripleEval_leg b hD, Finset.sum_filter, Fin.sum_univ_four]

/-- The constraint with the middle factors grouped acts through the middle legs doubled. -/
theorem quadEval_middle :
    (assoc (PowerSeries k) U.space V.space W.space).toLinearMap.rTensor Z.space ∘ₗ
        adicEval (quadEval b hD U V W Z)
          (legMapSeries ![some 0, some 1, some 1, some 2] Φ.val) =
      adicEval (tripleEval b hD U (tensor V W) Z) Φ.val ∘ₗ
        (assoc (PowerSeries k) U.space V.space W.space).toLinearMap.rTensor Z.space :=
  adicEval_legMapSeries_intertwine (quadEval b hD U V W Z) (tripleEval b hD U (tensor V W) Z) _ _
    (fun i x => by
      fin_cases i <;> exact TensorProduct.ext_fourfold fun _ _ _ _ => by
        simp [quadEval_leg b hD, tripleEval_leg b hD, Finset.sum_filter, Fin.sum_univ_four,
          extendedAction_tensor_tmul b hD, TensorProduct.add_tmul, TensorProduct.tmul_add]) Φ.val

/-- The constraint of the last three factors acts through the last three legs. -/
theorem quadEval_whiskerLeft :
    ((assoc (PowerSeries k) U.space (V.space ⊗[PowerSeries k] W.space) Z.space).toLinearMap ∘ₗ
        (assoc (PowerSeries k) U.space V.space W.space).toLinearMap.rTensor Z.space) ∘ₗ
      adicEval (quadEval b hD U V W Z) (legMapSeries ![none, some 0, some 1, some 2] Φ.val) =
      (adicEval (tripleEval b hD V W Z) Φ.val).lTensor U.space ∘ₗ
        (assoc (PowerSeries k) U.space (V.space ⊗[PowerSeries k] W.space) Z.space).toLinearMap ∘ₗ
          (assoc (PowerSeries k) U.space V.space W.space).toLinearMap.rTensor Z.space := by
  rw [adicEval_lTensor]
  refine adicEval_legMapSeries_intertwine (quadEval b hD U V W Z) _
    ![none, some 0, some 1, some 2] _ (fun i x => ?_) Φ.val
  fin_cases i <;> exact TensorProduct.ext_fourfold fun _ _ _ _ => by
    simp [quadEval_leg b hD, tripleEval_leg b hD, Finset.sum_filter, Fin.sum_univ_four]

/-- The constraint with the first factors grouped acts through the first legs doubled. -/
theorem quadEval_left :
    adicEval (quadEval b hD U V W Z) (legMapSeries ![some 0, some 0, some 1, some 2] Φ.val) =
      adicEval (tripleEval b hD (tensor U V) W Z) Φ.val :=
  adicEval_legMapSeries_intertwine (quadEval b hD U V W Z) (tripleEval b hD (tensor U V) W Z)
    ![some 0, some 0, some 1, some 2] LinearMap.id (fun i x => by
      fin_cases i <;> exact TensorProduct.ext_fourfold fun _ _ _ _ => by
        simp [quadEval_leg b hD, tripleEval_leg b hD, Finset.sum_filter, Fin.sum_univ_four,
          extendedAction_tensor_tmul b hD, TensorProduct.add_tmul]) Φ.val

/-- The constraint with the last factors grouped acts through the last legs doubled. -/
theorem quadEval_right :
    (assoc (PowerSeries k) (U.space ⊗[PowerSeries k] V.space) W.space Z.space).toLinearMap ∘ₗ
        adicEval (quadEval b hD U V W Z)
          (legMapSeries ![some 0, some 1, some 2, some 2] Φ.val) =
      adicEval (tripleEval b hD U V (tensor W Z)) Φ.val ∘ₗ
        (assoc (PowerSeries k) (U.space ⊗[PowerSeries k] V.space) W.space Z.space).toLinearMap :=
  adicEval_legMapSeries_intertwine (quadEval b hD U V W Z) (tripleEval b hD U V (tensor W Z)) _ _
    (fun i x => by
      fin_cases i <;> exact TensorProduct.ext_fourfold fun _ _ _ _ => by
        simp [quadEval_leg b hD, tripleEval_leg b hD, Finset.sum_filter, Fin.sum_univ_four,
          extendedAction_tensor_tmul b hD, TensorProduct.tmul_add]) Φ.val

/-- The pentagon of the series is the pentagon of the constraint. -/
theorem seriesAssociator_pentagon
    (hp : legMapSeries ![none, some 0, some 1, some 2] Φ.val *
        legMapSeries ![some 0, some 1, some 1, some 2] Φ.val *
        legMapSeries ![some 0, some 1, some 2, none] Φ.val =
      legMapSeries ![some 0, some 1, some 2, some 2] Φ.val *
        legMapSeries ![some 0, some 0, some 1, some 2] Φ.val) :
    tensorHom (seriesAssociator b hD U V W Φ hΦ).hom (𝟙 Z) ≫
        (seriesAssociator b hD U (tensor V W) Z Φ hΦ).hom ≫
        tensorHom (𝟙 U) (seriesAssociator b hD V W Z Φ hΦ).hom =
      (seriesAssociator b hD (tensor U V) W Z Φ hΦ).hom ≫
        (seriesAssociator b hD U V (tensor W Z) Φ hΦ).hom := by
  refine hom_ext (LinearMap.ext fun y => ?_)
  let ρ := quadEval b hD U V W Z
  let r₁ := (assoc (PowerSeries k) U.space V.space W.space).toLinearMap.rTensor Z.space
  let a₂ := (assoc (PowerSeries k) U.space (V.space ⊗[PowerSeries k] W.space) Z.space).toLinearMap
  let l₃ := (assoc (PowerSeries k) V.space W.space Z.space).toLinearMap.lTensor U.space
  let a₄ := (assoc (PowerSeries k) (U.space ⊗[PowerSeries k] V.space) W.space Z.space).toLinearMap
  let a₅ := (assoc (PowerSeries k) U.space V.space (W.space ⊗[PowerSeries k] Z.space)).toLinearMap
  have h₁ := LinearMap.congr_fun
    (quadEval_whiskerRight b hD Φ (U := U) (V := V) (W := W) (Z := Z))
  have h₂ := LinearMap.congr_fun
    (quadEval_middle b hD Φ (U := U) (V := V) (W := W) (Z := Z))
  have h₃ := LinearMap.congr_fun
    (quadEval_whiskerLeft b hD Φ (U := U) (V := V) (W := W) (Z := Z))
  have h₄ := LinearMap.congr_fun
    (quadEval_left b hD Φ (U := U) (V := V) (W := W) (Z := Z))
  have h₅ := LinearMap.congr_fun
    (quadEval_right b hD Φ (U := U) (V := V) (W := W) (Z := Z))
  change (((assoc (PowerSeries k) V.space W.space Z.space).toLinearMap ∘ₗ
        adicEval (tripleEval b hD V W Z) Φ.val).lTensor U.space)
      (a₂ (adicEval (tripleEval b hD U (tensor V W) Z) Φ.val
        ((((assoc (PowerSeries k) U.space V.space W.space).toLinearMap ∘ₗ
          adicEval (tripleEval b hD U V W) Φ.val).rTensor Z.space) y))) =
    a₅ (adicEval (tripleEval b hD U V (tensor W Z)) Φ.val
      (a₄ (adicEval (tripleEval b hD (tensor U V) W Z) Φ.val y)))
  rw [LinearMap.lTensor_comp_apply, LinearMap.rTensor_comp_apply, h₁]
  refine (congrArg l₃ ((congrArg _ (congrArg a₂ (h₂ _).symm)).trans (h₃ _).symm)).trans
    (Eq.trans ?_ (congrArg a₅ ((h₅ _).trans
      (congrArg (adicEval (tripleEval b hD U V (tensor W Z)) Φ.val) (congrArg a₄ (h₄ y))))))
  have e := LinearMap.congr_fun (congrArg (adicEval ρ) hp) y
  simp only [map_mul, Module.End.mul_apply] at e
  refine (congrArg (fun z => l₃ (a₂ (r₁ z))) e).trans ?_
  exact LinearMap.congr_fun (TensorProduct.ext_fourfold fun _ _ _ _ => rfl :
    l₃ ∘ₗ a₂ ∘ₗ r₁ = a₅ ∘ₗ a₄) _

/-- The hexagon of the series is the first hexagon of the constraints. -/
theorem seriesBraiding_hexagon_forward
    (hf : legMapSeries ![some 2, some 0, some 1] Φ.val *
        legMapSeries ![some 0, some 1, some 1] E.val * Φ.val =
      legMapSeries ![some 0, none, some 1] E.val *
        legMapSeries ![some 1, some 0, some 2] Φ.val *
        legMapSeries ![some 0, some 1, none] E.val) :
    (seriesAssociator b hD U V W Φ hΦ).hom ≫ (seriesBraiding b hD U (tensor V W) E hE).hom ≫
        (seriesAssociator b hD V W U Φ hΦ).hom =
      tensorHom (seriesBraiding b hD U V E hE).hom (𝟙 W) ≫
        (seriesAssociator b hD V U W Φ hΦ).hom ≫
        tensorHom (𝟙 V) (seriesBraiding b hD U W E hE).hom := by
  refine hom_ext (LinearMap.ext fun y => ?_)
  let ρ := tripleEval b hD U V W
  let a₁ := (assoc (PowerSeries k) U.space V.space W.space).toLinearMap
  let c₁ := (comm (PowerSeries k) U.space (V.space ⊗[PowerSeries k] W.space)).toLinearMap
  let r₂ := (comm (PowerSeries k) U.space V.space).toLinearMap.rTensor W.space
  let a₂ := (assoc (PowerSeries k) V.space U.space W.space).toLinearMap
  let l₂ := (comm (PowerSeries k) U.space W.space).toLinearMap.lTensor V.space
  let a₃ := (assoc (PowerSeries k) V.space W.space U.space).toLinearMap
  have g₁ : ∀ z, a₁ (adicEval ρ (legMapSeries ![some 0, some 1, some 1] E.val) z) =
      adicEval (pairEval b hD U (tensor V W)) E.val (a₁ z) := LinearMap.congr_fun <|
    adicEval_legMapSeries_intertwine ρ (pairEval b hD U (tensor V W)) _ a₁ (fun i x => by
      fin_cases i <;> exact TensorProduct.ext_threefold fun _ _ _ => by
        simp [ρ, tripleEval_leg b hD, pairEval_leg (b := b) (hD := hD), a₁, Finset.sum_filter,
          Fin.sum_univ_three, extendedAction_tensor_tmul b hD,
          TensorProduct.tmul_add]) E.val
  have g₂ : ∀ z, c₁ (a₁ (adicEval ρ (legMapSeries ![some 2, some 0, some 1] Φ.val) z)) =
      adicEval (tripleEval b hD V W U) Φ.val (c₁ (a₁ z)) := LinearMap.congr_fun <|
    adicEval_legMapSeries_intertwine ρ (tripleEval b hD V W U) _ (c₁ ∘ₗ a₁) (fun i x => by
      fin_cases i <;> exact TensorProduct.ext_threefold fun _ _ _ => by
        simp [ρ, tripleEval_leg b hD, a₁, c₁, Finset.sum_filter, Fin.sum_univ_three]) Φ.val
  have g₃ : ∀ z, (adicEval (pairEval b hD U V) E.val).rTensor W.space z =
      adicEval ρ (legMapSeries ![some 0, some 1, none] E.val) z := fun z => by
    rw [adicEval_rTensor]
    refine (LinearMap.congr_fun (adicEval_legMapSeries_intertwine ρ _
      ![some 0, some 1, none] LinearMap.id (fun i x => ?_) E.val) z).symm
    fin_cases i <;> exact TensorProduct.ext_threefold fun _ _ _ => by
      simp [ρ, tripleEval_leg b hD, pairEval_leg (b := b) (hD := hD), Finset.sum_filter,
        Fin.sum_univ_three]
  have g₄ : ∀ z, r₂ (adicEval ρ (legMapSeries ![some 1, some 0, some 2] Φ.val) z) =
      adicEval (tripleEval b hD V U W) Φ.val (r₂ z) := LinearMap.congr_fun <|
    adicEval_legMapSeries_intertwine ρ (tripleEval b hD V U W) _ r₂ (fun i x => by
      fin_cases i <;> exact TensorProduct.ext_threefold fun _ _ _ => by
        simp [ρ, tripleEval_leg b hD, r₂, Finset.sum_filter, Fin.sum_univ_three]) Φ.val
  have g₅ : ∀ z, a₂ (r₂ (adicEval ρ (legMapSeries ![some 0, none, some 1] E.val) z)) =
      (adicEval (pairEval b hD U W) E.val).lTensor V.space (a₂ (r₂ z)) := fun z => by
    rw [adicEval_lTensor]
    refine LinearMap.congr_fun (adicEval_legMapSeries_intertwine ρ _
      ![some 0, none, some 1] (a₂ ∘ₗ r₂) (fun i x => ?_) E.val) z
    fin_cases i <;> exact TensorProduct.ext_threefold fun _ _ _ => by
      simp [ρ, tripleEval_leg b hD, pairEval_leg (b := b) (hD := hD), a₂, r₂, Finset.sum_filter,
        Fin.sum_univ_three]
  change a₃ (adicEval (tripleEval b hD V W U) Φ.val (c₁
      (adicEval (pairEval b hD U (tensor V W)) E.val (a₁ (adicEval ρ Φ.val y))))) =
    (((comm (PowerSeries k) U.space W.space).toLinearMap ∘ₗ
        adicEval (pairEval b hD U W) E.val).lTensor V.space)
      (a₂ (adicEval (tripleEval b hD V U W) Φ.val
        ((((comm (PowerSeries k) U.space V.space).toLinearMap ∘ₗ
          adicEval (pairEval b hD U V) E.val).rTensor W.space) y)))
  rw [LinearMap.lTensor_comp_apply, LinearMap.rTensor_comp_apply, g₃]
  refine (congrArg a₃ ((congrArg _ (congrArg c₁ (g₁ _).symm)).trans (g₂ _).symm)).trans
    (Eq.trans ?_ (congrArg l₂ ((g₅ _).trans (congrArg _ (congrArg a₂ (g₄ _))))))
  have e := LinearMap.congr_fun (congrArg (adicEval ρ) hf) y
  simp only [map_mul, Module.End.mul_apply] at e
  rw [e]
  exact LinearMap.congr_fun (TensorProduct.ext_threefold fun _ _ _ => rfl :
    a₃ ∘ₗ c₁ ∘ₗ a₁ = l₂ ∘ₗ a₂ ∘ₗ r₂) _

/-- The inverse hexagon of the series is the second hexagon of the constraints. -/
theorem seriesBraiding_hexagon_reverse
    (hb : legMapSeries ![some 1, some 2, some 0] (Φ⁻¹).val *
        legMapSeries ![some 0, some 0, some 1] E.val * (Φ⁻¹).val =
      legMapSeries ![some 0, none, some 1] E.val *
        legMapSeries ![some 0, some 2, some 1] (Φ⁻¹).val *
        legMapSeries ![none, some 0, some 1] E.val) :
    (seriesAssociator b hD U V W Φ hΦ).inv ≫ (seriesBraiding b hD (tensor U V) W E hE).hom ≫
        (seriesAssociator b hD W U V Φ hΦ).inv =
      tensorHom (𝟙 U) (seriesBraiding b hD V W E hE).hom ≫
        (seriesAssociator b hD U W V Φ hΦ).inv ≫
        tensorHom (seriesBraiding b hD U W E hE).hom (𝟙 V) := by
  refine hom_ext (LinearMap.ext fun z => ?_)
  obtain ⟨y, rfl⟩ := (assoc (PowerSeries k) U.space V.space W.space).surjective z
  let ρ := tripleEval b hD U V W
  let a₁ := (assoc (PowerSeries k) U.space V.space W.space).toLinearMap
  let c₁ := (comm (PowerSeries k) (U.space ⊗[PowerSeries k] V.space) W.space).toLinearMap
  let s₁ := (assoc (PowerSeries k) W.space U.space V.space).symm.toLinearMap
  let l₂ := (comm (PowerSeries k) V.space W.space).toLinearMap.lTensor U.space
  let s₂ := (assoc (PowerSeries k) U.space W.space V.space).symm.toLinearMap
  let r₂ := (comm (PowerSeries k) U.space W.space).toLinearMap.rTensor V.space
  have g₁ : ∀ z, adicEval ρ (legMapSeries ![some 0, some 0, some 1] E.val) z =
      adicEval (pairEval b hD (tensor U V) W) E.val z := LinearMap.congr_fun <|
    adicEval_legMapSeries_intertwine ρ (pairEval b hD (tensor U V) W)
      ![some 0, some 0, some 1] LinearMap.id (fun i x => by
      fin_cases i <;> exact TensorProduct.ext_threefold fun _ _ _ => by
        simp [ρ, tripleEval_leg b hD, pairEval_leg (b := b) (hD := hD), Finset.sum_filter,
          Fin.sum_univ_three, extendedAction_tensor_tmul b hD,
          TensorProduct.add_tmul]) E.val
  have g₂ : ∀ z, s₁ (c₁ (adicEval ρ (legMapSeries ![some 1, some 2, some 0] (Φ⁻¹).val) z)) =
      adicEval (tripleEval b hD W U V) (Φ⁻¹).val (s₁ (c₁ z)) := LinearMap.congr_fun <|
    adicEval_legMapSeries_intertwine ρ (tripleEval b hD W U V) _ (s₁ ∘ₗ c₁) (fun i x => by
      fin_cases i <;> exact TensorProduct.ext_threefold fun _ _ _ => by
        simp [ρ, tripleEval_leg b hD, s₁, c₁, Finset.sum_filter, Fin.sum_univ_three]) (Φ⁻¹).val
  have g₃ : ∀ z, a₁ (adicEval ρ (legMapSeries ![none, some 0, some 1] E.val) z) =
      (adicEval (pairEval b hD V W) E.val).lTensor U.space (a₁ z) := fun z => by
    rw [adicEval_lTensor]
    refine LinearMap.congr_fun (adicEval_legMapSeries_intertwine ρ _
      ![none, some 0, some 1] a₁ (fun i x => ?_) E.val) z
    fin_cases i <;> exact TensorProduct.ext_threefold fun _ _ _ => by
      simp [ρ, tripleEval_leg b hD, pairEval_leg (b := b) (hD := hD), a₁, Finset.sum_filter,
        Fin.sum_univ_three]
  have g₄ : ∀ z,
      s₂ (l₂ (a₁ (adicEval ρ (legMapSeries ![some 0, some 2, some 1] (Φ⁻¹).val) z))) =
        adicEval (tripleEval b hD U W V) (Φ⁻¹).val (s₂ (l₂ (a₁ z))) := LinearMap.congr_fun <|
    adicEval_legMapSeries_intertwine ρ (tripleEval b hD U W V) _ (s₂ ∘ₗ l₂ ∘ₗ a₁) (fun i x => by
      fin_cases i <;> exact TensorProduct.ext_threefold fun _ _ _ => by
        simp [ρ, tripleEval_leg b hD, s₂, l₂, a₁, Finset.sum_filter,
          Fin.sum_univ_three]) (Φ⁻¹).val
  have g₅ : ∀ z, s₂ (l₂ (a₁ (adicEval ρ (legMapSeries ![some 0, none, some 1] E.val) z))) =
      (adicEval (pairEval b hD U W) E.val).rTensor V.space (s₂ (l₂ (a₁ z))) := fun z => by
    rw [adicEval_rTensor]
    refine LinearMap.congr_fun (adicEval_legMapSeries_intertwine ρ _
      ![some 0, none, some 1] (s₂ ∘ₗ l₂ ∘ₗ a₁) (fun i x => ?_) E.val) z
    fin_cases i <;> exact TensorProduct.ext_threefold fun _ _ _ => by
      simp [ρ, tripleEval_leg b hD, pairEval_leg (b := b) (hD := hD), s₂, l₂, a₁,
        Finset.sum_filter, Fin.sum_univ_three]
  change adicEval (tripleEval b hD W U V) (Φ⁻¹).val (s₁ (c₁
      (adicEval (pairEval b hD (tensor U V) W) E.val (adicEval ρ (Φ⁻¹).val
        ((assoc (PowerSeries k) U.space V.space W.space).symm
          (assoc (PowerSeries k) U.space V.space W.space y)))))) =
    (((comm (PowerSeries k) U.space W.space).toLinearMap ∘ₗ
        adicEval (pairEval b hD U W) E.val).rTensor V.space)
      (adicEval (tripleEval b hD U W V) (Φ⁻¹).val (s₂
        ((((comm (PowerSeries k) V.space W.space).toLinearMap ∘ₗ
          adicEval (pairEval b hD V W) E.val).lTensor U.space) (a₁ y))))
  rw [LinearEquiv.symm_apply_apply, LinearMap.lTensor_comp_apply, LinearMap.rTensor_comp_apply]
  refine ((congrArg _ (congrArg s₁ (congrArg c₁ (g₁ _).symm))).trans (g₂ _).symm).trans
    (Eq.trans ?_ (congrArg r₂ ((g₅ _).trans (congrArg _ ((g₄ _).trans
      (congrArg _ (congrArg s₂ (congrArg l₂ (g₃ y)))))))))
  have e := LinearMap.congr_fun (congrArg (adicEval ρ) hb) y
  simp only [map_mul, Module.End.mul_apply] at e
  rw [e]
  exact LinearMap.congr_fun (TensorProduct.ext_threefold fun _ _ _ => rfl :
    s₁ ∘ₗ c₁ = r₂ ∘ₗ s₂ ∘ₗ l₂ ∘ₗ a₁) _

/-- The monoidal category of an invariant series with the pentagon and trivial middle counit. -/
@[instance_reducible]
def seriesMonoidal (hε : legMapSeries ![some 0, some 2] Φ.val = 1)
    (hp : legMapSeries ![none, some 0, some 1, some 2] Φ.val *
        legMapSeries ![some 0, some 1, some 1, some 2] Φ.val *
        legMapSeries ![some 0, some 1, some 2, none] Φ.val =
      legMapSeries ![some 0, some 1, some 2, some 2] Φ.val *
        legMapSeries ![some 0, some 0, some 1, some 2] Φ.val) :
    MonoidalCategory (WeightRepresentation R (1 : (PowerSeries k)ˣ)) :=
  { tensorStruct R 1 fun U V W => seriesAssociator b hD U V W Φ hΦ with
    tensorHom_def := (monoidal (R := R) (q := (1 : (PowerSeries k)ˣ))).tensorHom_def
    id_tensorHom_id := (monoidal (R := R) (q := (1 : (PowerSeries k)ˣ))).id_tensorHom_id
    tensorHom_comp_tensorHom :=
      (monoidal (R := R) (q := (1 : (PowerSeries k)ˣ))).tensorHom_comp_tensorHom
    whiskerLeft_id := (monoidal (R := R) (q := (1 : (PowerSeries k)ˣ))).whiskerLeft_id
    id_whiskerRight := (monoidal (R := R) (q := (1 : (PowerSeries k)ˣ))).id_whiskerRight
    associator_naturality := fun f g h => seriesAssociator_natural b hD Φ hΦ f g h
    leftUnitor_naturality :=
      (monoidal (R := R) (q := (1 : (PowerSeries k)ˣ))).leftUnitor_naturality
    rightUnitor_naturality :=
      (monoidal (R := R) (q := (1 : (PowerSeries k)ˣ))).rightUnitor_naturality
    pentagon := fun _ _ _ _ => seriesAssociator_pentagon b hD Φ hΦ hp
    triangle := fun _ _ => seriesAssociator_triangle b hD Φ hΦ hε }

/-- A hexagon pair makes weight representations at parameter one a braided monoidal category with
the constraints of its series. -/
theorem exists_braided_seriesMonoidal (h : IsHexagonPair E Φ) :
    ∃ (M : MonoidalCategory (WeightRepresentation R (1 : (PowerSeries k)ˣ)))
      (B : @BraidedCategory (WeightRepresentation R (1 : (PowerSeries k)ˣ)) _ M),
      M.toMonoidalCategoryStruct =
          tensorStruct R 1 (fun U V W => seriesAssociator b hD U V W Φ h.invariant) ∧
        ∀ V W, HEq (B.braiding V W) (seriesBraiding b hD V W E h.invariant_rMatrix) := by
  have hb : legMapSeries ![some 1, some 2, some 0] (Φ⁻¹).val *
      legMapSeries ![some 0, some 0, some 1] E.val * (Φ⁻¹).val =
    legMapSeries ![some 0, none, some 1] E.val *
      legMapSeries ![some 0, some 2, some 1] (Φ⁻¹).val *
      legMapSeries ![none, some 0, some 1] E.val := by
    have e : (legUnit ![some 1, some 2, some 0] Φ)⁻¹ * legUnit ![some 0, some 0, some 1] E * Φ⁻¹ =
        legUnit ![some 0, none, some 1] E * (legUnit ![some 0, some 2, some 1] Φ)⁻¹ *
          legUnit ![none, some 0, some 1] E := by
      rw [h.hexagon_first]
      group
    simpa only [Units.val_mul, ← map_inv, coe_legUnit] using congrArg Units.val e
  have hε : legMapSeries ![some 0, some 2] Φ.val = 1 := by
    rw [show (![some 0, some 2] : Fin 2 → Option (Fin 3)) =
      fun j => some ((1 : Fin 3).succAbove j) by decide]
    exact h.counit 1
  exact ⟨seriesMonoidal b hD Φ h.invariant hε h.pentagon,
    @BraidedCategory.mk _ _ (seriesMonoidal b hD Φ h.invariant hε h.pentagon)
      (fun V W => seriesBraiding b hD V W E h.invariant_rMatrix)
      (fun V _ _ f => seriesBraiding_natural b hD E _ (𝟙 V) f)
      (fun f Z => seriesBraiding_natural b hD E _ f (𝟙 Z))
      (fun _ _ _ => seriesBraiding_hexagon_forward b hD Φ _ E _ h.hexagon)
      (fun _ _ _ => seriesBraiding_hexagon_reverse b hD Φ _ E _ hb),
    rfl, fun _ _ => HEq.rfl⟩

end Canon.WeightRepresentation

end
