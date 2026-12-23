/-
The vacua of `sl(2)` at level zero.
-/
import Canon.TopologicalTheories.ConformalBlocks.Vacua
import Canon.Lemmas.ConformalBlock.Integrable.Unique
import Canon.Lemmas.RootSystem.TypeALevelWeights

/-!
# The vacua at level zero

At level zero the only weight of `sl(2)` is `0` and the loops act on its module by zero, so every
linear form is a vacuum and Sugawara's operators vanish.  The product of forms which are one on
the highest vectors is compatible with propagation of vacua at every level.

## Main definitions and results

* `FarTopology.ConformalBlocks.highestForm`: the product form.
* `FarTopology.ConformalBlocks.vacua_level_zero`: every form is a vacuum at level zero.
* `FarTopology.ConformalBlocks.motionOperator_level_zero`: motions act by zero at level zero.
-/

noncomputable section

open scoped TensorProduct
open BordismB CFT LieAlgebra QuantumGroup

attribute [local instance 100] LieRing.ofAssociativeRing

namespace FarTopology.ConformalBlocks

variable {S : MarkedSurface} {m : ℕ}

/-- At level zero the only weight is `0`. -/
theorem weight_level_zero (w : Weight 2 0) : w = zeroWeight le_rfl := by
  obtain ⟨hpos, hsum⟩ := (CartanDatum.mem_levelWeights_typeA_iff (n := 2 - 1) le_rfl).1 w.2
  refine Subtype.ext (funext fun i => ?_)
  have hle : w.1 i ≤ ∑ j, w.1 j := Finset.single_le_sum (fun j _ => hpos j) (Finset.mem_univ i)
  show w.1 i = 0
  linarith [hpos i, hle, show ∑ j, w.1 j ≤ (0 : ℤ) by simpa using hsum]

/-- At level zero the loops act on the module by zero. -/
theorem slRep_apply_eq_zero (w : Weight 2 0) (z) (u : slModule le_rfl w) :
    (slRep le_rfl w).toLieHom z u = 0 := by
  obtain rfl := weight_level_zero w
  obtain ⟨-, hv, hpos, hup, hH, hS⟩ := isIntegrableHighestWeight_slRep le_rfl
    (zeroWeight (N := 2) (K := 0) le_rfl)
  obtain ⟨e, he, -⟩ := AffineLaurent.exists_linearEquiv_highestWeight_sl (n := 0)
    (slRep le_rfl (zeroWeight (N := 2) (K := 0) le_rfl))
    (⟨0, by simp⟩ : AffineLaurent.LevelModule (slTraceForm_lieInvariant 2) (slTraceForm_isSymm 2)
      ((0 : ℕ) : ℂ) ℂ)
    (fun _ _ => rfl) (by norm_num) (fun _ => 0) hv one_ne_zero
    (fun f x hf => hpos f hf x) (fun _ _ _ => rfl) (fun i j _ hij => hup i j hij)
    (fun _ _ _ _ => rfl) (fun i => (hH i).trans (by simp [zeroWeight]))
    (fun i => by simp [AffineLaurent.LevelModule.toLieHom]) hS fun S _ => eq_bot_or_eq_top S
  exact e.injective (by rw [he, map_zero]; rfl)

/-- At level zero Sugawara's operators vanish. -/
theorem sugawaraOperator_level_zero (w : Weight 2 0) (n : ℤ) :
    sugawaraOperator le_rfl w n = 0 := by
  refine LinearMap.ext fun v => ?_
  simp [sugawaraOperator, Currents.sugawara, Currents.sugawaraSum, Currents.orderedPair,
    Currents.pairMode, Currents.orderConstant, AffineLaurent.currents, AffineLaurent.modeMap, slRep_apply_eq_zero]

/-- At level zero a motion acts by zero. -/
theorem motionOperator_level_zero (l : S.points → Weight 2 0)
    (ℓ : PointIndex S m → LaurentSeries ℂ) : motionOperator le_rfl l ℓ = 0 := by
  have h : ∀ w f, fieldOperator le_rfl (K := 0) w f = 0 := fun w f => by
    refine LinearMap.ext fun v => ?_
    simp [fieldOperator, LaurentSeries.seriesOperator, sugawaraOperator_level_zero]
  refine PiTensorProduct.ext (MultilinearMap.ext fun v => ?_)
  simp only [LinearMap.compMultilinearMap_apply, motionOperator, h, LinearMap.sum_apply,
    PiTensorProduct.map_tprod, LinearMap.zero_apply]
  exact Finset.sum_eq_zero fun i _ => MultilinearMap.map_coord_zero _ i (by simp)

/-- At level zero every form is a vacuum. -/
theorem vacua_level_zero (c : PointedCurve S m) (l : S.points → Weight 2 0) :
    vacua le_rfl c l = ⊤ := by
  refine eq_top_iff.2 fun φ _ => (Submodule.mem_dualAnnihilator φ).2 fun t ht => ?_
  induction ht using Submodule.span_induction with
  | mem t ht =>
    obtain ⟨x, f, s, v, -, -, rfl⟩ := ht
    let := Classical.decEq (PointIndex S m)
    suffices h : (∑ i, PiTensorProduct.map (Function.update (fun _ => LinearMap.id) i
        ((slRep le_rfl (pointWeight le_rfl l i)).toLieHom (AffineLaurent.loop _ _ (s i ⊗ₜ x))))) =
        (0 : Module.End ℂ (StateSpace le_rfl l m)) by
      rw [← LinearMap.sum_apply, h, LinearMap.zero_apply, map_zero]
    refine PiTensorProduct.ext (MultilinearMap.ext fun u => ?_)
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.sum_apply, PiTensorProduct.map_tprod,
      LinearMap.zero_apply]
    exact Finset.sum_eq_zero fun i _ => MultilinearMap.map_coord_zero _ i (by
      simp [slRep_apply_eq_zero])
  | zero => exact map_zero φ
  | add a b _ _ ha hb => rw [map_add, ha, hb, add_zero]
  | smul r a _ ha => rw [map_smul, ha, smul_zero]

variable {N : ℕ} (hN : 2 ≤ N) {K : ℕ}

/-- The product over the points of forms which are one on the highest vectors. -/
def highestForm (l : S.points → Weight N K) (m : ℕ) : Module.Dual ℂ (StateSpace hN l m) :=
  PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra ℂ _ ℂ).compLinearMap fun i =>
    (Module.Projective.exists_dual_eq_one ℂ
      (isIntegrableHighestWeight_slRep hN (pointWeight hN l i)).2.1).choose)

/-- The product form is one on the tensor of highest vectors. -/
theorem highestForm_apply (l : S.points → Weight N K) (m : ℕ) :
    highestForm hN l m (PiTensorProduct.tprod ℂ fun i =>
      slHighestVector hN (pointWeight hN l i)) = 1 := by
  simp only [highestForm, PiTensorProduct.lift.tprod, MultilinearMap.compLinearMap_apply,
    MultilinearMap.mkPiAlgebra_apply]
  exact Finset.prod_eq_one fun i _ => (Module.Projective.exists_dual_eq_one ℂ
    (isIntegrableHighestWeight_slRep hN (pointWeight hN l i)).2.1).choose_spec

/-- The product forms are related by propagation of vacua. -/
theorem isPropagation_highestForm {m' : ℕ} (j : Fin m ↪ Fin m') (l : S.points → Weight N K) :
    IsPropagation hN j l (highestForm hN l m) (highestForm hN l m') := by
  intro u u' hl hj hnew
  simp only [highestForm, PiTensorProduct.lift.tprod, MultilinearMap.compLinearMap_apply,
    MultilinearMap.mkPiAlgebra_apply, Fintype.prod_sum_type]
  refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun p _ => ?_) (Eq.symm ?_)
  · rw [hl p]
    rfl
  refine Fintype.prod_of_injective j j.injective _ _ (fun k hk => ?_) fun k => ?_
  · rw [hnew k hk]
    exact (Module.Projective.exists_dual_eq_one ℂ
      (isIntegrableHighestWeight_slRep hN (pointWeight hN l (Sum.inr k))).2.1).choose_spec
  · rw [hj k]
    rfl

end FarTopology.ConformalBlocks

end
