import Canon.Other.Proofs.Lemmas.Algebra.SeriesEnd
import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldKohno.FullTwist
import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldKohno.PlaceAction
import Canon.Other.Proofs.Lemmas.FiniteType.KZMonodromy.FormalConjugation
import Canon.Other.Proofs.Lemmas.LinearAlgebra.TensorPower.BaseChange

/-!
# The formal monodromy as the representation of a twisted R-matrix

Let `G` turn the KZ associator into the trivial one and carry `exp (ℏt/2)` to `S`. The nested twist
turns the representation of the associator into the representation in which a generator is the
exchange after `S` at the two places. So the formal monodromy on `V^{⊗n}⟦ℏ⟧` is isomorphic to the
representation given on the tensor power of `V⟦ℏ⟧` by that endomorphism of its tensor square.

## Main definitions

* `Canon.FiniteType.KZ.squareSeries`: the exchange after the action of a series in two legs.

## Main results

* `Canon.FiniteType.KZ.exists_conj_pairLeg`: the conjugation on `ℂ⟦ℏ⟧ ⊗ V^{⊗n}`.
* `Canon.FiniteType.KZ.exists_intertwiner`: the isomorphism to the tensor power over `ℂ⟦ℏ⟧`.
-/

open scoped TensorProduct
open TensorProduct.AlgebraTensorModule

attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable section

namespace Canon.FiniteType.KZ

open EnvelopingPower

universe u

variable {g : Type} [LieRing g] [LieAlgebra ℂ g] {V : Type u} [AddCommGroup V] [Module ℂ V]
  [LieRingModule g V] [LieModule ℂ g V] {n : ℕ}

variable (V) in
/-- The exchange after the action of a series in two legs, as a series of operators on `V ⊗ V`. -/
def squareSeries (S : PowerSeries (EnvelopingPower ℂ g 2)) :
    PowerSeries (Module.End ℂ (V ⊗[ℂ] V)) :=
  PowerSeries.mk fun m =>
    (TensorProduct.comm ℂ V V).toLinearMap * twoPlaceAction g V (PowerSeries.coeff m S)

/-- The coefficients of an element of `ℂ⟦ℏ⟧ ⊗ M` commute with an extended linear map. -/
theorem tensorCoeff_baseChange {M N : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N]
    [Module ℂ N] (f : M →ₗ[ℂ] N) (z : PowerSeries ℂ ⊗[ℂ] M) (m : ℕ) :
    tensorCoeff ℂ N m (f.baseChange (PowerSeries ℂ) z) = f (tensorCoeff ℂ M m z) := by
  induction z with
  | zero => simp
  | tmul p w => simp
  | add x y hx hy => simp [hx, hy]

/-- Exchanging the legs is conjugation by the exchange of the factors. -/
theorem twoPlaceAction_swap (u : EnvelopingPower ℂ g 2) :
    twoPlaceAction g V (legMap ![some 1, some 0] u) * (TensorProduct.comm ℂ V V).toLinearMap =
      (TensorProduct.comm ℂ V V).toLinearMap * twoPlaceAction g V u := by
  have h : (twoPlaceAction g V).comp (legMap ![some 1, some 0]) =
      (LinearEquiv.conjAlgEquiv ℂ (TensorProduct.comm ℂ V V)).toAlgHom.comp
        (twoPlaceAction g V) := by
    refine algHom_ext_leg (Fin.forall_fin_two.2 ⟨fun x => ?_, fun x => ?_⟩)
    · refine TensorProduct.ext' fun v w => ?_
      simp [legMap_apply_leg, Finset.sum_filter, Fin.sum_univ_two, twoPlaceAction_leg,
        LinearEquiv.conjAlgEquiv_apply, TensorProduct.liftAux_tmul]
    · refine TensorProduct.ext' fun v w => ?_
      simp [legMap_apply_leg, Finset.sum_filter, Fin.sum_univ_two, twoPlaceAction_leg,
        LinearEquiv.conjAlgEquiv_apply, TensorProduct.liftAux_tmul]
  refine LinearMap.ext fun z => ?_
  have := LinearMap.congr_fun (AlgHom.congr_fun h u) (TensorProduct.comm ℂ V V z)
  simpa [LinearEquiv.conjAlgEquiv_apply] using this

/-- If `G` carries `E` to `S`, the exchange after `S` is conjugated to that after `E` by `G`. -/
theorem squareSeries_mul {G S E : (PowerSeries (EnvelopingPower ℂ g 2))ˣ}
    (hS : S * G = legUnit ![some 1, some 0] G * E) :
    squareSeries V S.val * PowerSeries.map (twoPlaceAction g V).toRingHom G.val =
      PowerSeries.map (twoPlaceAction g V).toRingHom G.val * squareSeries V E.val := by
  set ι := PowerSeries.map (twoPlaceAction g V).toRingHom
  set P := PowerSeries.C (R := Module.End ℂ (V ⊗[ℂ] V)) (TensorProduct.comm ℂ V V).toLinearMap
  have hsq : ∀ u : PowerSeries (EnvelopingPower ℂ g 2), squareSeries V u = P * ι u := fun u =>
    PowerSeries.ext fun m => by
      simp [P, ι, squareSeries, PowerSeries.coeff_C_mul]
  have hP : P * P = 1 := by
    rw [← map_mul, show (TensorProduct.comm ℂ V V).toLinearMap *
      (TensorProduct.comm ℂ V V).toLinearMap = 1 from TensorProduct.ext' fun x y => rfl, map_one]
  have hmove : ι (legMapSeries ![some 1, some 0] G.val) * P = P * ι G.val :=
    PowerSeries.ext fun m => by
      simp only [P, ι, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_C, PowerSeries.coeff_map,
        coeff_legMapSeries]
      exact twoPlaceAction_swap _
  have h := congrArg (fun w => ι w.val) hS
  simp only [Units.val_mul, map_mul, coe_legUnit] at h
  rw [hsq, hsq, mul_assoc, h, ← mul_assoc, ← mul_assoc]
  congr 1
  calc P * ι (legMapSeries ![some 1, some 0] G.val)
      = P * (ι (legMapSeries ![some 1, some 0] G.val) * P) * P := by
        simp only [mul_assoc, hP, mul_one]
    _ = ι G.val * P := by rw [hmove, ← mul_assoc P P, hP, one_mul]

/-- The series `exp (ℏt/2)` of an invariant tensor is invariant. -/
theorem isInvariantSeries_halfExp {t : g ⊗[ℂ] g} (ht : IsQuasitriangularTensor t) :
    IsInvariantSeries (halfExp t) := fun m x => by
  rw [halfExp, PowerSeries.coeff_mk]
  exact ((isInvariant_placeTwo_zero_one ht x).pow_right m).smul_right _

/-- The value of a series at an invariant tensor is invariant. -/
theorem isInvariantSeries_associatorAt {t : g ⊗[ℂ] g} (ht : IsQuasitriangularTensor t)
    (Φ : FreeSeries ℂ (Fin 2)) : IsInvariantSeries (associatorAt t Φ) := fun m x => by
  rw [associatorAt, PowerSeries.coeff_mk]
  induction GradedCompletion.component m Φ using FreeAlgebra.induction with
  | grade0 c =>
    rw [AlgHom.commutes]
    exact (Algebra.commute_algebraMap_left c _).symm
  | grade1 j =>
    rw [FreeAlgebra.lift_ι_apply]
    fin_cases j
    · exact isInvariant_placeTwo_of_ne ht (by decide) x
    · exact isInvariant_placeTwo_of_ne ht (by decide) x
  | mul a b ha hb => rw [map_mul]; exact ha.mul_right hb
  | add a b ha hb => rw [map_add]; exact ha.add_right hb

/-- A linear map applied at every place carries an endomorphism of two places to one it
intertwines it with. -/
theorem map_comp_pairMap {R : Type*} [CommRing R] {M N : Type*} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] {f : M →ₗ[R] N} {A : Module.End R (M ⊗[R] M)}
    {B : Module.End R (N ⊗[R] N)} (hAB : TensorProduct.map f f ∘ₗ A = B ∘ₗ TensorProduct.map f f)
    {p p' : Fin n} (h : p ≠ p') :
    (PiTensorProduct.map fun _ => f) ∘ₗ pairMap A h =
      pairMap B h ∘ₗ PiTensorProduct.map fun _ => f := by
  refine PiTensorProduct.ext (MultilinearMap.ext fun v => ?_)
  have e : ∀ z, PiTensorProduct.map (fun _ => f) (insertPair (k := R) h v z) =
      insertPair h (fun a => f (v a)) (TensorProduct.map f f z) := fun z => by
    induction z with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul a b =>
      rw [insertPair_tmul, PiTensorProduct.map_tprod, TensorProduct.map_tmul, insertPair_tmul]
      refine congrArg _ (funext fun d => ?_)
      simp only [Function.update_apply, apply_ite f]
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, pairMap_tprod,
    PiTensorProduct.map_tprod, e]
  exact congrArg (insertPair h _) (LinearMap.congr_fun hAB (v p ⊗ₜ v p'))

section Series

variable [FiniteDimensional ℂ V]

/-- An operator over power series is the action of its coefficient operators. -/
theorem seriesEnd_endCoeff
    (A : Module.End (PowerSeries ℂ) (PowerSeries ℂ ⊗[ℂ] (⨂[ℂ] _ : Fin n, V))) :
    seriesEnd ℂ _ (PowerSeries.mk (endCoeff A)) = A :=
  LinearMap.ext fun x => tensorCoeff_ext fun m => by
    rw [tensorCoeff_seriesEnd]
    simp only [PowerSeries.coeff_mk]
    exact (coeffMap_apply A m x).symm

omit [FiniteDimensional ℂ V] in
/-- The exchange after the action of a series in two neighbouring legs is the series of the pair
of places. -/
theorem C_exchange_mul_seriesAction_pairLeg (i : Fin (n - 1))
    (S : PowerSeries (EnvelopingPower ℂ g 2)) :
    PowerSeries.C (exchange V i) * seriesAction V n (legMapSeries (pairLeg n i) S) =
      PowerSeries.mk fun m => pairMap (PowerSeries.coeff m (squareSeries V S))
        (show BraidGroup.left i ≠ BraidGroup.right i by
          simp [BraidGroup.left, BraidGroup.right, Fin.ext_iff]) := by
  have h : BraidGroup.left i ≠ BraidGroup.right i := by
    simp [BraidGroup.left, BraidGroup.right, Fin.ext_iff]
  have hf : ∀ j, (pairLeg n i j = some 0 ↔ j = BraidGroup.left i) ∧
      (pairLeg n i j = some 1 ↔ j = BraidGroup.right i) := fun j => by
    simp only [pairLeg, BraidGroup.left, BraidGroup.right, Fin.ext_iff]
    split_ifs <;> simp_all
  ext1 m
  rw [PowerSeries.coeff_C_mul, coeff_seriesAction, coeff_legMapSeries,
    placeAction_legMap_pair h hf, PowerSeries.coeff_mk, squareSeries, PowerSeries.coeff_mk,
    pairMap_mul]
  rfl

omit [FiniteDimensional ℂ V] in
/-- The nested twist carries the exchange after the bracketed exchange to the exchange after
`S`. -/
theorem exchange_pairLeg_mul_nestedTwist {Φ : (PowerSeries (EnvelopingPower ℂ g 3))ˣ}
    {G S E : (PowerSeries (EnvelopingPower ℂ g 2))ˣ}
    (hG : legUnit ![some 0, some 1, none] G * legUnit ![some 0, some 0, some 1] G =
      legUnit ![none, some 0, some 1] G * legUnit ![some 0, some 1, some 1] G * Φ)
    (hS : S * G = legUnit ![some 1, some 0] G * E) (hE : IsInvariantSeries E.val)
    (hΦ : IsInvariantSeries Φ.val) (i : Fin (n - 1)) :
    PowerSeries.C (exchange V i) * seriesAction V n (legUnit (pairLeg n i) S).val *
        seriesAction V n (nestedTwist G n).val =
      seriesAction V n (nestedTwist G n).val *
        (PowerSeries.C (exchange V i) * seriesAction V n (bracketedExchange Φ E n i).val) := by
  have hi : (i : ℕ) + 1 < n := by omega
  have h := congrArg (fun w => seriesAction V n w.val)
    (legUnit_pairLeg_mul_nestedTwist hG hS hE hΦ n i hi)
  simp only [Units.val_mul, map_mul] at h
  have hswap : legMapSeries (swapLeg n i hi) (legMapSeries (swapLeg n i hi) (nestedTwist G n).val) =
      (nestedTwist G n).val := by
    rw [legMapSeries_legMapSeries, show (fun j => (swapLeg n i hi j).bind (swapLeg n i hi)) =
      some from funext fun j => by simp [swapLeg]]
    exact legMapSeries_some _
  rw [mul_assoc, h, ← mul_assoc, coe_legUnit, C_exchange_mul_seriesAction i hi, hswap, mul_assoc]

/-- The formal monodromy is conjugated to the exchanges after `S` at neighbouring places, if `G`
turns the KZ associator into the trivial one and carries `exp (ℏt/2)` to `S`. -/
theorem exists_conj_pairLeg {t : g ⊗[ℂ] g} (ht : IsQuasitriangularTensor t)
    {ρ : BraidGroup n →*
      (Module.End (PowerSeries ℂ) (PowerSeries ℂ ⊗[ℂ] (⨂[ℂ] _ : Fin n, V)))ˣ}
    (hρ : IsFormalMonodromy t ρ) {Φ : (PowerSeries (EnvelopingPower ℂ g 3))ˣ}
    (hΦ : Φ.val = associatorAt t kzSeries) {G S E : (PowerSeries (EnvelopingPower ℂ g 2))ˣ}
    (hE : E.val = halfExp t)
    (hG : legUnit ![some 0, some 1, none] G * legUnit ![some 0, some 0, some 1] G =
      legUnit ![none, some 0, some 1] G * legUnit ![some 0, some 1, some 1] G * Φ)
    (hS : S * G = legUnit ![some 1, some 0] G * E) :
    ∃ M : (Module.End (PowerSeries ℂ) (PowerSeries ℂ ⊗[ℂ] (⨂[ℂ] _ : Fin n, V)))ˣ,
      ∀ i : Fin (n - 1), M.val * (ρ (BraidGroup.σ i)).val =
        seriesEnd ℂ _ (PowerSeries.C (exchange V i) *
          seriesAction V n (legUnit (pairLeg n i) S).val) * M.val := by
  obtain ⟨C, hC0, hC⟩ := exists_conj_bracketedExchange ht hρ hΦ hE
  have hEi : IsInvariantSeries E.val := hE ▸ isInvariantSeries_halfExp ht
  have hΦi : IsInvariantSeries Φ.val := hΦ ▸ isInvariantSeries_associatorAt ht _
  have hu : IsUnit (PowerSeries.mk C : PowerSeries (Module.End ℂ (⨂[ℂ] _ : Fin n, V))) :=
    PowerSeries.isUnit_iff_constantCoeff.2 (by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk, hC0]
      exact isUnit_one)
  obtain ⟨u, hu⟩ := hu
  set N := nestedTwist G n
  refine ⟨Units.map (seriesEnd ℂ _).toRingHom.toMonoidHom
    (Units.map (seriesAction V n).toMonoidHom N * u⁻¹), fun i => ?_⟩
  have hi : (i : ℕ) + 1 < n := by omega
  set R : PowerSeries (Module.End ℂ (⨂[ℂ] _ : Fin n, V)) :=
    PowerSeries.C (exchange V i) * seriesAction V n (bracketedExchange Φ E n i).val
  have hconj : PowerSeries.mk (endCoeff (ρ (BraidGroup.σ i)).val) * u.val = u.val * R := by
    ext1 m
    rw [hu, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    simp only [R, PowerSeries.coeff_mk, PowerSeries.coeff_C_mul, coeff_seriesAction]
    exact hC i m
  have hnest : PowerSeries.C (exchange V i) * seriesAction V n (legUnit (pairLeg n i) S).val *
      seriesAction V n N.val = seriesAction V n N.val * R :=
    exchange_pairLeg_mul_nestedTwist hG hS hEi hΦi i
  have key : (seriesAction V n N.val * u⁻¹.val) *
      PowerSeries.mk (endCoeff (ρ (BraidGroup.σ i)).val) =
        PowerSeries.C (exchange V i) * seriesAction V n (legUnit (pairLeg n i) S).val *
          (seriesAction V n N.val * u⁻¹.val) := by
    rw [← mul_assoc _ (seriesAction V n N.val) u⁻¹.val, hnest]
    calc seriesAction V n N.val * u⁻¹.val * PowerSeries.mk (endCoeff (ρ (BraidGroup.σ i)).val)
        = seriesAction V n N.val * (u⁻¹.val *
            (PowerSeries.mk (endCoeff (ρ (BraidGroup.σ i)).val) * u.val)) * u⁻¹.val := by
          simp only [mul_assoc, Units.mul_inv, mul_one]
      _ = _ := by rw [hconj, ← mul_assoc u⁻¹.val, Units.inv_mul, one_mul]
  have := congrArg (seriesEnd ℂ _) key
  rw [map_mul, map_mul _ _ (_ * u⁻¹.val), seriesEnd_endCoeff] at this
  exact this

/-- The action of the series of a pair of places is the endomorphism of the two places of the
tensor power over power series. -/
theorem baseChangeTensorPower_seriesEnd_pairMap {V : Type} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (U : PowerSeries (Module.End ℂ (V ⊗[ℂ] V))) {p p' : Fin n}
    (h : p ≠ p') :
    (baseChangeTensorPower (PowerSeries ℂ) V n).toLinearMap ∘ₗ
        seriesEnd ℂ _ (PowerSeries.mk fun m => pairMap (PowerSeries.coeff m U) h) =
      pairMap ((distribBaseChange ℂ (PowerSeries ℂ) V V).conj (seriesEnd ℂ _ U)) h ∘ₗ
        (baseChangeTensorPower (PowerSeries ℂ) V n).toLinearMap := by
  refine TensorProduct.AlgebraTensorModule.curry_injective (LinearMap.ext_ring ?_)
  refine PiTensorProduct.ext (MultilinearMap.ext fun v => ?_)
  have e : seriesEnd ℂ _ (PowerSeries.mk fun m => pairMap (PowerSeries.coeff m U) h)
      (1 ⊗ₜ PiTensorProduct.tprod ℂ v) = (insertPair (k := ℂ) h v).baseChange (PowerSeries ℂ)
        (seriesEnd ℂ _ U (1 ⊗ₜ (v p ⊗ₜ v p'))) :=
    tensorCoeff_ext fun m => by
      rw [tensorCoeff_baseChange, tensorCoeff_seriesEnd, tensorCoeff_seriesEnd, map_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [PowerSeries.coeff_mk, tensorCoeff_tmul, tensorCoeff_tmul, map_smul, map_smul, map_smul,
        pairMap_tprod]
  simp only [LinearMap.compMultilinearMap_apply, curry_apply, TensorProduct.curry_apply,
    LinearMap.coe_restrictScalars, LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [e, baseChangeTensorPower_insertPair, baseChangeTensorPower_tprod, pairMap_tprod,
    LinearEquiv.conj_apply_apply]
  congr 2
  rw [← distribBaseChange_tmul, LinearEquiv.symm_apply_apply]

/-- The formal monodromy is isomorphic to the representation of an endomorphism `c` of the tensor
square of `W`, if `W` is `V⟦ℏ⟧` with `c` the exchange after `S`. -/
theorem exists_intertwiner {V : Type} [AddCommGroup V] [Module ℂ V] [LieRingModule g V]
    [LieModule ℂ g V] [FiniteDimensional ℂ V] {t : g ⊗[ℂ] g} (ht : IsQuasitriangularTensor t)
    {ρ : BraidGroup n →*
      (Module.End (PowerSeries ℂ) (PowerSeries ℂ ⊗[ℂ] (⨂[ℂ] _ : Fin n, V)))ˣ}
    (hρ : IsFormalMonodromy t ρ) {Φ : (PowerSeries (EnvelopingPower ℂ g 3))ˣ}
    (hΦ : Φ.val = associatorAt t kzSeries) {G S E : (PowerSeries (EnvelopingPower ℂ g 2))ˣ}
    (hE : E.val = halfExp t)
    (hG : legUnit ![some 0, some 1, none] G * legUnit ![some 0, some 0, some 1] G =
      legUnit ![none, some 0, some 1] G * legUnit ![some 0, some 1, some 1] G * Φ)
    (hS : S * G = legUnit ![some 1, some 0] G * E) {W : Type} [AddCommGroup W]
    [Module (PowerSeries ℂ) W]
    (f : (PowerSeries ℂ ⊗[ℂ] V) ≃ₗ[PowerSeries ℂ] W)
    (c : Module.End (PowerSeries ℂ) (W ⊗[PowerSeries ℂ] W))
    (hc : (TensorProduct.congr f f).toLinearMap ∘ₗ
        (distribBaseChange ℂ (PowerSeries ℂ) V V).conj
          (seriesEnd ℂ _ (squareSeries V S.val)) = c ∘ₗ (TensorProduct.congr f f).toLinearMap) :
    ∃ e : (PowerSeries ℂ ⊗[ℂ] (⨂[ℂ] _ : Fin n, V)) ≃ₗ[PowerSeries ℂ]
        ⨂[PowerSeries ℂ] _ : Fin n, W,
      ∀ (i : Fin (n - 1)) (p p' : Fin n) (h : p ≠ p'), (p : ℕ) = i → (p' : ℕ) = i + 1 →
        e.toLinearMap ∘ₗ (ρ (BraidGroup.σ i)).val = pairMap c h ∘ₗ e.toLinearMap := by
  obtain ⟨M, hM⟩ := exists_conj_pairLeg ht hρ hΦ hE hG hS
  refine ⟨((LinearMap.GeneralLinearGroup.generalLinearEquiv _ _ M).trans
    (baseChangeTensorPower (PowerSeries ℂ) V n)).trans
      (PiTensorProduct.congr fun _ => f), fun i p p' h hp hp' => ?_⟩
  obtain rfl : p = BraidGroup.left i := Fin.ext hp
  obtain rfl : p' = BraidGroup.right i := Fin.ext hp'
  have hmap := fun x => LinearMap.congr_fun
    (baseChangeTensorPower_seriesEnd_pairMap (n := n) (squareSeries V S.val) h) (M.val x)
  refine LinearMap.ext fun x => ?_
  have hx := LinearMap.congr_fun (hM i) x
  rw [coe_legUnit, C_exchange_mul_seriesAction_pairLeg] at hx
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.trans_apply]
  change PiTensorProduct.congr (fun _ => f) (baseChangeTensorPower (PowerSeries ℂ) V n
    (M.val ((ρ (BraidGroup.σ i)).val x))) = _
  rw [← Module.End.mul_apply, hx, Module.End.mul_apply]
  refine (congrArg (PiTensorProduct.congr fun _ => f) (hmap x)).trans ?_
  exact LinearMap.congr_fun (map_comp_pairMap (f := f.toLinearMap) hc h) _

end Series

end Canon.FiniteType.KZ

end
