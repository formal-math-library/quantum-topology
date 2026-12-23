import Canon.Other.Proofs.Algebra.CompletedQuasiHopf
import Canon.Other.Proofs.Lemmas.Algebra.CompletedExtend

/-!
# Maps applied in every leg of completed tensor powers

The map of completed tensor powers induced by `s : A → B[[ℏ]]` commutes with the placing of legs;
it intertwines comultiplications and counits in one leg as soon as `s` intertwines them.

## Main statements

* `Canon.HAdic.extend_powerMap_eq_zero`
* `Canon.HAdic.extend_powerMap_comulFirst`, `Canon.HAdic.extend_powerMap_comulSecond`
* `Canon.HAdic.mapAlgHom_counitLeg_extend_powerMap`
-/

open scoped TensorProduct
open PowerSeries

noncomputable section

namespace Canon.HAdic

variable {k : Type*} [CommRing k] {A B : Type*} [Ring A] [Algebra k A] [Ring B] [Algebra k B]
  (s : A →ₐ[k] PowerSeries B) {m n : ℕ}

/-- The induced map on one leg. -/
theorem powerMap_single (i : Fin n) (x : A) :
    powerMap s n (PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin n ↦ A) i x) =
      legSeries i (s x) :=
  tensorPowerLift_single _ _ i x

/-- The induced map on a series in one leg. -/
theorem extend_powerMap_legSeries (i : Fin n) (u : PowerSeries A) :
    extend (powerMap s n) (legSeries i u) = legSeries i (extend s u) := by
  rw [legSeries, extend_map_right, legSeries, ← extend_map_left]
  exact congrArg (extend · u) (AlgHom.ext fun x ↦ powerMap_single s i x)

/-- The induced maps commute with the placing of legs. -/
theorem extend_powerMap_placeLegs (σ : Fin m ↪ Fin n) (u : PowerSeries (⨂[k] _ : Fin m, A)) :
    extend (powerMap s n) (mapAlgHom (placeLegs σ) u) =
      mapAlgHom (placeLegs σ) (extend (powerMap s m) u) := by
  rw [extend_map_right, ← extend_map_left]
  refine congrArg (extend · u) (PiTensorProduct.algHom_ext fun i ↦ AlgHom.ext fun x ↦ ?_)
  simp only [AlgHom.comp_apply, powerMap_single, mapAlgHom_placeLegs_legSeries]
  rw [show placeLegs σ (PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin m ↦ A) i x) =
    PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin n ↦ A) (σ i) x from
      tensorPowerLift_single _ _ i x, powerMap_single]

/-- The induced map kills the closed ideal generated in the legs by what `s` kills. -/
theorem extend_powerMap_eq_zero {S : Set (PowerSeries A)} (h : ∀ r ∈ S, extend s r = 0)
    {u : PowerSeries (⨂[k] _ : Fin n, A)}
    (hu : u ∈ closedSpan {x | ∃ (i : Fin n) (r : PowerSeries A), r ∈ S ∧ legSeries i r = x}) :
    extend (powerMap s n) u = 0 := by
  refine extend_eq_zero_of_mem_closedSpan _ ?_ hu
  rintro _ ⟨i, r, hr, rfl⟩
  rw [extend_powerMap_legSeries, h r hr, map_zero]

section Comul

variable {Δ₀ : A →ₐ[k] PowerSeries (⨂[k] _ : Fin 2, A)}
  {Δ : B →ₐ[k] PowerSeries (⨂[k] _ : Fin 2, B)}
  (h : ∀ x, extend (powerMap s 2) (Δ₀ x) = extend Δ (s x))

include h in
/-- The induced maps intertwine comultiplications in the first leg. -/
theorem extend_powerMap_comulFirst (u : PowerSeries (⨂[k] _ : Fin 2, A)) :
    extend (powerMap s 3) (extend (comulFirst Δ₀) u) =
      extend (comulFirst Δ) (extend (powerMap s 2) u) := by
  rw [← extend_extend, ← extend_extend]
  refine congrArg (extend · u) (PiTensorProduct.algHom_ext fun i ↦ AlgHom.ext fun x ↦ ?_)
  simp only [AlgHom.comp_apply]
  rw [powerMap_single, comulFirst, comulFirst, tensorPowerLift_single]
  rw [show legSeries i (s x) = mapAlgHom
    (PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin 2 ↦ B) i) (s x) from rfl]
  conv_rhs => rw [extend_map_right]
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  · simp only [Matrix.cons_val_zero, AlgHom.comp_apply, extend_powerMap_placeLegs, h]
    rw [← extend_map_left]
    refine congrArg (extend · (s x)) (AlgHom.ext fun y ↦ ?_)
    conv_rhs => rw [AlgHom.comp_apply, tensorPowerLift_single]
    rfl
  · simp only [Matrix.cons_val_one, Matrix.cons_val_zero, AlgHom.comp_apply]
    rw [show constSeries k A x = PowerSeries.C x from rfl, extend_powerMap_legSeries,
      extend_apply_C]
    conv_lhs => rw [legSeries, ← extend_constSeries_comp]
    refine congrArg (extend · (s x)) (AlgHom.ext fun y ↦ ?_)
    conv_rhs => rw [AlgHom.comp_apply, tensorPowerLift_single]
    exact (PowerSeries.map_C _ y).symm

include h in
/-- The induced maps intertwine comultiplications in the second leg. -/
theorem extend_powerMap_comulSecond (u : PowerSeries (⨂[k] _ : Fin 2, A)) :
    extend (powerMap s 3) (extend (comulSecond Δ₀) u) =
      extend (comulSecond Δ) (extend (powerMap s 2) u) := by
  rw [← extend_extend, ← extend_extend]
  refine congrArg (extend · u) (PiTensorProduct.algHom_ext fun i ↦ AlgHom.ext fun x ↦ ?_)
  simp only [AlgHom.comp_apply]
  rw [powerMap_single, comulSecond, comulSecond, tensorPowerLift_single]
  rw [show legSeries i (s x) = mapAlgHom
    (PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin 2 ↦ B) i) (s x) from rfl]
  conv_rhs => rw [extend_map_right]
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  · simp only [Matrix.cons_val_zero, AlgHom.comp_apply]
    rw [show constSeries k A x = PowerSeries.C x from rfl, extend_powerMap_legSeries,
      extend_apply_C]
    conv_lhs => rw [legSeries, ← extend_constSeries_comp]
    refine congrArg (extend · (s x)) (AlgHom.ext fun y ↦ ?_)
    conv_rhs => rw [AlgHom.comp_apply, tensorPowerLift_single]
    exact (PowerSeries.map_C _ y).symm
  · simp only [Matrix.cons_val_one, Matrix.cons_val_zero, AlgHom.comp_apply,
      extend_powerMap_placeLegs, h]
    rw [← extend_map_left]
    refine congrArg (extend · (s x)) (AlgHom.ext fun y ↦ ?_)
    conv_rhs => rw [AlgHom.comp_apply, tensorPowerLift_single]
    rfl

end Comul

/-- The induced maps intertwine counits in one leg. -/
theorem mapAlgHom_counitLeg_extend_powerMap {ε₀ : A →ₐ[k] k} {ε : B →ₐ[k] k}
    (h : ∀ x, mapAlgHom ε (s x) = PowerSeries.C (ε₀ x)) (j : Fin (n + 1))
    (u : PowerSeries (⨂[k] _ : Fin (n + 1), A)) :
    mapAlgHom (counitLeg ε j) (extend (powerMap s (n + 1)) u) =
      extend (powerMap s n) (mapAlgHom (counitLeg ε₀ j) u) := by
  rw [← extend_map_left, extend_map_right]
  refine congrArg (extend · u) (PiTensorProduct.algHom_ext fun i ↦ AlgHom.ext fun x ↦ ?_)
  simp only [AlgHom.comp_apply]
  rw [powerMap_single, show counitLeg ε₀ j
      (PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin (n + 1) ↦ A) i x) = _ from
        tensorPowerLift_single _ _ i x]
  refine Eq.trans (b := mapAlgHom ((counitLeg ε j).comp
    (PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin (n + 1) ↦ B) i)) (s x)) ?_ ?_
  · ext N; simp [legSeries, mapAlgHom_apply]
  have e : (counitLeg ε j).comp
      (PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin (n + 1) ↦ B) i) =
      (j.insertNth ((Algebra.ofId k (⨂[k] _ : Fin n, B)).comp ε)
        (fun i ↦ PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin n ↦ B) i) :
          Fin (n + 1) → B →ₐ[k] ⨂[k] _ : Fin n, B) i :=
    AlgHom.ext fun y ↦ by rw [AlgHom.comp_apply, counitLeg, tensorPowerLift_single]
  rw [e]
  rcases Fin.eq_self_or_eq_succAbove j i with rfl | ⟨i, rfl⟩
  · simp only [Fin.insertNth_apply_same, AlgHom.comp_apply, Algebra.ofId_apply, AlgHom.commutes]
    refine Eq.trans (b := mapAlgHom (Algebra.ofId k _) (mapAlgHom ε (s x))) ?_ ?_
    · ext N; simp [mapAlgHom_apply]
    rw [h, mapAlgHom_apply, PowerSeries.map_C, PowerSeries.algebraMap_apply]
    rfl
  · simp only [Fin.insertNth_apply_succAbove, powerMap_single]
    rfl

end Canon.HAdic

end
