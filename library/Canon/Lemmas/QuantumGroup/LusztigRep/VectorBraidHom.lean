/-
A linear map on the tensor square of the vector representation of quantum `SL₂` with the four
values of the braiding by the quasi-R-matrix commutes with the action of the quantum group.
-/
import Canon.Lemmas.QuantumGroup.LusztigRep.ClebschGordanSl2

/-!
# Maps on `V(1) ⊗ V(1)` with the values of the inverse R-matrix braiding

Over a commutative ring `k` with a unit `q = σ²`, let `f` be the linear map on the tensor square
of the vector representation `V(1) = k²` of `SL₂`, with basis `e₀`, `e₁`, whose values on the
basis tensors are

`e₀ ⊗ e₀ ↦ σ⁻¹ e₀ ⊗ e₀`, `e₀ ⊗ e₁ ↦ σ (e₁ ⊗ e₀ - (q - q⁻¹) e₀ ⊗ e₁)`, `e₁ ⊗ e₀ ↦ σ e₀ ⊗ e₁`,
`e₁ ⊗ e₁ ↦ σ⁻¹ e₁ ⊗ e₁`.

The tensor square carries the action of the integral form through the coproduct
`Δ E = E ⊗ K + 1 ⊗ E`, `Δ F = F ⊗ 1 + K⁻¹ ⊗ F` (`RestrictedUq.tensorRep`).

* `RestrictedUq.comp_tensorRep_sl2Vect_E_of_values`,
  `RestrictedUq.comp_tensorRep_sl2Vect_F_of_values`: `f` commutes with every divided power
  `E^(r)` and `F^(r)`; the checks are on the four basis tensors, where only `r = 0, 1, 2` give a
  term that is not zero.
* `RestrictedUq.mem_tensorGrading_sl2Vect_of_values`: `f` preserves the degrees.
* `RestrictedUq.comp_tensorRep_sl2Vect_of_values`: `f` commutes with the action of every element
  of the integral form, over every commutative ring; no inverse of `q + q⁻¹` is used.
-/

universe u

open TensorProduct

namespace QuantumGroup

namespace RestrictedUq

open ReductiveDatum

variable {k : Type u} [CommRing k] {q : kˣ}

/-- A linear map on `V(1) ⊗ V(1)` with the values `e₀ ⊗ e₀ ↦ σ⁻¹ e₀ ⊗ e₀`,
`e₀ ⊗ e₁ ↦ σ (e₁ ⊗ e₀ - (q - q⁻¹) e₀ ⊗ e₁)`, `e₁ ⊗ e₀ ↦ σ e₀ ⊗ e₁`, `e₁ ⊗ e₁ ↦ σ⁻¹ e₁ ⊗ e₁`, for a
square root `σ` of `q`, commutes with the divided powers `E^(r)` acting on the tensor square of
the vector representation of `SL₂`. -/
theorem comp_tensorRep_sl2Vect_E_of_values {σ : kˣ} (hσ : σ ^ 2 = q)
    (f : Module.End k ((Fin 2 → k) ⊗[k] (Fin 2 → k)))
    (h00 : f ((Pi.single 0 1 : Fin 2 → k) ⊗ₜ[k] (Pi.single 0 1 : Fin 2 → k)) =
      ((σ⁻¹ : kˣ) : k) • ((Pi.single 0 1 : Fin 2 → k) ⊗ₜ[k] (Pi.single 0 1 : Fin 2 → k)))
    (h01 : f ((Pi.single 0 1 : Fin 2 → k) ⊗ₜ[k] (Pi.single 1 1 : Fin 2 → k)) =
      (σ : k) • ((Pi.single 1 1 : Fin 2 → k) ⊗ₜ[k] (Pi.single 0 1 : Fin 2 → k) -
        ((q : k) - ((q⁻¹ : kˣ) : k)) •
          (Pi.single 0 1 : Fin 2 → k) ⊗ₜ[k] (Pi.single 1 1 : Fin 2 → k)))
    (h10 : f ((Pi.single 1 1 : Fin 2 → k) ⊗ₜ[k] (Pi.single 0 1 : Fin 2 → k)) =
      (σ : k) • ((Pi.single 0 1 : Fin 2 → k) ⊗ₜ[k] (Pi.single 1 1 : Fin 2 → k)))
    (h11 : f ((Pi.single 1 1 : Fin 2 → k) ⊗ₜ[k] (Pi.single 1 1 : Fin 2 → k)) =
      ((σ⁻¹ : kˣ) : k) • ((Pi.single 1 1 : Fin 2 → k) ⊗ₜ[k] (Pi.single 1 1 : Fin 2 → k)))
    (r : ℕ) :
    f ∘ₗ tensorRep sl2.isFiniteType (sl2.weylRep k q 1 1 rfl) (sl2.weylRep k q 1 1 rfl)
        (E sl2.latticeDatum k q 0 r) =
      tensorRep sl2.isFiniteType (sl2.weylRep k q 1 1 rfl) (sl2.weylRep k q 1 1 rfl)
        (E sl2.latticeDatum k q 0 r) ∘ₗ f := by
  subst hσ
  have hs : (σ : k) * ((σ⁻¹ : kˣ) : k) = 1 := Units.mul_inv σ
  have hq : ((σ ^ 2 : kˣ) : k) = (σ : k) ^ 2 := Units.val_pow_eq_pow_val σ 2
  have hq' : (((σ ^ 2)⁻¹ : kˣ) : k) = ((σ⁻¹ : kˣ) : k) ^ 2 := by
    rw [← inv_pow, Units.val_pow_eq_pow_val]
  refine (Module.Basis.tensorProduct (Pi.basisFun k (Fin 2)) (Pi.basisFun k (Fin 2))).ext ?_
  rintro ⟨a, b⟩
  rw [Module.Basis.tensorProduct_apply, Pi.basisFun_apply, Pi.basisFun_apply,
    LinearMap.comp_apply, LinearMap.comp_apply]
  match a, b, r with
  | a, b, 0 => rw [E_zero, map_one, Module.End.one_apply, Module.End.one_apply]
  | 0, 0, r + 1 =>
    rw [tensorRep_sl2Vect_E_eq_zero k _ (r + 1) 0 0 (Nat.succ_pos r), map_zero, h00, map_smul,
      tensorRep_sl2Vect_E_eq_zero k _ (r + 1) 0 0 (Nat.succ_pos r), smul_zero]
  | 0, 1, 1 =>
    rw [tensorRep_sl2Vect_E_up_down, h00, h01, map_smul, map_sub, map_smul,
      tensorRep_sl2Vect_E_down_up, tensorRep_sl2Vect_E_up_down, hq, hq']
    linear_combination (norm := module) (-((σ⁻¹ : kˣ) : k) * hs) •
      ((Pi.single 0 1 : Fin 2 → k) ⊗ₜ[k] (Pi.single 0 1 : Fin 2 → k))
  | 0, 1, r + 2 =>
    rw [tensorRep_sl2Vect_E_eq_zero k _ (r + 2) 0 1 (by omega), map_zero, h01, map_smul, map_sub,
      map_smul, tensorRep_sl2Vect_E_eq_zero k _ (r + 2) 1 0 (by omega),
      tensorRep_sl2Vect_E_eq_zero k _ (r + 2) 0 1 (by omega), smul_zero, sub_zero, smul_zero]
  | 1, 0, 1 =>
    rw [tensorRep_sl2Vect_E_down_up, map_smul, h00, h10, map_smul,
      tensorRep_sl2Vect_E_up_down, hq]
    linear_combination (norm := module) ((σ : k) * hs) •
      ((Pi.single 0 1 : Fin 2 → k) ⊗ₜ[k] (Pi.single 0 1 : Fin 2 → k))
  | 1, 0, r + 2 =>
    rw [tensorRep_sl2Vect_E_eq_zero k _ (r + 2) 1 0 (by omega), map_zero, h10, map_smul,
      tensorRep_sl2Vect_E_eq_zero k _ (r + 2) 0 1 (by omega), smul_zero]
  | 1, 1, 1 =>
    rw [tensorRep_sl2Vect_E_down_down, map_add, map_smul, h01, h10, h11, map_smul,
      tensorRep_sl2Vect_E_down_down, hq, hq']
    linear_combination (norm := module)
      (((σ⁻¹ : kˣ) : k) * hs) •
        ((Pi.single 1 1 : Fin 2 → k) ⊗ₜ[k] (Pi.single 0 1 : Fin 2 → k)) +
      ((-(σ : k) ^ 2 * ((σ⁻¹ : kˣ) : k) - (σ : k) + ((σ⁻¹ : kˣ) : k) ^ 3) * hs) •
        ((Pi.single 0 1 : Fin 2 → k) ⊗ₜ[k] (Pi.single 1 1 : Fin 2 → k))
  | 1, 1, 2 =>
    rw [tensorRep_sl2Vect_E_two_down_down, h00, h11, map_smul,
      tensorRep_sl2Vect_E_two_down_down]
  | 1, 1, r + 3 =>
    rw [tensorRep_sl2Vect_E_eq_zero k _ (r + 3) 1 1 (by omega), map_zero, h11, map_smul,
      tensorRep_sl2Vect_E_eq_zero k _ (r + 3) 1 1 (by omega), smul_zero]

/-- A linear map on `V(1) ⊗ V(1)` with the values `e₀ ⊗ e₀ ↦ σ⁻¹ e₀ ⊗ e₀`,
`e₀ ⊗ e₁ ↦ σ (e₁ ⊗ e₀ - (q - q⁻¹) e₀ ⊗ e₁)`, `e₁ ⊗ e₀ ↦ σ e₀ ⊗ e₁`, `e₁ ⊗ e₁ ↦ σ⁻¹ e₁ ⊗ e₁`, for a
square root `σ` of `q`, commutes with the divided powers `F^(r)` acting on the tensor square of
the vector representation of `SL₂`. -/
theorem comp_tensorRep_sl2Vect_F_of_values {σ : kˣ} (hσ : σ ^ 2 = q)
    (f : Module.End k ((Fin 2 → k) ⊗[k] (Fin 2 → k)))
    (h00 : f ((Pi.single 0 1 : Fin 2 → k) ⊗ₜ[k] (Pi.single 0 1 : Fin 2 → k)) =
      ((σ⁻¹ : kˣ) : k) • ((Pi.single 0 1 : Fin 2 → k) ⊗ₜ[k] (Pi.single 0 1 : Fin 2 → k)))
    (h01 : f ((Pi.single 0 1 : Fin 2 → k) ⊗ₜ[k] (Pi.single 1 1 : Fin 2 → k)) =
      (σ : k) • ((Pi.single 1 1 : Fin 2 → k) ⊗ₜ[k] (Pi.single 0 1 : Fin 2 → k) -
        ((q : k) - ((q⁻¹ : kˣ) : k)) •
          (Pi.single 0 1 : Fin 2 → k) ⊗ₜ[k] (Pi.single 1 1 : Fin 2 → k)))
    (h10 : f ((Pi.single 1 1 : Fin 2 → k) ⊗ₜ[k] (Pi.single 0 1 : Fin 2 → k)) =
      (σ : k) • ((Pi.single 0 1 : Fin 2 → k) ⊗ₜ[k] (Pi.single 1 1 : Fin 2 → k)))
    (h11 : f ((Pi.single 1 1 : Fin 2 → k) ⊗ₜ[k] (Pi.single 1 1 : Fin 2 → k)) =
      ((σ⁻¹ : kˣ) : k) • ((Pi.single 1 1 : Fin 2 → k) ⊗ₜ[k] (Pi.single 1 1 : Fin 2 → k)))
    (r : ℕ) :
    f ∘ₗ tensorRep sl2.isFiniteType (sl2.weylRep k q 1 1 rfl) (sl2.weylRep k q 1 1 rfl)
        (F sl2.latticeDatum k q 0 r) =
      tensorRep sl2.isFiniteType (sl2.weylRep k q 1 1 rfl) (sl2.weylRep k q 1 1 rfl)
        (F sl2.latticeDatum k q 0 r) ∘ₗ f := by
  subst hσ
  have hs : (σ : k) * ((σ⁻¹ : kˣ) : k) = 1 := Units.mul_inv σ
  have hq : ((σ ^ 2 : kˣ) : k) = (σ : k) ^ 2 := Units.val_pow_eq_pow_val σ 2
  have hq' : (((σ ^ 2)⁻¹ : kˣ) : k) = ((σ⁻¹ : kˣ) : k) ^ 2 := by
    rw [← inv_pow, Units.val_pow_eq_pow_val]
  refine (Module.Basis.tensorProduct (Pi.basisFun k (Fin 2)) (Pi.basisFun k (Fin 2))).ext ?_
  rintro ⟨a, b⟩
  rw [Module.Basis.tensorProduct_apply, Pi.basisFun_apply, Pi.basisFun_apply,
    LinearMap.comp_apply, LinearMap.comp_apply]
  match a, b, r with
  | a, b, 0 => rw [F_zero, map_one, Module.End.one_apply, Module.End.one_apply]
  | 0, 0, 1 =>
    rw [tensorRep_sl2Vect_F_up_up, map_add, map_smul, h00, h01, h10, map_smul,
      tensorRep_sl2Vect_F_up_up, hq, hq']
    linear_combination (norm := module)
      (((σ⁻¹ : kˣ) : k) * hs) •
        ((Pi.single 1 1 : Fin 2 → k) ⊗ₜ[k] (Pi.single 0 1 : Fin 2 → k)) +
      ((-(σ : k) ^ 2 * ((σ⁻¹ : kˣ) : k) - (σ : k) + ((σ⁻¹ : kˣ) : k) ^ 3) * hs) •
        ((Pi.single 0 1 : Fin 2 → k) ⊗ₜ[k] (Pi.single 1 1 : Fin 2 → k))
  | 0, 0, 2 =>
    rw [tensorRep_sl2Vect_F_two_up_up, h00, h11, map_smul, tensorRep_sl2Vect_F_two_up_up]
  | 0, 0, r + 3 =>
    rw [tensorRep_sl2Vect_F_eq_zero k _ (r + 3) 0 0 (by omega), map_zero, h00, map_smul,
      tensorRep_sl2Vect_F_eq_zero k _ (r + 3) 0 0 (by omega), smul_zero]
  | 0, 1, 1 =>
    rw [tensorRep_sl2Vect_F_up_down, h11, h01, map_smul, map_sub, map_smul,
      tensorRep_sl2Vect_F_down_up, tensorRep_sl2Vect_F_up_down, hq, hq']
    linear_combination (norm := module) (-((σ⁻¹ : kˣ) : k) * hs) •
      ((Pi.single 1 1 : Fin 2 → k) ⊗ₜ[k] (Pi.single 1 1 : Fin 2 → k))
  | 0, 1, r + 2 =>
    rw [tensorRep_sl2Vect_F_eq_zero k _ (r + 2) 0 1 (by omega), map_zero, h01, map_smul, map_sub,
      map_smul, tensorRep_sl2Vect_F_eq_zero k _ (r + 2) 1 0 (by omega),
      tensorRep_sl2Vect_F_eq_zero k _ (r + 2) 0 1 (by omega), smul_zero, sub_zero, smul_zero]
  | 1, 0, 1 =>
    rw [tensorRep_sl2Vect_F_down_up, map_smul, h11, h10, map_smul,
      tensorRep_sl2Vect_F_up_down, hq]
    linear_combination (norm := module) ((σ : k) * hs) •
      ((Pi.single 1 1 : Fin 2 → k) ⊗ₜ[k] (Pi.single 1 1 : Fin 2 → k))
  | 1, 0, r + 2 =>
    rw [tensorRep_sl2Vect_F_eq_zero k _ (r + 2) 1 0 (by omega), map_zero, h10, map_smul,
      tensorRep_sl2Vect_F_eq_zero k _ (r + 2) 0 1 (by omega), smul_zero]
  | 1, 1, r + 1 =>
    rw [tensorRep_sl2Vect_F_eq_zero k _ (r + 1) 1 1 (by omega), map_zero, h11, map_smul,
      tensorRep_sl2Vect_F_eq_zero k _ (r + 1) 1 1 (by omega), smul_zero]

/-- A linear map on `V(1) ⊗ V(1)` that sends `e₀ ⊗ e₀` and `e₁ ⊗ e₁` to multiples of themselves
and `e₀ ⊗ e₁`, `e₁ ⊗ e₀` to combinations of these two, with the coefficients of the statement,
preserves the degrees of the tensor square of the vector representation of `SL₂`. -/
theorem mem_tensorGrading_sl2Vect_of_values {σ : kˣ}
    (f : Module.End k ((Fin 2 → k) ⊗[k] (Fin 2 → k)))
    (h00 : f ((Pi.single 0 1 : Fin 2 → k) ⊗ₜ[k] (Pi.single 0 1 : Fin 2 → k)) =
      ((σ⁻¹ : kˣ) : k) • ((Pi.single 0 1 : Fin 2 → k) ⊗ₜ[k] (Pi.single 0 1 : Fin 2 → k)))
    (h01 : f ((Pi.single 0 1 : Fin 2 → k) ⊗ₜ[k] (Pi.single 1 1 : Fin 2 → k)) =
      (σ : k) • ((Pi.single 1 1 : Fin 2 → k) ⊗ₜ[k] (Pi.single 0 1 : Fin 2 → k) -
        ((q : k) - ((q⁻¹ : kˣ) : k)) •
          (Pi.single 0 1 : Fin 2 → k) ⊗ₜ[k] (Pi.single 1 1 : Fin 2 → k)))
    (h10 : f ((Pi.single 1 1 : Fin 2 → k) ⊗ₜ[k] (Pi.single 0 1 : Fin 2 → k)) =
      (σ : k) • ((Pi.single 0 1 : Fin 2 → k) ⊗ₜ[k] (Pi.single 1 1 : Fin 2 → k)))
    (h11 : f ((Pi.single 1 1 : Fin 2 → k) ⊗ₜ[k] (Pi.single 1 1 : Fin 2 → k)) =
      ((σ⁻¹ : kˣ) : k) • ((Pi.single 1 1 : Fin 2 → k) ⊗ₜ[k] (Pi.single 1 1 : Fin 2 → k)))
    (x : ℤ) (t : (Fin 2 → k) ⊗[k] (Fin 2 → k))
    (ht : t ∈ Submodule.tensorGrading (sl2.weylDegree k 1 1) (sl2.weylDegree k 1 1) x) :
    f t ∈ Submodule.tensorGrading (sl2.weylDegree k 1 1) (sl2.weylDegree k 1 1) x := by
  obtain ⟨g00, g01, g10, g11⟩ := LusztigRep.sl2Vect_tmul_mem_tensorGrading k
  refine Submodule.tensorGrading_induction
    (p := fun t => f t ∈
      Submodule.tensorGrading (sl2.weylDegree k 1 1) (sl2.weylDegree k 1 1) x) ?_ ?_ ?_ ?_ ht
  · rw [map_zero]
    exact zero_mem _
  · intro a b hab v hv w hw
    rw [LusztigRep.sum_sl2Coord_smul k (v ⊗ₜ[k] w), LusztigRep.sl2Coord_tmul,
      LusztigRep.sl2Coord_tmul, LusztigRep.sl2Coord_tmul, LusztigRep.sl2Coord_tmul, map_add,
      map_add, map_add, map_smul, map_smul, map_smul, map_smul, h00, h01, h10, h11]
    refine add_mem (add_mem (add_mem ?_ ?_) ?_) ?_
    · by_cases hx : x = 2
      · rw [hx]
        exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ g00)
      · rw [LusztigRep.sl2Vect_coord_mul_eq_zero k hv hw 0 0 (hab ▸ fun h => hx h.symm),
          zero_smul]
        exact zero_mem _
    · by_cases hx : x = 0
      · rw [hx]
        exact Submodule.smul_mem _ _
          (Submodule.smul_mem _ _ (sub_mem g10 (Submodule.smul_mem _ _ g01)))
      · rw [LusztigRep.sl2Vect_coord_mul_eq_zero k hv hw 0 1 (hab ▸ fun h => hx h.symm),
          zero_smul]
        exact zero_mem _
    · by_cases hx : x = 0
      · rw [hx]
        exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ g01)
      · rw [LusztigRep.sl2Vect_coord_mul_eq_zero k hv hw 1 0 (hab ▸ fun h => hx h.symm),
          zero_smul]
        exact zero_mem _
    · by_cases hx : x = -2
      · rw [hx]
        exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ g11)
      · rw [LusztigRep.sl2Vect_coord_mul_eq_zero k hv hw 1 1 (hab ▸ fun h => hx h.symm),
          zero_smul]
        exact zero_mem _
  · intro s t hs ht
    rw [map_add]
    exact add_mem hs ht
  · intro c t ht
    rw [map_smul]
    exact Submodule.smul_mem _ _ ht

/-- A linear map on `V(1) ⊗ V(1)` with the values `e₀ ⊗ e₀ ↦ σ⁻¹ e₀ ⊗ e₀`,
`e₀ ⊗ e₁ ↦ σ (e₁ ⊗ e₀ - (q - q⁻¹) e₀ ⊗ e₁)`, `e₁ ⊗ e₀ ↦ σ e₀ ⊗ e₁`, `e₁ ⊗ e₁ ↦ σ⁻¹ e₁ ⊗ e₁`, for a
square root `σ` of `q`, commutes with the action of every element of the integral form of the
quantum group on the tensor square of the vector representation of `SL₂`. -/
theorem comp_tensorRep_sl2Vect_of_values {σ : kˣ} (hσ : σ ^ 2 = q)
    (f : Module.End k ((Fin 2 → k) ⊗[k] (Fin 2 → k)))
    (h00 : f ((Pi.single 0 1 : Fin 2 → k) ⊗ₜ[k] (Pi.single 0 1 : Fin 2 → k)) =
      ((σ⁻¹ : kˣ) : k) • ((Pi.single 0 1 : Fin 2 → k) ⊗ₜ[k] (Pi.single 0 1 : Fin 2 → k)))
    (h01 : f ((Pi.single 0 1 : Fin 2 → k) ⊗ₜ[k] (Pi.single 1 1 : Fin 2 → k)) =
      (σ : k) • ((Pi.single 1 1 : Fin 2 → k) ⊗ₜ[k] (Pi.single 0 1 : Fin 2 → k) -
        ((q : k) - ((q⁻¹ : kˣ) : k)) •
          (Pi.single 0 1 : Fin 2 → k) ⊗ₜ[k] (Pi.single 1 1 : Fin 2 → k)))
    (h10 : f ((Pi.single 1 1 : Fin 2 → k) ⊗ₜ[k] (Pi.single 0 1 : Fin 2 → k)) =
      (σ : k) • ((Pi.single 0 1 : Fin 2 → k) ⊗ₜ[k] (Pi.single 1 1 : Fin 2 → k)))
    (h11 : f ((Pi.single 1 1 : Fin 2 → k) ⊗ₜ[k] (Pi.single 1 1 : Fin 2 → k)) =
      ((σ⁻¹ : kˣ) : k) • ((Pi.single 1 1 : Fin 2 → k) ⊗ₜ[k] (Pi.single 1 1 : Fin 2 → k)))
    (a : RestrictedUq sl2.latticeDatum k q) :
    f ∘ₗ tensorRep sl2.isFiniteType (sl2.weylRep k q 1 1 rfl) (sl2.weylRep k q 1 1 rfl) a =
      tensorRep sl2.isFiniteType (sl2.weylRep k q 1 1 rfl) (sl2.weylRep k q 1 1 rfl) a ∘ₗ f :=
  comp_eq_comp_of_divided
    (Submodule.iSup_tensorGrading (LusztigRep.weyl sl2 k q 1 1 rfl).iSup_weight
      (LusztigRep.weyl sl2 k q 1 1 rfl).iSup_weight)
    (fun μ _ _ ht => LusztigRep.tensorRep_K_apply (LusztigRep.weyl sl2 k q 1 1 rfl)
      (LusztigRep.weyl sl2 k q 1 1 rfl) μ ht)
    (fun μ _ _ ht => LusztigRep.tensorRep_K_apply (LusztigRep.weyl sl2 k q 1 1 rfl)
      (LusztigRep.weyl sl2 k q 1 1 rfl) μ ht)
    (mem_tensorGrading_sl2Vect_of_values f h00 h01 h10 h11)
    (fun i r => by
      obtain rfl : i = 0 := Subsingleton.elim _ _
      exact comp_tensorRep_sl2Vect_E_of_values hσ f h00 h01 h10 h11 r)
    (fun i r => by
      obtain rfl : i = 0 := Subsingleton.elim _ _
      exact comp_tensorRep_sl2Vect_F_of_values hσ f h00 h01 h10 h11 r) a

end RestrictedUq

end QuantumGroup
