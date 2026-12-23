import Canon.Lemmas.QuantumSl2.Unrolled.SimpleShift

/-!
# Unit and associativity isomorphisms for the tensor product of weight modules

For every Hopf structure `Δ` on the restricted unrolled quantum group the tensor product
`QuantumSl2.WeightModule.tensorObj Δ` of weight modules is associative and has the one-dimensional
module `C^H_0` as a unit, up to isomorphism of weight modules:

* `nonempty_iso_tensorObj_assoc`: `(M ⊗ N) ⊗ P ≅ M ⊗ (N ⊗ P)`, by the associator of vector spaces;
* `nonempty_iso_tensorObj_oneDim_zero`: `M ≅ M ⊗ C^H_0`;
* `nonempty_iso_oneDim_zero_tensorObj`: `M ≅ C^H_0 ⊗ M`.

The maps are checked against the five generators on pure tensors.
-/

universe u

open Complex TensorProduct

namespace QuantumSl2

namespace WeightModule

variable {r : ℕ}

/-- The tensor product of weight modules is associative: the associator of vector spaces is an
isomorphism `(M ⊗ N) ⊗ P ≅ M ⊗ (N ⊗ P)` of weight modules, for every Hopf structure. -/
theorem nonempty_iso_tensorObj_assoc (Δ : Restricted.HopfStructure ℂ (qRootUnit r) r)
    (M N P : WeightModule.{u} r) :
    Nonempty (tensorObj Δ (tensorObj Δ M N) P ≅ tensorObj Δ M (tensorObj Δ N P)) := by
  let e : tensorObj Δ (tensorObj Δ M N) P ≃ₗ[ℂ] tensorObj Δ M (tensorObj Δ N P) :=
    TensorProduct.assoc ℂ M N P
  refine ⟨isoOfLinearEquiv e fun g => ?_⟩
  refine TensorProduct.ext_threefold fun u v w => ?_
  show e ((tensorObj Δ (tensorObj Δ M N) P).ρ (Restricted.gen g)
      ((u ⊗ₜ[ℂ] v : tensorObj Δ M N) ⊗ₜ[ℂ] w)) =
    (tensorObj Δ M (tensorObj Δ N P)).ρ (Restricted.gen g) (u ⊗ₜ[ℂ] (v ⊗ₜ[ℂ] w))
  cases g with
  | E =>
    rw [tensorObj_rho_E_tmul Δ (tensorObj Δ M N) P (u ⊗ₜ[ℂ] v) w,
      tensorObj_rho_E_tmul Δ M N u v,
      tensorObj_rho_E_tmul Δ M (tensorObj Δ N P) u (v ⊗ₜ[ℂ] w),
      tensorObj_rho_E_tmul Δ N P v w,
      tensorObj_rho_K_tmul Δ N P v w]
    show TensorProduct.assoc ℂ M N P
        ((u ⊗ₜ[ℂ] v) ⊗ₜ[ℂ] P.ρ (Restricted.gen .E) w +
          (u ⊗ₜ[ℂ] N.ρ (Restricted.gen .E) v +
            M.ρ (Restricted.gen .E) u ⊗ₜ[ℂ] N.ρ (Restricted.gen .K) v) ⊗ₜ[ℂ]
              P.ρ (Restricted.gen .K) w) =
      u ⊗ₜ[ℂ] (v ⊗ₜ[ℂ] P.ρ (Restricted.gen .E) w +
          N.ρ (Restricted.gen .E) v ⊗ₜ[ℂ] P.ρ (Restricted.gen .K) w) +
        M.ρ (Restricted.gen .E) u ⊗ₜ[ℂ]
          (N.ρ (Restricted.gen .K) v ⊗ₜ[ℂ] P.ρ (Restricted.gen .K) w)
    simp only [add_tmul, tmul_add, map_add, TensorProduct.assoc_tmul, add_assoc]
  | F =>
    rw [tensorObj_rho_F_tmul Δ (tensorObj Δ M N) P (u ⊗ₜ[ℂ] v) w,
      tensorObj_rho_Kinv_tmul Δ M N u v,
      tensorObj_rho_F_tmul Δ M N u v,
      tensorObj_rho_F_tmul Δ M (tensorObj Δ N P) u (v ⊗ₜ[ℂ] w),
      tensorObj_rho_F_tmul Δ N P v w]
    show TensorProduct.assoc ℂ M N P
        ((M.ρ (Restricted.gen .Kinv) u ⊗ₜ[ℂ] N.ρ (Restricted.gen .Kinv) v) ⊗ₜ[ℂ]
            P.ρ (Restricted.gen .F) w +
          (M.ρ (Restricted.gen .Kinv) u ⊗ₜ[ℂ] N.ρ (Restricted.gen .F) v +
            M.ρ (Restricted.gen .F) u ⊗ₜ[ℂ] v) ⊗ₜ[ℂ] w) =
      M.ρ (Restricted.gen .Kinv) u ⊗ₜ[ℂ]
          (N.ρ (Restricted.gen .Kinv) v ⊗ₜ[ℂ] P.ρ (Restricted.gen .F) w +
            N.ρ (Restricted.gen .F) v ⊗ₜ[ℂ] w) +
        M.ρ (Restricted.gen .F) u ⊗ₜ[ℂ] (v ⊗ₜ[ℂ] w)
    simp only [add_tmul, tmul_add, map_add, TensorProduct.assoc_tmul, add_assoc]
  | K =>
    rw [tensorObj_rho_K_tmul Δ (tensorObj Δ M N) P (u ⊗ₜ[ℂ] v) w,
      tensorObj_rho_K_tmul Δ M N u v,
      tensorObj_rho_K_tmul Δ M (tensorObj Δ N P) u (v ⊗ₜ[ℂ] w),
      tensorObj_rho_K_tmul Δ N P v w]
    show TensorProduct.assoc ℂ M N P
        ((M.ρ (Restricted.gen .K) u ⊗ₜ[ℂ] N.ρ (Restricted.gen .K) v) ⊗ₜ[ℂ]
          P.ρ (Restricted.gen .K) w) =
      M.ρ (Restricted.gen .K) u ⊗ₜ[ℂ]
          (N.ρ (Restricted.gen .K) v ⊗ₜ[ℂ] P.ρ (Restricted.gen .K) w)
    rw [TensorProduct.assoc_tmul]
  | Kinv =>
    rw [tensorObj_rho_Kinv_tmul Δ (tensorObj Δ M N) P (u ⊗ₜ[ℂ] v) w,
      tensorObj_rho_Kinv_tmul Δ M N u v,
      tensorObj_rho_Kinv_tmul Δ M (tensorObj Δ N P) u (v ⊗ₜ[ℂ] w),
      tensorObj_rho_Kinv_tmul Δ N P v w]
    show TensorProduct.assoc ℂ M N P
        ((M.ρ (Restricted.gen .Kinv) u ⊗ₜ[ℂ] N.ρ (Restricted.gen .Kinv) v) ⊗ₜ[ℂ]
          P.ρ (Restricted.gen .Kinv) w) =
      M.ρ (Restricted.gen .Kinv) u ⊗ₜ[ℂ]
          (N.ρ (Restricted.gen .Kinv) v ⊗ₜ[ℂ] P.ρ (Restricted.gen .Kinv) w)
    rw [TensorProduct.assoc_tmul]
  | H =>
    rw [tensorObj_rho_H_tmul Δ (tensorObj Δ M N) P (u ⊗ₜ[ℂ] v) w,
      tensorObj_rho_H_tmul Δ M N u v,
      tensorObj_rho_H_tmul Δ M (tensorObj Δ N P) u (v ⊗ₜ[ℂ] w),
      tensorObj_rho_H_tmul Δ N P v w]
    show TensorProduct.assoc ℂ M N P
        ((M.ρ (Restricted.gen .H) u ⊗ₜ[ℂ] v + u ⊗ₜ[ℂ] N.ρ (Restricted.gen .H) v) ⊗ₜ[ℂ] w +
          (u ⊗ₜ[ℂ] v) ⊗ₜ[ℂ] P.ρ (Restricted.gen .H) w) =
      M.ρ (Restricted.gen .H) u ⊗ₜ[ℂ] (v ⊗ₜ[ℂ] w) +
        u ⊗ₜ[ℂ] (N.ρ (Restricted.gen .H) v ⊗ₜ[ℂ] w + v ⊗ₜ[ℂ] P.ρ (Restricted.gen .H) w)
    simp only [add_tmul, tmul_add, map_add, TensorProduct.assoc_tmul, add_assoc]

/-- The one-dimensional module `C^H_0` is a right unit for the tensor product of weight modules:
`v ↦ v ⊗ 1` is an isomorphism `M ≅ M ⊗ C^H_0`, for every Hopf structure. -/
theorem nonempty_iso_tensorObj_oneDim_zero (r : ℕ) [r.AtLeastTwo]
    (Δ : Restricted.HopfStructure ℂ (qRootUnit r) r) (M : WeightModule.{0} r) :
    Nonempty (M ≅ tensorObj Δ M (oneDim r 0)) := by
  have hq : qPow r (((0 : ℤ) : ℂ) * r) = 1 := by simp [qPow]
  have hq' : qPow r (-(((0 : ℤ) : ℂ) * r)) = 1 := by simp [qPow]
  let φ : ℂ ≃ₗ[ℂ] oneDim r 0 := (LinearEquiv.funUnique (Fin 1) ℂ ℂ).symm
  refine nonempty_iso_tensorObj_of_linearEquiv Δ (LinearEquiv.refl ℂ M) φ 1 (((0 : ℤ) : ℂ) * r)
    ?_ ?_ ?_ ?_ ?_ (fun v => ?_) (fun v => ?_) (fun v => ?_) (fun v => ?_) fun v => ?_
  · rw [oneDim, ofHighestWeight_rho_gen, highestWeightAction_E_one]
    rfl
  · rw [oneDim, ofHighestWeight_rho_gen, highestWeightAction_F_one]
    rfl
  · rw [oneDim, ofHighestWeight_rho_gen, highestWeightAction_K_one, hq]
    rfl
  · rw [oneDim, ofHighestWeight_rho_gen, highestWeightAction_Kinv_one, hq']
    rfl
  · rw [oneDim, ofHighestWeight_rho_gen, highestWeightAction_H_one]
    rfl
  · rw [one_smul]
    rfl
  · rfl
  · rw [one_smul]
    rfl
  · rw [one_smul]
    rfl
  · rw [Int.cast_zero, zero_mul, zero_smul, add_zero]
    rfl

/-- The one-dimensional module `C^H_0` is a left unit for the tensor product of weight modules:
`v ↦ 1 ⊗ v` is an isomorphism `M ≅ C^H_0 ⊗ M`, for every Hopf structure. -/
theorem nonempty_iso_oneDim_zero_tensorObj (r : ℕ) [r.AtLeastTwo]
    (Δ : Restricted.HopfStructure ℂ (qRootUnit r) r) (M : WeightModule.{0} r) :
    Nonempty (M ≅ tensorObj Δ (oneDim r 0) M) := by
  have hq : qPow r (((0 : ℤ) : ℂ) * r) = 1 := by simp [qPow]
  have hq' : qPow r (-(((0 : ℤ) : ℂ) * r)) = 1 := by simp [qPow]
  have hE : (oneDim r 0).ρ (Restricted.gen .E) = 0 := by
    rw [oneDim, ofHighestWeight_rho_gen, highestWeightAction_E_one]
    rfl
  have hF : (oneDim r 0).ρ (Restricted.gen .F) = 0 := by
    rw [oneDim, ofHighestWeight_rho_gen, highestWeightAction_F_one]
    rfl
  have hK : (oneDim r 0).ρ (Restricted.gen .K) = 1 := by
    rw [oneDim, ofHighestWeight_rho_gen, highestWeightAction_K_one, hq, one_smul]
    rfl
  have hKinv : (oneDim r 0).ρ (Restricted.gen .Kinv) = 1 := by
    rw [oneDim, ofHighestWeight_rho_gen, highestWeightAction_Kinv_one, hq', one_smul]
    rfl
  have hH : (oneDim r 0).ρ (Restricted.gen .H) = 0 := by
    rw [oneDim, ofHighestWeight_rho_gen, highestWeightAction_H_one]
    show (((0 : ℤ) : ℂ) * r) • (1 : Module.End ℂ (Fin 1 → ℂ)) = 0
    rw [Int.cast_zero, zero_mul, zero_smul]
  let φ : ℂ ≃ₗ[ℂ] oneDim r 0 := (LinearEquiv.funUnique (Fin 1) ℂ ℂ).symm
  let e : M ≃ₗ[ℂ] tensorObj Δ (oneDim r 0) M :=
    (TensorProduct.lid ℂ M).symm ≪≫ₗ TensorProduct.congr φ (LinearEquiv.refl ℂ M)
  have he : ∀ v : M, e v = φ 1 ⊗ₜ[ℂ] v := fun v => rfl
  refine ⟨isoOfLinearEquiv e fun g => LinearMap.ext fun v => ?_⟩
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, he, he]
  cases g with
  | E =>
    rw [tensorObj_rho_E_tmul, hE, LinearMap.zero_apply, zero_tmul, add_zero]
  | F =>
    rw [tensorObj_rho_F_tmul, hF, hKinv, LinearMap.zero_apply, zero_tmul, add_zero,
      Module.End.one_apply]
  | K =>
    rw [tensorObj_rho_K_tmul, hK, Module.End.one_apply]
  | Kinv =>
    rw [tensorObj_rho_Kinv_tmul, hKinv, Module.End.one_apply]
  | H =>
    rw [tensorObj_rho_H_tmul, hH, LinearMap.zero_apply, zero_tmul, zero_add]

end WeightModule

end QuantumSl2
