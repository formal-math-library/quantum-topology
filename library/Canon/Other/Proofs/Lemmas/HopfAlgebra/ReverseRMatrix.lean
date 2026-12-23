import Canon.Other.Proofs.HopfAlgebra.Quasitriangular.Reverse
import Canon.Other.Proofs.Lemmas.HopfAlgebra.Quasitriangular

/-!
# The reverse quasitriangular structure

For a universal R-matrix `R` the element `R₂₁⁻¹` is again one, and its Drinfeld element is the
antipode of the inverse of that of `R`.
-/

open scoped TensorProduct
open Coalgebra HopfAlgebra

namespace Canon

variable {k H : Type*} [CommRing k] [Ring H] [HopfAlgebra k H] {R : H ⊗[k] H}

namespace IsUniversalRMatrix

variable (hR : IsUniversalRMatrix R)

lemma inv_eq_antipode_rTensor :
    ((hR.isUnit.unit⁻¹ : (H ⊗[k] H)ˣ) : H ⊗[k] H) = (antipode k).rTensor H R :=
  Units.inv_eq_of_mul_eq_one_left hR.antipode_rTensor_mul

/-- `(a, b, c) ↦ (b, c, a)` on `H ⊗ (H ⊗ H)`. -/
noncomputable def rotateLeft : H ⊗[k] (H ⊗[k] H) →ₐ[k] H ⊗[k] (H ⊗[k] H) :=
  (Algebra.TensorProduct.assoc k k k H H H).toAlgHom.comp
    (Algebra.TensorProduct.comm k H (H ⊗[k] H)).toAlgHom

/-- `(a, b, c) ↦ (c, a, b)` on `H ⊗ (H ⊗ H)`. -/
noncomputable def rotateRight : H ⊗[k] (H ⊗[k] H) →ₐ[k] H ⊗[k] (H ⊗[k] H) :=
  (Algebra.TensorProduct.comm k (H ⊗[k] H) H).toAlgHom.comp
    (Algebra.TensorProduct.assoc k k k H H H).symm.toAlgHom

lemma rotateLeft_leg (z : H ⊗[k] H) :
    rotateLeft (tensorLeg12 k z) = tensorLeg13 k (tensorFlip k z) ∧
    rotateLeft (tensorLeg13 k z) = tensorLeg23 k (tensorFlip k z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => constructor <;> simp [rotateLeft, tensorLeg12, tensorLeg13, tensorLeg23, tensorFlip]
  | add x y hx hy => simp [map_add, hx.1, hx.2, hy.1, hy.2]

lemma rotateRight_leg (z : H ⊗[k] H) :
    rotateRight (tensorLeg23 k z) = tensorLeg13 k (tensorFlip k z) ∧
    rotateRight (tensorLeg13 k z) = tensorLeg12 k (tensorFlip k z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    constructor <;> simp [rotateRight, tensorLeg12, tensorLeg13, tensorLeg23, tensorFlip]
  | add x y hx hy => simp [map_add, hx.1, hx.2, hy.1, hy.2]

/-- `R₂₁⁻¹` is a universal R-matrix. -/
theorem reverse : IsUniversalRMatrix hR.reverseElement := by
  set q : (H ⊗[k] H)ˣ := hR.isUnit.unit with hq
  have hqR : (q : H ⊗[k] H) = R := hR.isUnit.unit_spec
  refine ⟨(Units.map (tensorFlip k).toMonoidHom q⁻¹).isUnit, fun x => ?_, ?_, ?_⟩
  · have h : ((q⁻¹ : (H ⊗[k] H)ˣ) : H ⊗[k] H) * tensorFlip k (comul x) =
        comul x * ((q⁻¹ : (H ⊗[k] H)ˣ) : H ⊗[k] H) := by
      rw [Units.inv_mul_eq_iff_eq_mul, ← mul_assoc, Units.eq_mul_inv_iff_mul_eq, hqR]
      exact hR.flip_comul_mul x
    have h' := congrArg (tensorFlip k) h
    simp only [map_mul] at h'
    have hh : tensorFlip k (tensorFlip k (comul (R := k) x)) = comul x :=
      TensorProduct.comm_comm _ _ _ _
    rw [hh] at h'
    exact h'.symm
  · let F : H ⊗[k] H →ₐ[k] H ⊗[k] (H ⊗[k] H) :=
      Algebra.TensorProduct.map (AlgHom.id k H) (Bialgebra.comulAlgHom k H)
    have hF : ∀ z, F z = (comul (R := k) (A := H)).lTensor H z := fun z => by
      induction z using TensorProduct.induction_on with
      | zero => simp
      | tmul a b => rfl
      | add x y hx hy => simp [hx, hy]
    have hu : Units.map F.toMonoidHom q =
        Units.map (tensorLeg13 k).toMonoidHom q * Units.map (tensorLeg12 k).toMonoidHom q :=
      Units.ext (by simp [hF, hqR, hR.comul_lTensor])
    have h := congrArg (fun u : (H ⊗[k] (H ⊗[k] H))ˣ => rotateLeft (k := k) (H := H)
      ((u⁻¹ : _ˣ) : _)) hu
    simp only [mul_inv_rev, ← map_inv, Units.val_mul, map_mul] at h
    change rotateLeft (F ↑q⁻¹) =
      rotateLeft (tensorLeg12 k ↑q⁻¹) * rotateLeft (tensorLeg13 k ↑q⁻¹) at h
    rw [(rotateLeft_leg _).1, (rotateLeft_leg _).2, hF] at h
    refine Eq.trans ?_ h
    rw [reverseElement]
    induction ((hR.isUnit.unit⁻¹ : (H ⊗[k] H)ˣ) : H ⊗[k] H) using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      simp [rotateLeft, tensorFlip]
      rfl
    | add x y hx hy => simp [hx, hy]
  · let F : H ⊗[k] H →ₐ[k] H ⊗[k] (H ⊗[k] H) :=
      (Algebra.TensorProduct.assoc k k k H H H).toAlgHom.comp
        (Algebra.TensorProduct.map (Bialgebra.comulAlgHom k H) (AlgHom.id k H))
    have hF : ∀ z, F z =
        TensorProduct.assoc k H H H ((comul (R := k) (A := H)).rTensor H z) := fun z => by
      induction z using TensorProduct.induction_on with
      | zero => simp
      | tmul a b => rfl
      | add x y hx hy => simp [hx, hy]
    have hu : Units.map F.toMonoidHom q =
        Units.map (tensorLeg13 k).toMonoidHom q * Units.map (tensorLeg23 k).toMonoidHom q :=
      Units.ext (by simp [hF, hqR, hR.comul_rTensor])
    have h := congrArg (fun u : (H ⊗[k] (H ⊗[k] H))ˣ => rotateRight (k := k) (H := H)
      ((u⁻¹ : _ˣ) : _)) hu
    simp only [mul_inv_rev, ← map_inv, Units.val_mul, map_mul] at h
    change rotateRight (F ↑q⁻¹) =
      rotateRight (tensorLeg23 k ↑q⁻¹) * rotateRight (tensorLeg13 k ↑q⁻¹) at h
    rw [(rotateRight_leg _).1, (rotateRight_leg _).2, hF] at h
    refine Eq.trans ?_ h
    rw [reverseElement]
    induction ((hR.isUnit.unit⁻¹ : (H ⊗[k] H)ˣ) : H ⊗[k] H) using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      simp only [tensorFlip, Algebra.TensorProduct.comm_tmul, LinearMap.lTensor_tmul,
        LinearMap.rTensor_tmul]
      generalize comul (R := k) a = w
      induction w using TensorProduct.induction_on with
      | zero => simp
      | tmul c d => simp [rotateRight]
      | add x y hx hy => simp [TensorProduct.add_tmul, TensorProduct.tmul_add, hx, hy]
    | add x y hx hy => simp [hx, hy]

/-- The Drinfeld element of `R₂₁⁻¹` is the antipode of the inverse of the one of `R`. -/
theorem drinfeldElement_reverse :
    drinfeldElement hR.reverseElement * antipode k (drinfeldElement R) = 1 := by
  obtain ⟨s, hs⟩ := exists_sum_tmul R
  set u := drinfeldElement R with hu'
  set w := ∑ i ∈ s, i.2 * antipode k (antipode k i.1) with hw
  have hu : u = ∑ i ∈ s, antipode k i.2 * i.1 := by rw [hu', hs, drinfeldElement_sum]
  have huw : u * w = 1 := by
    have hwu : w * u = 1 := by
      let f : H ⊗[k] (H ⊗[k] H) →ₗ[k] H :=
        LinearMap.mul' k H ∘ₗ (TensorProduct.comm k H H).toLinearMap ∘ₗ
          (LinearMap.mul' k H ∘ₗ (antipode k).lTensor H).lTensor H
      have h := congrArg f (hR.sum_tmul_comul hs)
      simp [f, map_sum, ← Algebra.smul_def] at h
      rw [hR.sum_counit_smul_fst hs] at h
      calc w * u = ∑ i ∈ s, i.2 * u * i.1 := by
            simp [hw, Finset.sum_mul, mul_assoc, hu', ← hR.drinfeldElement_mul]
        _ = ∑ i ∈ s, ∑ j ∈ s, i.2 * antipode k j.2 * (j.1 * i.1) := by
            simp [hu, Finset.sum_mul, Finset.mul_sum, mul_assoc]
        _ = 1 := by rw [Finset.sum_comm]; exact h.symm
    obtain ⟨c, hc⟩ := hR.isUnit_drinfeldElement
    rw [← hu'] at hc
    rw [← hc] at hwu ⊢
    rw [Units.mul_eq_one_iff_eq_inv] at hwu
    rw [hwu, Units.mul_inv]
  let T : H ⊗[k] H →ₗ[k] H := LinearMap.mul' k H ∘ₗ (antipode k ∘ₗ antipode k).rTensor H
  have hu1 : drinfeldElement hR.reverseElement = T R := by
    rw [reverseElement, hR.inv_eq_antipode_rTensor]
    simp [hs, drinfeldElement, tensorFlip, T, map_sum]
  have hu2 : T R = antipode k w := by
    rw [← hR.map_antipode_antipode, hs, hw]
    simp [T, map_sum, antipode_mul_antidistrib]
  rw [hu1, hu2, ← antipode_mul_antidistrib, huw, antipode_one]

end IsUniversalRMatrix

end Canon
