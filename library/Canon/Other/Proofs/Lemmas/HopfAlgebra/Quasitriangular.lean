import Canon.Other.Proofs.HopfAlgebra.Quasitriangular
import Mathlib.RingTheory.HopfAlgebra.Convolution
import Mathlib.RingTheory.HopfAlgebra.TensorProduct

/-!
# Properties of universal R-matrices and of the Drinfeld element

Drinfeld's formulas: the counit legs of `R`, `R⁻¹ = (S ⊗ id) R`, `(S ⊗ S) R = R`, invertibility
of `u`, `S² x u = u x` and `Δ u (R₂₁ R) = u ⊗ u`.
-/

open scoped TensorProduct
open Coalgebra HopfAlgebra

namespace Canon

variable {k H : Type*} [CommRing k] [Ring H] [HopfAlgebra k H]

lemma exists_sum_tmul (R : H ⊗[k] H) :
    ∃ (s : Finset (H × H)), R = ∑ i ∈ s, i.1 ⊗ₜ[k] i.2 :=
  TensorProduct.exists_finset R

lemma drinfeldElement_sum (s : Finset (H × H)) :
    drinfeldElement (∑ i ∈ s, i.1 ⊗ₜ[k] i.2) = ∑ i ∈ s, antipode k i.2 * i.1 := by
  simp [drinfeldElement, map_sum]

/-- The antipode is an anti-morphism of coalgebras. -/
lemma comul_antipode (x : H) :
    comul (antipode k x) =
      tensorFlip k (TensorProduct.map (antipode k) (antipode k) (comul x)) := by
  let G : H →ₗ[k] H ⊗[k] H :=
    (TensorProduct.comm k H H).toLinearMap ∘ₗ TensorProduct.map (antipode k) (antipode k) ∘ₗ comul
  suffices h : WithConv.toConv G * WithConv.toConv (comul (R := k) (A := H)) = 1 from
    (LinearMap.congr_fun
      (congrArg WithConv.ofConv (left_inv_eq_right_inv h LinearMap.comul_right_inv)) x).symm
  ext y
  have hK : ∀ z : H, ∑ m ∈ (ℛ k z).index,
      (antipode k ((ℛ k z).left m) ⊗ₜ[k] (1 : H)) * comul ((ℛ k z).right m) = 1 ⊗ₜ[k] z := by
    intro z
    let f : H ⊗[k] (H ⊗[k] H) →ₗ[k] H ⊗[k] H :=
      (LinearMap.mul' k H ∘ₗ (antipode k).rTensor H).rTensor H ∘ₗ
        (TensorProduct.assoc k H H H).symm.toLinearMap
    have h := congrArg f (Coalgebra.sum_tmul_tmul_eq (ℛ k z) (fun i => ℛ k ((ℛ k z).left i))
      (fun i => ℛ k ((ℛ k z).right i)))
    simp only [map_sum, f, LinearMap.comp_apply, LinearEquiv.coe_coe,
      TensorProduct.assoc_symm_tmul, LinearMap.rTensor_tmul, LinearMap.mul'_apply,
      ← TensorProduct.sum_tmul, sum_antipode_mul_eq_smul] at h
    simp only [TensorProduct.smul_tmul, ← TensorProduct.tmul_sum, sum_counit_smul] at h
    rw [h]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← (ℛ k ((ℛ k z).right m)).eq, Finset.mul_sum]
    simp
  let F : H ⊗[k] (H ⊗[k] H) →ₗ[k] H ⊗[k] H :=
    LinearMap.mul' k (H ⊗[k] H) ∘ₗ
      TensorProduct.map ((TensorProduct.comm k H H).toLinearMap ∘ₗ
        TensorProduct.map (antipode k) (antipode k)) comul ∘ₗ
      (TensorProduct.assoc k H H H).symm.toLinearMap
  have h := congrArg F (Coalgebra.sum_tmul_tmul_eq (ℛ k y) (fun i => ℛ k ((ℛ k y).left i))
    (fun i => ℛ k ((ℛ k y).right i)))
  simp only [map_sum, F, LinearMap.comp_apply, LinearEquiv.coe_coe,
    TensorProduct.assoc_symm_tmul, TensorProduct.map_tmul, TensorProduct.comm_tmul,
    LinearMap.mul'_apply] at h
  rw [(ℛ k y).convMul_apply, LinearMap.convOne_apply]
  calc _ = ∑ i ∈ (ℛ k y).index, ∑ j ∈ (ℛ k ((ℛ k y).left i)).index,
        (antipode k ((ℛ k ((ℛ k y).left i)).right j) ⊗ₜ[k]
          antipode k ((ℛ k ((ℛ k y).left i)).left j)) * comul ((ℛ k y).right i) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [G, LinearMap.comp_apply, LinearEquiv.coe_coe]
        rw [← (ℛ k ((ℛ k y).left i)).eq]
        simp [Finset.sum_mul]
    _ = ∑ i ∈ (ℛ k y).index, (1 : H) ⊗ₜ[k]
          (antipode k ((ℛ k y).left i) * (ℛ k y).right i) := by
        rw [h]
        refine Finset.sum_congr rfl fun i _ => ?_
        have e : (1 : H) ⊗ₜ[k] (antipode k ((ℛ k y).left i) * (ℛ k y).right i) =
            ((1 : H) ⊗ₜ[k] antipode k ((ℛ k y).left i)) * ((1 : H) ⊗ₜ[k] (ℛ k y).right i) := by
          simp
        rw [e, ← hK ((ℛ k y).right i), Finset.mul_sum]
        simp [← mul_assoc]
    _ = algebraMap k (H ⊗[k] H) (counit y) := by
        rw [← TensorProduct.tmul_sum, sum_antipode_mul_eq_smul, Algebra.algebraMap_eq_smul_one,
          Algebra.TensorProduct.one_def, TensorProduct.tmul_smul]

namespace IsUniversalRMatrix

variable {R : H ⊗[k] H}

/-- The hexagon relations written with a decomposition of `R`. -/
lemma sum_comul_tmul (hR : IsUniversalRMatrix R) {s : Finset (H × H)}
    (hs : R = ∑ i ∈ s, i.1 ⊗ₜ[k] i.2) :
    ∑ i ∈ s, comul (R := k) i.1 ⊗ₜ[k] i.2 =
      ∑ i ∈ s, ∑ j ∈ s, (i.1 ⊗ₜ[k] j.1) ⊗ₜ[k] (i.2 * j.2) := by
  have h := congrArg (TensorProduct.assoc k H H H).symm hR.comul_rTensor
  rw [LinearEquiv.symm_apply_apply] at h
  simp only [hs, map_sum, LinearMap.rTensor_tmul, tensorLeg13, tensorLeg23,
    Finset.sum_mul, Finset.mul_sum, Algebra.TensorProduct.map_tmul, AlgHom.coe_id, id_eq,
    Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
    one_mul, TensorProduct.assoc_symm_tmul] at h
  rw [h, Finset.sum_comm]

lemma sum_tmul_comul (hR : IsUniversalRMatrix R) {s : Finset (H × H)}
    (hs : R = ∑ i ∈ s, i.1 ⊗ₜ[k] i.2) :
    ∑ i ∈ s, i.1 ⊗ₜ[k] comul (R := k) i.2 =
      ∑ i ∈ s, ∑ j ∈ s, (i.1 * j.1) ⊗ₜ[k] (j.2 ⊗ₜ[k] i.2) := by
  have h := hR.comul_lTensor
  simp only [hs, map_sum, LinearMap.lTensor_tmul, tensorLeg13, tensorLeg12,
    Finset.sum_mul, Finset.mul_sum, Algebra.TensorProduct.map_tmul, AlgHom.coe_id, id_eq,
    Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.includeLeft_apply,
    Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul] at h
  rw [h, Finset.sum_comm]

/-- The counit on the second leg gives `1`. -/
lemma sum_counit_smul_fst (hR : IsUniversalRMatrix R) {s : Finset (H × H)}
    (hs : R = ∑ i ∈ s, i.1 ⊗ₜ[k] i.2) :
    ∑ i ∈ s, counit (R := k) i.2 • i.1 = 1 := by
  set e := ∑ i ∈ s, counit (R := k) i.2 • i.1 with he
  let f : H ⊗[k] H →ₗ[k] H :=
    (TensorProduct.lid k H).toLinearMap ∘ₗ (counit (R := k) (A := H)).rTensor H
  have hf : ∀ x : H, f (comul x) = x := fun x => by simp [f]
  have h := congrArg (f.lTensor H) (hR.sum_tmul_comul hs)
  simp only [map_sum, LinearMap.lTensor_tmul, hf] at h
  have h' : R * (e ⊗ₜ[k] (1 : H)) = R * 1 := by
    rw [mul_one]
    conv_rhs => rw [hs, h]
    rw [hs, he, TensorProduct.sum_tmul, Finset.sum_mul]
    simp [Finset.mul_sum, f, TensorProduct.smul_tmul', TensorProduct.tmul_smul]
  have := congrArg (fun z => TensorProduct.rid k H ((counit (R := k) (A := H)).lTensor H z))
    (hR.isUnit.mul_left_cancel h')
  simpa [Algebra.TensorProduct.one_def] using this

/-- The counit on the first leg gives `1`. -/
lemma sum_counit_smul_snd (hR : IsUniversalRMatrix R) {s : Finset (H × H)}
    (hs : R = ∑ i ∈ s, i.1 ⊗ₜ[k] i.2) :
    ∑ i ∈ s, counit (R := k) i.1 • i.2 = 1 := by
  set e := ∑ i ∈ s, counit (R := k) i.1 • i.2 with he
  let f : H ⊗[k] H →ₗ[k] H :=
    (TensorProduct.rid k H).toLinearMap ∘ₗ (counit (R := k) (A := H)).lTensor H
  have hf : ∀ x : H, f (comul x) = x := fun x => by simp [f]
  have h := congrArg (f.rTensor H) (hR.sum_comul_tmul hs)
  simp only [map_sum, LinearMap.rTensor_tmul, hf] at h
  have h' : R * ((1 : H) ⊗ₜ[k] e) = R * 1 := by
    rw [mul_one]
    conv_rhs => rw [hs, h]
    rw [hs, he, TensorProduct.tmul_sum, Finset.sum_mul]
    simp [Finset.mul_sum, f, TensorProduct.smul_tmul', TensorProduct.tmul_smul]
  have := congrArg (fun z => TensorProduct.lid k H ((counit (R := k) (A := H)).rTensor H z))
    (hR.isUnit.mul_left_cancel h')
  simpa [Algebra.TensorProduct.one_def] using this

/-- `(S ⊗ id) R` is a left inverse of `R`. -/
lemma antipode_rTensor_mul (hR : IsUniversalRMatrix R) :
    (antipode k).rTensor H R * R = 1 := by
  obtain ⟨s, hs⟩ := exists_sum_tmul R
  let f : H ⊗[k] H →ₗ[k] H := LinearMap.mul' k H ∘ₗ (antipode k).rTensor H
  have hf : ∀ x : H, f (comul x) = algebraMap k H (counit x) := fun x => by simp [f]
  have h := congrArg (f.rTensor H) (hR.sum_comul_tmul hs)
  simp only [map_sum, LinearMap.rTensor_tmul, hf] at h
  calc (antipode k).rTensor H R * R
      = ∑ i ∈ s, ∑ j ∈ s, f (i.1 ⊗ₜ[k] j.1) ⊗ₜ[k] (i.2 * j.2) := by
        rw [hs]; simp [f, Finset.sum_mul, Finset.mul_sum]; exact Finset.sum_comm
    _ = ∑ i ∈ s, algebraMap k H (counit i.1) ⊗ₜ[k] i.2 := h.symm
    _ = (1 : H) ⊗ₜ[k] ∑ i ∈ s, counit (R := k) i.1 • i.2 := by
        simp [TensorProduct.tmul_sum, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
    _ = 1 := by rw [hR.sum_counit_smul_snd hs, Algebra.TensorProduct.one_def]

/-- `(S ⊗ id) R` is also a right inverse of `R`. -/
lemma mul_antipode_rTensor (hR : IsUniversalRMatrix R) :
    R * (antipode k).rTensor H R = 1 := by
  obtain ⟨r, hr⟩ := hR.isUnit
  have h := hR.antipode_rTensor_mul
  rw [← hr] at h ⊢
  rw [Units.mul_eq_one_iff_eq_inv] at h
  rw [h, Units.mul_inv]

/-- `(S ⊗ S) R = R`. -/
lemma map_antipode_antipode (hR : IsUniversalRMatrix R) :
    TensorProduct.map (antipode k) (antipode k) R = R := by
  obtain ⟨s, hs⟩ := exists_sum_tmul R
  let f : H ⊗[k] H →ₗ[k] H := LinearMap.mul' k H ∘ₗ (antipode k).rTensor H
  have hf : ∀ x : H, f (comul x) = algebraMap k H (counit x) := fun x => by simp [f]
  have h := congrArg (TensorProduct.map (antipode k) f) (hR.sum_tmul_comul hs)
  simp only [map_sum, TensorProduct.map_tmul, hf] at h
  have h1 : TensorProduct.map (antipode k) (antipode k) R * (antipode k).rTensor H R = 1 :=
    calc _ = ∑ j ∈ s, ∑ i ∈ s, antipode k (i.1 * j.1) ⊗ₜ[k] f (j.2 ⊗ₜ[k] i.2) := by
          rw [hs]; simp [f, Finset.sum_mul, Finset.mul_sum, antipode_mul_antidistrib]
          exact Finset.sum_comm
      _ = ∑ i ∈ s, antipode k i.1 ⊗ₜ[k] algebraMap k H (counit i.2) := by
          rw [h, Finset.sum_comm]
      _ = antipode k (∑ i ∈ s, counit (R := k) i.2 • i.1) ⊗ₜ[k] (1 : H) := by
          simp [TensorProduct.sum_tmul, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
      _ = 1 := by rw [hR.sum_counit_smul_fst hs, antipode_one, Algebra.TensorProduct.one_def]
  exact left_inv_eq_right_inv h1 hR.antipode_rTensor_mul

/-- `∑ aᵢ aⱼ ⊗ S(bⱼ) bᵢ = 1`. -/
lemma sum_mul_tmul_antipode_mul (hR : IsUniversalRMatrix R) {s : Finset (H × H)}
    (hs : R = ∑ i ∈ s, i.1 ⊗ₜ[k] i.2) :
    ∑ i ∈ s, ∑ j ∈ s, (i.1 * j.1) ⊗ₜ[k] (antipode k j.2 * i.2) = 1 := by
  let f : H ⊗[k] H →ₗ[k] H := LinearMap.mul' k H ∘ₗ (antipode k).rTensor H
  have hf : ∀ x : H, f (comul x) = counit (R := k) x • 1 := fun x => by
    simp [f, Algebra.algebraMap_eq_smul_one]
  have h := congrArg (f.lTensor H) (hR.sum_tmul_comul hs)
  simp only [map_sum, LinearMap.lTensor_tmul, hf] at h
  calc _ = ∑ i ∈ s, ∑ j ∈ s, (i.1 * j.1) ⊗ₜ[k] f (j.2 ⊗ₜ[k] i.2) := by simp [f]
    _ = ∑ i ∈ s, i.1 ⊗ₜ[k] (counit (R := k) i.2 • (1 : H)) := h.symm
    _ = (∑ i ∈ s, counit (R := k) i.2 • i.1) ⊗ₜ[k] (1 : H) := by
        simp [TensorProduct.sum_tmul, TensorProduct.smul_tmul]
    _ = 1 := by rw [hR.sum_counit_smul_fst hs, Algebra.TensorProduct.one_def]

/-- The auxiliary cancellation `∑ aᵢ aⱼ ⊗ S(S(bⱼ) bᵢ) = 1`. -/
lemma sum_mul_tmul_antipode (hR : IsUniversalRMatrix R) {s : Finset (H × H)}
    (hs : R = ∑ i ∈ s, i.1 ⊗ₜ[k] i.2) :
    ∑ i ∈ s, ∑ j ∈ s, (i.1 * j.1) ⊗ₜ[k] antipode k (antipode k j.2 * i.2) = 1 := by
  simpa [map_sum, Algebra.TensorProduct.one_def] using
    congrArg ((antipode k).lTensor H) (hR.sum_mul_tmul_antipode_mul hs)

/-- The square of the antipode is implemented by the Drinfeld element. -/
theorem drinfeldElement_mul (hR : IsUniversalRMatrix R) (x : H) :
    drinfeldElement R * x = antipode k (antipode k x) * drinfeldElement R := by
  obtain ⟨s, hs⟩ := exists_sum_tmul R
  set u := drinfeldElement R with hu'
  have hu : u = ∑ i ∈ s, antipode k i.2 * i.1 := by rw [hu', hs, drinfeldElement_sum]
  let T : H ⊗[k] H →ₗ[k] H :=
    LinearMap.mul' k H ∘ₗ (LinearMap.mulRight k u ∘ₗ antipode k).rTensor H ∘ₗ
      (TensorProduct.comm k H H).toLinearMap
  have hT : ∀ y : H, T (comul y) = counit (R := k) y • u := fun y => by
    let T₀ : H ⊗[k] H →ₗ[k] H :=
      LinearMap.mul' k H ∘ₗ (antipode k).rTensor H ∘ₗ (TensorProduct.comm k H H).toLinearMap
    have h := congrArg T₀ (hR.flip_comul_mul y)
    rw [← (ℛ k y).eq, hs] at h
    simp [T₀, map_sum, tensorFlip, Finset.sum_mul, Finset.mul_sum, antipode_mul_antidistrib,
      mul_assoc] at h
    rw [← (ℛ k y).eq]
    simp only [T, map_sum, LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.comm_tmul,
      LinearMap.rTensor_tmul, LinearMap.mul'_apply, LinearMap.mulRight_apply, hu,
      Finset.smul_sum, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    rw [← h]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [← mul_assoc, ← Finset.sum_mul]
    simp only [mul_assoc (antipode k i.2), ← Finset.mul_sum, sum_antipode_mul_eq_smul]
    simp
  let F : H ⊗[k] (H ⊗[k] H) →ₗ[k] H :=
    LinearMap.mul' k H ∘ₗ
      (antipode k ∘ₗ antipode k).rTensor H ∘ₗ (TensorProduct.comm k H H).toLinearMap ∘ₗ
      T.rTensor H ∘ₗ (TensorProduct.assoc k H H H).symm.toLinearMap
  have h := congrArg F (Coalgebra.sum_tmul_tmul_eq (ℛ k x) (fun i => ℛ k ((ℛ k x).left i))
    (fun i => ℛ k ((ℛ k x).right i)))
  simp only [map_sum, F, LinearMap.comp_apply, LinearEquiv.coe_coe,
    TensorProduct.assoc_symm_tmul, LinearMap.rTensor_tmul, TensorProduct.comm_tmul,
    LinearMap.mul'_apply] at h
  symm
  calc antipode k (antipode k x) * u
      = ∑ i ∈ (ℛ k x).index, antipode k (antipode k ((ℛ k x).right i)) *
          T (comul ((ℛ k x).left i)) := by
        conv_lhs => rw [← sum_counit_smul (ℛ k x)]
        simp [hT, Finset.sum_mul]
    _ = ∑ i ∈ (ℛ k x).index, ∑ m ∈ (ℛ k ((ℛ k x).right i)).index,
          antipode k (antipode k ((ℛ k ((ℛ k x).right i)).right m)) *
            (antipode k ((ℛ k ((ℛ k x).right i)).left m) * u * (ℛ k x).left i) := by
        simp only [T, LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.comm_tmul,
          LinearMap.rTensor_tmul, LinearMap.mul'_apply, LinearMap.mulRight_apply] at h
        rw [← h]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← (ℛ k ((ℛ k x).left i)).eq]
        simp [T, Finset.mul_sum]
    _ = ∑ i ∈ (ℛ k x).index, u * (counit (R := k) ((ℛ k x).right i) • (ℛ k x).left i) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [← mul_assoc, ← Finset.sum_mul, ← antipode_mul_antidistrib, ← map_sum,
          sum_mul_antipode_eq_smul]
        simp
    _ = u * x := by
        rw [← Finset.mul_sum]
        congr 1
        have e := congrArg (TensorProduct.rid k H) (sum_tmul_counit_eq (ℛ k x))
        simp only [map_sum, TensorProduct.rid_tmul, one_smul] at e
        exact e

/-- The Drinfeld element is invertible. -/
theorem isUnit_drinfeldElement (hR : IsUniversalRMatrix R) : IsUnit (drinfeldElement R) := by
  obtain ⟨s, hs⟩ := exists_sum_tmul R
  set u := drinfeldElement R with hu'
  set w := ∑ i ∈ s, i.2 * antipode k (antipode k i.1) with hw
  have hu : u = ∑ i ∈ s, antipode k i.2 * i.1 := by rw [hu', hs, drinfeldElement_sum]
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
  have huw : u * w = 1 := by
    let F : H ⊗[k] H →ₗ[k] H :=
      LinearMap.mul' k H ∘ₗ (LinearMap.mulRight k u).rTensor H ∘ₗ
        TensorProduct.map (antipode k) (antipode k) ∘ₗ (TensorProduct.comm k H H).toLinearMap
    let T : H ⊗[k] H →ₗ[k] H :=
      LinearMap.mul' k H ∘ₗ (antipode k).rTensor H ∘ₗ (TensorProduct.comm k H H).toLinearMap
    calc u * w = ∑ i ∈ s, antipode k (antipode k i.2) * u * antipode k (antipode k i.1) := by
          rw [hw, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← mul_assoc, hu', hR.drinfeldElement_mul]
      _ = F (TensorProduct.map (antipode k) (antipode k) R) := by simp [hs, F]
      _ = ∑ i ∈ s, antipode k i.2 * u * antipode k i.1 := by
          rw [hR.map_antipode_antipode, hs]; simp [F]
      _ = ∑ i ∈ s, ∑ j ∈ s, antipode k i.2 * (antipode k j.2 * j.1) * antipode k i.1 := by
          simp [hu, Finset.sum_mul, Finset.mul_sum]
      _ = ∑ j ∈ s, ∑ i ∈ s, antipode k (j.2 * i.2) * (j.1 * antipode k i.1) := by
          rw [Finset.sum_comm]; simp [antipode_mul_antidistrib, mul_assoc]
      _ = T (R * (antipode k).rTensor H R) := by
          simp [hs, T, Finset.sum_mul, Finset.mul_sum]
          exact Finset.sum_comm
      _ = 1 := by rw [hR.mul_antipode_rTensor]; simp [T, Algebra.TensorProduct.one_def]
  exact ⟨⟨u, w, huw, hwu⟩, rfl⟩

/-- The antipode of a quasitriangular Hopf algebra is bijective: its square is conjugation by
the Drinfeld element. -/
theorem antipode_bijective (hR : IsUniversalRMatrix R) :
    Function.Bijective (antipode k : H → H) := by
  obtain ⟨u, hu⟩ := hR.isUnit_drinfeldElement
  have h : ∀ x : H, antipode k (antipode k x) = (u : H) * x * ↑u⁻¹ := fun x => by
    rw [hu, hR.drinfeldElement_mul, mul_assoc, ← hu, Units.mul_inv, mul_one]
  refine ⟨fun x y hxy => ?_, fun y => ⟨antipode k ((↑u⁻¹ : H) * y * u), ?_⟩⟩
  · have e : (u : H) * x * ↑u⁻¹ = (u : H) * y * ↑u⁻¹ := by rw [← h, ← h, hxy]
    exact u.isUnit.mul_left_cancel ((u⁻¹).isUnit.mul_right_cancel e)
  · rw [h, ← mul_assoc, ← mul_assoc, Units.mul_inv, one_mul, mul_assoc, Units.mul_inv, mul_one]

/-- The counit of the Drinfeld element is one. -/
theorem counit_drinfeldElement (hR : IsUniversalRMatrix R) :
    counit (R := k) (drinfeldElement R) = 1 := by
  obtain ⟨s, hs⟩ := exists_sum_tmul R
  have h := congrArg (counit (R := k) (A := H)) (hR.sum_counit_smul_fst hs)
  rw [hs, drinfeldElement_sum]
  simpa [map_sum] using h

/-- `Δ(u) (R₂₁ R) = u ⊗ u`. -/
theorem comul_drinfeldElement_mul (hR : IsUniversalRMatrix R) :
    comul (drinfeldElement R) * monodromy R = drinfeldElement R ⊗ₜ[k] drinfeldElement R := by
  obtain ⟨s, hs⟩ := exists_sum_tmul R
  set u := drinfeldElement R with hu'
  have hu : u = ∑ i ∈ s, antipode k i.2 * i.1 := by rw [hu', hs, drinfeldElement_sum]
  set A := ∑ i ∈ s, antipode k i.2 ⊗ₜ[k] i.1 with hA
  set B := ∑ i ∈ s, i.1 ⊗ₜ[k] antipode k i.2 with hB
  have hQ : ∀ x : H, comul x * monodromy R = monodromy R * comul x := by
    intro x
    have h := congrArg (tensorFlip k) (hR.flip_comul_mul x)
    simp only [map_mul] at h
    have hh : tensorFlip k (tensorFlip k (comul (R := k) x)) = comul x :=
      TensorProduct.comm_comm _ _ _ _
    rw [hh] at h
    rw [monodromy, ← mul_assoc, h, mul_assoc, hR.flip_comul_mul, mul_assoc]
  -- the cancellation lemma, in both orders of the legs
  have hcancel : A * ((∑ i ∈ s, antipode k (antipode k i.2) ⊗ₜ[k] i.1)) = 1 := by
    have h := congrArg (tensorFlip k) (hR.sum_mul_tmul_antipode hs)
    simp only [map_sum, map_one, tensorFlip, Algebra.TensorProduct.comm_tmul,
      antipode_mul_antidistrib] at h
    rw [hA, Finset.sum_mul]
    simpa [Finset.mul_sum] using h
  have hcancel' : B * (∑ i ∈ s, i.1 ⊗ₜ[k] antipode k (antipode k i.2)) = 1 := by
    have h := congrArg (tensorFlip k) hcancel
    simpa [hA, hB, map_sum, tensorFlip] using h
  -- Δ u expanded through `(id ⊗ Δ) R`
  have hexp : comul (R := k) u = ∑ j ∈ s, ∑ i ∈ s,
      (antipode k i.2 ⊗ₜ[k] antipode k j.2) * (comul i.1 * comul j.1) := by
    let f : H ⊗[k] (H ⊗[k] H) →ₗ[k] H ⊗[k] H :=
      LinearMap.mul' k (H ⊗[k] H) ∘ₗ (TensorProduct.comm k _ _).toLinearMap ∘ₗ
        TensorProduct.map comul
          ((TensorProduct.comm k H H).toLinearMap ∘ₗ
            TensorProduct.map (antipode k) (antipode k))
    have h := congrArg f (hR.sum_tmul_comul hs)
    simp only [map_sum, f, LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.map_tmul,
      TensorProduct.comm_tmul, LinearMap.mul'_apply, Bialgebra.comul_mul] at h
    rw [hu, map_sum, Finset.sum_comm, ← h]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Bialgebra.comul_mul, comul_antipode]
    rfl
  have hP : ∑ i ∈ s, (antipode k i.2 ⊗ₜ[k] (1 : H)) * comul i.1 = A * (u ⊗ₜ[k] 1) := by
    let f : (H ⊗[k] H) ⊗[k] H →ₗ[k] H ⊗[k] H :=
      LinearMap.mul' k (H ⊗[k] H) ∘ₗ (TensorProduct.comm k _ _).toLinearMap ∘ₗ
        TensorProduct.map LinearMap.id
          ((TensorProduct.mk k H H).flip 1 ∘ₗ antipode k)
    have h := congrArg f (hR.sum_comul_tmul hs)
    simp only [map_sum, f, LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.map_tmul,
      TensorProduct.comm_tmul, LinearMap.mul'_apply, LinearMap.flip_apply,
      TensorProduct.mk_apply, LinearMap.id_coe, id_eq] at h
    rw [h, hA, hu, TensorProduct.sum_tmul, Finset.sum_mul, Finset.sum_comm]
    simp [Finset.mul_sum, antipode_mul_antidistrib, mul_assoc]
  have hP' : ∑ j ∈ s, ((1 : H) ⊗ₜ[k] antipode k j.2) * tensorFlip k (comul j.1) =
      B * (1 ⊗ₜ[k] u) := by
    let f : (H ⊗[k] H) ⊗[k] H →ₗ[k] H ⊗[k] H :=
      LinearMap.mul' k (H ⊗[k] H) ∘ₗ (TensorProduct.comm k _ _).toLinearMap ∘ₗ
        TensorProduct.map (TensorProduct.comm k H H).toLinearMap
          (TensorProduct.mk k H H 1 ∘ₗ antipode k)
    have h := congrArg f (hR.sum_comul_tmul hs)
    simp only [map_sum, f, LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.map_tmul,
      TensorProduct.comm_tmul, LinearMap.mul'_apply, TensorProduct.mk_apply] at h
    refine h.trans ?_
    rw [hB, hu, TensorProduct.tmul_sum, Finset.sum_mul, Finset.sum_comm]
    simp [Finset.mul_sum, antipode_mul_antidistrib, mul_assoc]
  have hleft : (u ⊗ₜ[k] (1 : H)) * tensorFlip k R =
      (∑ i ∈ s, antipode k (antipode k i.2) ⊗ₜ[k] i.1) * (u ⊗ₜ[k] 1) := by
    rw [hs]
    simp [tensorFlip, Finset.mul_sum, Finset.sum_mul, hu', hR.drinfeldElement_mul]
  have hright : ((1 : H) ⊗ₜ[k] u) * R =
      (∑ i ∈ s, i.1 ⊗ₜ[k] antipode k (antipode k i.2)) * (1 ⊗ₜ[k] u) := by
    rw [hs]
    simp [Finset.mul_sum, Finset.sum_mul, hu', hR.drinfeldElement_mul]
  calc comul u * monodromy R
      = ∑ j ∈ s, ((1 : H) ⊗ₜ[k] antipode k j.2) *
          ((∑ i ∈ s, (antipode k i.2 ⊗ₜ[k] (1 : H)) * comul i.1) * monodromy R) *
            comul j.1 := by
        rw [hexp, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [mul_assoc, ← hQ j.1]
        simp only [← mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
    _ = ∑ j ∈ s, ((1 : H) ⊗ₜ[k] antipode k j.2) * ((u ⊗ₜ[k] 1) * R) * comul j.1 := by
        congr! 3
        rw [hP, monodromy, mul_assoc, ← mul_assoc (u ⊗ₜ[k] 1), hleft, ← mul_assoc, ← mul_assoc,
          hcancel, one_mul]
    _ = (u ⊗ₜ[k] 1) * ((∑ j ∈ s, ((1 : H) ⊗ₜ[k] antipode k j.2) *
          tensorFlip k (comul j.1)) * R) := by
        simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc, hR.flip_comul_mul]
        simp only [← mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
    _ = u ⊗ₜ[k] u := by
        rw [hP', mul_assoc, hright, ← mul_assoc B, hcancel', one_mul,
          Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]

end IsUniversalRMatrix

end Canon
