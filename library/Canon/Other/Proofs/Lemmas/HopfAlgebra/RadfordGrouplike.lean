import Canon.Other.Proofs.HopfAlgebra.Factorizable
import Canon.Other.Proofs.Lemmas.HopfAlgebra.Integral
import Canon.Other.Proofs.Lemmas.HopfAlgebra.ReverseRMatrix

/-!
# The distinguished group-like element of a quasitriangular Hopf algebra

For a non-zero left integral `χ` and a universal R-matrix `∑ aᵢ ⊗ bᵢ` with Drinfeld element `u`,
Radford's formula `∑ χ(x') x'' = χ(x) r S(u) u⁻¹` with `r = ∑ α(S bᵢ) aᵢ`, `α` the modular
character. Comparing it with the formula for the reverse R-matrix gives that the monodromy pairs
the modular character trivially.

## Main results

* `Canon.IsUniversalRMatrix.leftHit_integral`: Radford's formula.
* `Canon.IsUniversalRMatrix.drinfeldMap_modularCharacter`: `(α ⊗ id)(R₂₁ R) = 1`.
-/

noncomputable section

open scoped TensorProduct
open Coalgebra HopfAlgebra WithConv

namespace Canon

section Antipode

variable {k H : Type*} [CommRing k] [Ring H] [HopfAlgebra k H] {R : H ⊗[k] H}

variable (k H) in
/-- The square of the antipode, as an algebra endomorphism. -/
def antipodeSq : H →ₐ[k] H :=
  AlgHom.ofLinearMap (antipode k ∘ₗ antipode k) (by simp [antipode_one])
    (fun x y => by simp [antipode_mul_antidistrib])

/-- The square of the antipode applied. -/
lemma antipodeSq_apply (x : H) : antipodeSq k H x = antipode k (antipode k x) := rfl

/-- The square of the antipode fixes the Drinfeld element. -/
lemma IsUniversalRMatrix.antipode_antipode_drinfeldElement (hR : IsUniversalRMatrix R) :
    antipode k (antipode k (drinfeldElement R)) = drinfeldElement R :=
  hR.isUnit_drinfeldElement.mul_left_injective (hR.drinfeldElement_mul _).symm

/-- A linear functional on `H ⊗ H` applied to a decomposition gives the same value after the
antipode is applied to both factors. -/
lemma IsUniversalRMatrix.map_sum_antipode {M : Type*} [AddCommGroup M] [Module k M]
    (hR : IsUniversalRMatrix R) (f : H ⊗[k] H →ₗ[k] M) {s : Finset (H × H)}
    (hs : R = ∑ i ∈ s, i.1 ⊗ₜ[k] i.2) :
    ∑ i ∈ s, f (antipode k i.1 ⊗ₜ antipode k i.2) = ∑ i ∈ s, f (i.1 ⊗ₜ i.2) := by
  rw [← map_sum, ← map_sum, ← hs]
  congr 1
  conv_rhs => rw [← hR.map_antipode_antipode, hs]
  simp

/-- `R` is fixed by the square of the antipode on both factors. -/
lemma IsUniversalRMatrix.map_antipodeSq (hR : IsUniversalRMatrix R) :
    Algebra.TensorProduct.map (antipodeSq k H) (antipodeSq k H) R = R := by
  obtain ⟨s, hs⟩ := exists_sum_tmul R
  conv_lhs => rw [hs]
  simp only [map_sum, Algebra.TensorProduct.map_tmul, antipodeSq_apply]
  conv_rhs =>
    rw [← hR.map_antipode_antipode, ← hR.map_antipode_antipode, hs]
  simp

/-- The element `∑ φ(bᵢ) aᵢ` for `R = ∑ aᵢ ⊗ bᵢ`. -/
def rMatrixHit (φ : H →ₗ[k] k) (R : H ⊗[k] H) : H :=
  TensorProduct.rid k H (φ.lTensor H R)

/-- The right hit on the second factor of a universal R-matrix is a left multiplication on the
first. -/
lemma IsUniversalRMatrix.lTensor_rightHit (hR : IsUniversalRMatrix R) (φ : H →ₗ[k] k) :
    (rightHit φ).lTensor H R = (rMatrixHit φ R ⊗ₜ[k] 1) * R := by
  obtain ⟨s, hs⟩ := exists_sum_tmul R
  let f : H ⊗[k] (H ⊗[k] H) →ₗ[k] H ⊗[k] H :=
    ((TensorProduct.rid k H).toLinearMap ∘ₗ φ.lTensor H).lTensor H
  have h := congrArg f (hR.sum_tmul_comul hs)
  simp only [map_sum, f, LinearMap.lTensor_tmul, LinearMap.comp_apply, LinearEquiv.coe_coe,
    TensorProduct.rid_tmul] at h
  rw [hs, map_sum]
  simp only [LinearMap.lTensor_tmul, rightHit, LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [h]
  simp [rMatrixHit, map_sum, TensorProduct.sum_tmul, Finset.mul_sum, Finset.sum_mul,
    TensorProduct.smul_tmul', TensorProduct.tmul_smul]
  exact Finset.sum_comm

end Antipode

section Field

variable {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
  {R : H ⊗[k] H} {χ : H →ₗ[k] k}

/-- The element `r = ∑ α(S bᵢ) aᵢ` of the modular character `α` of a non-zero left integral. -/
def IsLeftIntegral.modularRElement (hχ : IsLeftIntegral χ) (hne : χ ≠ 0) (R : H ⊗[k] H) : H :=
  rMatrixHit ((hχ.modularCharacter hne).toLinearMap ∘ₗ antipode k) R

/-- Radford's formula: `∑ χ(x') x'' = χ(x) r S(u) u⁻¹`. -/
theorem IsUniversalRMatrix.leftHit_integral (hR : IsUniversalRMatrix R) (hχ : IsLeftIntegral χ)
    (hne : χ ≠ 0) (x : H) :
    leftHit χ x = χ x • (hχ.modularRElement hne R * antipode k (drinfeldElement R) *
      (hR.isUnit_drinfeldElement.unit⁻¹ : Hˣ)) := by
  classical
  obtain ⟨s, hs⟩ := exists_sum_tmul R
  set φ := (hχ.modularCharacter hne).toLinearMap ∘ₗ antipode k with hφ
  set r := hχ.modularRElement hne R with hr
  set u := drinfeldElement R with hu'
  set w : H := ((hR.isUnit_drinfeldElement.unit⁻¹ : Hˣ) : H) with hw'
  have huw : u * w = 1 := hR.isUnit_drinfeldElement.mul_val_inv
  have hwu : w * u = 1 := hR.isUnit_drinfeldElement.val_inv_mul
  let N : H →ₗ[k] H := rightHit φ ∘ₗ antipode k ∘ₗ antipode k
  let S₂ := antipodeSq k H
  let T : H ⊗[k] H →ₐ[k] H ⊗[k] H := Algebra.TensorProduct.map S₂ (AlgHom.id k H)
  have hu : u = ∑ i ∈ s, antipode k i.2 * i.1 := by rw [hu', hs, drinfeldElement_sum]
  have hφS : ∀ z, φ (antipode k (antipode k z)) = φ z := fun z =>
    algHom_antipode_antipode (hχ.modularCharacter hne) (antipode k z)
  have hr2 : antipode k (antipode k r) = r := by
    have e := congrArg (fun z => TensorProduct.rid k H (φ.lTensor H z)) hR.map_antipodeSq
    simp only [hs, map_sum, Algebra.TensorProduct.map_tmul, antipodeSq_apply,
      LinearMap.lTensor_tmul, TensorProduct.rid_tmul, hφS] at e
    rw [hr, IsLeftIntegral.modularRElement, rMatrixHit, ← hφ, hs]
    simpa [map_sum] using e
  -- `(id ⊗ N) R = (r ⊗ 1) (id ⊗ S²) R`
  have hN : ∑ i ∈ s, i.1 ⊗ₜ[k] N i.2 =
      ∑ i ∈ s, (r * i.1) ⊗ₜ[k] antipode k (antipode k i.2) := by
    let e := TensorProduct.congr
      ((LinearEquiv.ofBijective (antipode k (A := H)) hR.antipode_bijective).trans
        (LinearEquiv.ofBijective (antipode k (A := H)) hR.antipode_bijective))
      (LinearEquiv.refl k H)
    apply e.injective
    simp only [e, map_sum, TensorProduct.congr_tmul, LinearEquiv.trans_apply,
      LinearEquiv.ofBijective_apply, LinearEquiv.refl_apply, antipode_mul_antidistrib, hr2]
    have h : (rightHit φ).lTensor H
        (Algebra.TensorProduct.map (antipodeSq k H) (antipodeSq k H) R) = (r ⊗ₜ[k] 1) * R := by
      rw [hR.map_antipodeSq]
      exact hR.lTensor_rightHit φ
    simp only [hs, map_sum, Algebra.TensorProduct.map_tmul, antipodeSq_apply,
      LinearMap.lTensor_tmul, Finset.mul_sum, Algebra.TensorProduct.tmul_mul_tmul, one_mul] at h
    have h' := congrArg (fun z => (r ⊗ₜ[k] (1 : H)) * z) hR.map_antipodeSq
    simp only [hs, map_sum, Algebra.TensorProduct.map_tmul, antipodeSq_apply, Finset.mul_sum,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul] at h'
    rw [h']
    exact h
  have hSw : ∑ i ∈ s, antipode k (antipode k i.1) * i.2 = antipode k w := by
    have hw : w = ∑ i ∈ s, i.2 * antipode k (antipode k i.1) := by
      refine (left_inv_eq_right_inv ?_ huw).symm
      let f : H ⊗[k] (H ⊗[k] H) →ₗ[k] H :=
        LinearMap.mul' k H ∘ₗ (TensorProduct.comm k H H).toLinearMap ∘ₗ
          (LinearMap.mul' k H ∘ₗ (antipode k).lTensor H).lTensor H
      have h := congrArg f (hR.sum_tmul_comul hs)
      simp [f, map_sum, ← Algebra.smul_def] at h
      rw [hR.sum_counit_smul_fst hs] at h
      calc (∑ i ∈ s, i.2 * antipode k (antipode k i.1)) * u = ∑ i ∈ s, i.2 * u * i.1 := by
            simp [Finset.sum_mul, mul_assoc, hu', ← hR.drinfeldElement_mul]
        _ = ∑ i ∈ s, ∑ j ∈ s, i.2 * antipode k j.2 * (j.1 * i.1) := by
            simp [hu, Finset.sum_mul, Finset.mul_sum, mul_assoc]
        _ = 1 := by rw [Finset.sum_comm]; exact h.symm
    rw [hw, map_sum]
    have h := hR.map_sum_antipode
      (LinearMap.mul' k H ∘ₗ (antipode k ∘ₗ antipode k).rTensor H) hs
    simp only [LinearMap.comp_apply, LinearMap.rTensor_tmul, LinearMap.mul'_apply] at h
    simp only [antipode_mul_antidistrib]
    exact h.symm
  have huS : ∑ i ∈ s, antipode k (antipode k i.2) * antipode k i.1 = u := by
    conv_rhs => rw [hu', ← hR.antipode_antipode_drinfeldElement, ← hu', hu]
    have h := hR.map_sum_antipode
      (LinearMap.mul' k H ∘ₗ TensorProduct.map (antipode k ∘ₗ antipode k) (antipode k) ∘ₗ
        (TensorProduct.comm k H H).toLinearMap) hs
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.comm_tmul,
      TensorProduct.map_tmul, LinearMap.mul'_apply] at h
    simp only [map_sum, antipode_mul_antidistrib]
    exact h.symm
  -- the two halves of the contraction
  have hP : ∑ j ∈ s, (antipode k (antipode k j.1) ⊗ₜ[k] (1 : H)) * comul j.2 =
      T R * (antipode k w ⊗ₜ[k] 1) := by
    let f : H ⊗[k] (H ⊗[k] H) →ₗ[k] H ⊗[k] H :=
      LinearMap.mul' k (H ⊗[k] H) ∘ₗ
        TensorProduct.map ((TensorProduct.mk k H H).flip 1 ∘ₗ antipode k ∘ₗ antipode k)
          LinearMap.id
    have h := congrArg f (hR.sum_tmul_comul hs)
    simp only [map_sum, f, LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.flip_apply,
      TensorProduct.mk_apply, LinearMap.id_apply, LinearMap.mul'_apply] at h
    rw [h, ← hSw, TensorProduct.sum_tmul, Finset.mul_sum, hs]
    simp [T, S₂, map_sum, Finset.sum_mul, antipodeSq_apply, antipode_mul_antidistrib, mul_assoc]
    exact Finset.sum_comm
  have hQ : ∑ i ∈ s, comul (N i.2) * (antipode k i.1 ⊗ₜ[k] (1 : H)) =
      (u ⊗ₜ[k] 1) * (∑ i ∈ s, antipode k i.1 ⊗ₜ[k] antipode k (antipode k i.2)) *
        (antipode k r ⊗ₜ[k] 1) := by
    let g : H ⊗[k] H →ₗ[k] H ⊗[k] H :=
      LinearMap.mul' k (H ⊗[k] H) ∘ₗ (TensorProduct.comm k _ _).toLinearMap ∘ₗ
        TensorProduct.map ((TensorProduct.mk k H H).flip 1 ∘ₗ antipode k) comul
    have h₁ := congrArg g hN
    simp only [map_sum, g, LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.map_tmul,
      TensorProduct.comm_tmul, LinearMap.flip_apply, TensorProduct.mk_apply,
      LinearMap.mul'_apply] at h₁
    rw [h₁]
    let S₂l : H →ₗ[k] H := antipode k ∘ₗ antipode k
    let f : H ⊗[k] (H ⊗[k] H) →ₗ[k] H ⊗[k] H :=
      LinearMap.mulRight k (antipode k r ⊗ₜ[k] (1 : H)) ∘ₗ LinearMap.mul' k (H ⊗[k] H) ∘ₗ
        (TensorProduct.comm k _ _).toLinearMap ∘ₗ
        TensorProduct.map ((TensorProduct.mk k H H).flip 1 ∘ₗ antipode k)
          (TensorProduct.map S₂l S₂l)
    have h₂ := congrArg f (hR.sum_tmul_comul hs)
    simp only [map_sum, f, S₂l, LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.map_tmul,
      TensorProduct.comm_tmul, LinearMap.flip_apply, TensorProduct.mk_apply, LinearMap.mul'_apply,
      LinearMap.mulRight_apply] at h₂
    have hc : ∀ z : H, comul (R := k) (antipode k (antipode k z)) =
        TensorProduct.map (antipode k ∘ₗ antipode k) (antipode k ∘ₗ antipode k) (comul z) := by
      intro z
      rw [comul_antipode, comul_antipode]
      generalize comul (R := k) z = t
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul a b => simp [tensorFlip]
      | add a b ha hb => simp only [map_add, ha, hb]
    refine Eq.trans ?_ (h₂.trans ?_)
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [hc]
      simp [antipode_mul_antidistrib, mul_assoc]
    · rw [← huS, TensorProduct.sum_tmul, Finset.sum_comm]
      simp [Finset.sum_mul, Finset.mul_sum, antipode_mul_antidistrib, mul_assoc]
      exact Finset.sum_comm
  -- the contraction is `S w u S r ⊗ 1`
  have hk : ∀ y : H, antipode k w * u * y =
      antipode k (antipode k (antipode k (antipode k y))) * (antipode k w * u) := by
    intro y
    obtain ⟨y', hy'⟩ := hR.antipode_bijective.2 (antipode k (antipode k y))
    have h : y' * w = w * antipode k (antipode k y') := by
      apply hR.isUnit_drinfeldElement.mul_right_cancel
      rw [← hu', mul_assoc, mul_assoc, hwu, mul_one, hu', ← hR.drinfeldElement_mul,
        ← mul_assoc, ← hu', hwu, one_mul]
    rw [mul_assoc, hu', hR.drinfeldElement_mul, ← hy', ← mul_assoc, ← antipode_mul_antidistrib,
      h, antipode_mul_antidistrib, mul_assoc]
  have hmid : ((antipode k w * u) ⊗ₜ[k] (1 : H)) *
      (∑ i ∈ s, antipode k i.1 ⊗ₜ[k] antipode k (antipode k i.2)) =
      T ((antipode k).rTensor H R) * ((antipode k w * u) ⊗ₜ[k] 1) := by
    have h := congrArg
      (TensorProduct.map (antipode k ∘ₗ antipode k ∘ₗ antipode k) LinearMap.id)
      hR.map_antipodeSq
    simp only [hs, map_sum, Algebra.TensorProduct.map_tmul, antipodeSq_apply,
      TensorProduct.map_tmul, LinearMap.comp_apply, LinearMap.id_apply] at h
    simp only [hs, T, S₂, map_sum, LinearMap.rTensor_tmul, Algebra.TensorProduct.map_tmul,
      antipodeSq_apply, AlgHom.coe_id, id_eq, ← h]
    simp [Finset.mul_sum, Finset.sum_mul, hk]
  have hE : ∑ i ∈ s, ∑ j ∈ s, (antipode k (antipode k j.1) ⊗ₜ[k] (1 : H)) *
      comul (j.2 * N i.2) * (antipode k i.1 ⊗ₜ[k] (1 : H)) =
      (antipode k w * u * antipode k r) ⊗ₜ[k] 1 := by
    calc _ = (∑ j ∈ s, (antipode k (antipode k j.1) ⊗ₜ[k] (1 : H)) * comul j.2) *
          ∑ i ∈ s, comul (N i.2) * (antipode k i.1 ⊗ₜ[k] (1 : H)) := by
          rw [Finset.sum_mul, Finset.sum_comm]
          simp [Finset.mul_sum, Bialgebra.comul_mul, mul_assoc]
      _ = T R * (((antipode k w * u) ⊗ₜ[k] (1 : H)) *
          ∑ i ∈ s, antipode k i.1 ⊗ₜ[k] antipode k (antipode k i.2)) *
            (antipode k r ⊗ₜ[k] 1) := by
          rw [hP, hQ]
          simp [mul_assoc, ← mul_assoc (antipode k w ⊗ₜ[k] (1 : H))]
      _ = _ := by
          rw [hmid, ← mul_assoc, ← map_mul, hR.mul_antipode_rTensor, map_one, one_mul,
            Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  -- contract with `χ (x ·)`
  apply hR.antipode_bijective.1
  have hflip : tensorFlip k (comul x) = R * comul x * (antipode k).rTensor H R := by
    rw [← hR.flip_comul_mul, mul_assoc, hR.mul_antipode_rTensor, mul_one]
  let C : H ⊗[k] H →ₗ[k] H :=
    (TensorProduct.rid k H).toLinearMap ∘ₗ (χ ∘ₗ LinearMap.mulLeft k x).lTensor H
  have hC : ∀ (p q : H) (z : H ⊗[k] H), C ((p ⊗ₜ 1) * z * (q ⊗ₜ 1)) = p * C z * q := fun p q z => by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul b c => simp [C]
    | add b c hb hc => simp only [mul_add, add_mul, map_add, hb, hc]
  calc antipode k (leftHit χ x)
      = ∑ i ∈ s, ∑ j ∈ s, antipode k (antipode k j.1) * C (comul (j.2 * N i.2)) *
          antipode k i.1 := by
        have e1 : leftHit χ x = TensorProduct.rid k H (χ.lTensor H (tensorFlip k (comul x))) := by
          rw [leftHit]
          simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
          generalize comul (R := k) x = t
          induction t using TensorProduct.induction_on with
          | zero => simp
          | tmul a b => simp [tensorFlip]
          | add a b ha hb => simp only [map_add, ha, hb]
        rw [e1, hflip, hs]
        simp only [map_sum, Finset.sum_mul, Finset.mul_sum, LinearMap.rTensor_tmul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        have e2 : rightHit (χ ∘ₗ LinearMap.mulLeft k x) (j.2 * N i.2) =
            antipode k (rightHit (χ ∘ₗ LinearMap.mulRight k (j.2 * N i.2)) x) :=
          (hχ.antipode_rightHit_mulRight x _).symm
        rw [show C (comul (j.2 * N i.2)) = _ from e2, rightHit_eq_sum, ← (ℛ k x).eq]
        simp only [Finset.mul_sum, Finset.sum_mul, map_sum, map_smul,
          Algebra.TensorProduct.tmul_mul_tmul, LinearMap.lTensor_tmul, TensorProduct.rid_tmul,
          mul_smul_comm, smul_mul_assoc, antipode_mul_antidistrib, LinearMap.comp_apply,
          LinearMap.mulRight_apply, mul_assoc]
        refine Finset.sum_congr rfl fun m _ => ?_
        congr 1
        rw [hχ.mul_comm_modularCharacter hne i.2, mul_assoc]
        rfl
    _ = C ((antipode k w * u * antipode k r) ⊗ₜ[k] 1) := by
        rw [← hE]
        simp [map_sum, hC]
    _ = antipode k (χ x • (r * antipode k u * w)) := by
        simp [C, antipode_mul_antidistrib, hu', hR.antipode_antipode_drinfeldElement, mul_assoc]

omit [FiniteDimensional k H] in
/-- The elements of a functional and of a convolution inverse of it are inverse to each other. -/
lemma IsUniversalRMatrix.rMatrixHit_mul (hR : IsUniversalRMatrix R) (φ ψ : H →ₗ[k] k)
    (h : toConv ψ * toConv φ = 1) : rMatrixHit φ R * rMatrixHit ψ R = 1 := by
  obtain ⟨s, hs⟩ := exists_sum_tmul R
  have e := congrArg (fun z => TensorProduct.rid k H (ψ.lTensor H z)) (hR.lTensor_rightHit φ)
  have hψ : ∀ y, ψ (rightHit φ y) = counit (R := k) y := fun y => by
    have h' := LinearMap.congr_fun (congrArg ofConv h) y
    rw [(ℛ k y).convMul_apply] at h'
    rw [rightHit_eq_sum]
    simpa [map_sum, mul_comm] using h'
  simp only [hs, map_sum, LinearMap.lTensor_tmul, TensorProduct.rid_tmul, hψ, Finset.mul_sum,
    Algebra.TensorProduct.tmul_mul_tmul, one_mul] at e
  rw [hR.sum_counit_smul_fst hs] at e
  rw [e]
  simp [rMatrixHit, hs, map_sum, Finset.mul_sum]

/-- The monodromy pairs the modular character trivially: `(α ⊗ id)(R₂₁ R) = 1`. -/
theorem IsUniversalRMatrix.drinfeldMap_modularCharacter (hR : IsUniversalRMatrix R)
    (hχ : IsLeftIntegral χ) (hne : χ ≠ 0) :
    drinfeldMap R (hχ.modularCharacter hne).toLinearMap = 1 := by
  obtain ⟨s, hs⟩ := exists_sum_tmul R
  obtain ⟨x, hx⟩ : ∃ x, χ x ≠ 0 := by
    by_contra! h
    exact hne (LinearMap.ext fun x => by simpa using h x)
  set α := hχ.modularCharacter hne with hα
  set u := drinfeldElement R
  set w : H := ((hR.isUnit_drinfeldElement.unit⁻¹ : Hˣ) : H)
  have hwu : w * u = 1 := hR.isUnit_drinfeldElement.val_inv_mul
  have huw : u * w = 1 := hR.isUnit_drinfeldElement.mul_val_inv
  have h₁ := hR.leftHit_integral hχ hne x
  have h₂ := hR.reverse.leftHit_integral hχ hne x
  rw [h₁] at h₂
  have hu' : antipode k u * antipode k w = 1 := by
    rw [← antipode_mul_antidistrib, hwu, antipode_one]
  have hD : drinfeldElement hR.reverseElement = antipode k w :=
    left_inv_eq_right_inv hR.drinfeldElement_reverse hu'
  have hk : antipode k (drinfeldElement hR.reverseElement) *
      ((hR.reverse.isUnit_drinfeldElement.unit⁻¹ : Hˣ) : H) = antipode k u * w := by
    have h3 : ((hR.reverse.isUnit_drinfeldElement.unit⁻¹ : Hˣ) : H) = antipode k u :=
      left_inv_eq_right_inv hR.reverse.isUnit_drinfeldElement.val_inv_mul
        hR.drinfeldElement_reverse
    have h4 : antipode k (antipode k w) = w := by
      have h5 := congrArg (fun z => antipode k (antipode k z)) huw
      simp only [antipode_mul_antidistrib, antipode_one] at h5
      rw [hR.antipode_antipode_drinfeldElement] at h5
      exact (left_inv_eq_right_inv hwu h5).symm
    have h6 : u * antipode k u = antipode k u * u := by
      rw [hR.drinfeldElement_mul, hR.antipode_antipode_drinfeldElement]
    rw [h3, hD, h4]
    exact (left_inv_eq_right_inv (a := antipode k w * u)
      (by rw [mul_assoc, ← mul_assoc (antipode k u), hu', one_mul, hwu])
      (by rw [mul_assoc, ← mul_assoc u, h6, mul_assoc, huw, mul_one, ← antipode_mul_antidistrib,
        huw, antipode_one]))
  have hunit : IsUnit (antipode k u * w) :=
    ⟨⟨antipode k u * w, u * antipode k w,
      by rw [mul_assoc, ← mul_assoc w, hwu, one_mul, hu'],
      by rw [mul_assoc, ← mul_assoc (antipode k w), ← antipode_mul_antidistrib, huw, antipode_one,
        one_mul, huw]⟩, rfl⟩
  have hrr : hχ.modularRElement hne R = hχ.modularRElement hne hR.reverseElement := by
    rw [mul_assoc, mul_assoc, hk] at h₂
    exact hunit.mul_left_injective (smul_right_injective H hx h₂)
  have hrev : hχ.modularRElement hne hR.reverseElement = ∑ i ∈ s, α i.1 • i.2 := by
    rw [IsLeftIntegral.modularRElement, IsUniversalRMatrix.reverseElement,
      hR.inv_eq_antipode_rTensor]
    simp [hs, rMatrixHit, map_sum, tensorFlip, ← hα, algHom_antipode_antipode]
  have hinv : rMatrixHit α.toLinearMap R * hχ.modularRElement hne R = 1 := by
    refine hR.rMatrixHit_mul _ _ ?_
    ext z
    rw [(ℛ k z).convMul_apply]
    simpa [map_sum] using congr(α $(sum_antipode_mul_eq_algebraMap_counit (ℛ k z)))
  rw [hrr, hrev] at hinv
  simp only [rMatrixHit, hs, map_sum, LinearMap.lTensor_tmul, TensorProduct.rid_tmul] at hinv
  rw [← hinv, hs]
  simp [drinfeldMap, monodromy, tensorFlip, map_sum, Finset.sum_mul, Finset.mul_sum,
    Finset.smul_sum, smul_smul, mul_comm]

end Field

end Canon

end
