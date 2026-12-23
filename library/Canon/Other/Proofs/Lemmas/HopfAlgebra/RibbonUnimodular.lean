import Canon.Other.Proofs.Lemmas.HopfAlgebra.Monodromy
import Canon.Other.Proofs.Lemmas.HopfAlgebra.RibbonIntegral

/-!
# Ribbon Hopf algebras with non-vanishing integral at the ribbon element are unimodular

Let `χ` be a left integral of a finite-dimensional ribbon Hopf algebra with `χ(v^(±1)) ≠ 0` at
the ribbon element `v`. It is invariant on the image of the Drinfeld map, so `Z = (id ⊗ χ) Q` is
central and absorbs the monodromy, and `z = S Z` has `χ(z) ≠ 0` and `(z ⊗ 1) Δ z = z ⊗ z`. Modulo
`z` the R-matrix is triangular and `χ (z ·)` is a two-sided integral; evaluating the Nakayama
automorphism on its image under the R-matrix gives `χ(z r) = χ(z)` for Radford's element `r`, and
this forces the modular character to be the counit.

## Main results

* `Canon.IsLeftIntegral.isAdInvariant_of_apply_mul_modularRElement_ne_zero`: the criterion.
* `Canon.IsRibbonElement.isAdInvariant`: `χ(v) ≠ 0` and `χ(v⁻¹) ≠ 0` imply ad-invariance.
-/

noncomputable section

open scoped TensorProduct
open Coalgebra HopfAlgebra WithConv

namespace Canon

variable {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
  {R : H ⊗[k] H} {v : H} {χ : H →ₗ[k] k}

omit [FiniteDimensional k H] in
/-- `z h = ∑ h' ((id ⊗ ψ(h'' ▷ ·)) Q)` for `z = (id ⊗ ψ) Q`. -/
lemma IsUniversalRMatrix.sum_mul_rid_lTensor_adjoint (hR : IsUniversalRMatrix R)
    (ψ : H →ₗ[k] k) (h : H) :
    ∑ i ∈ (ℛ k h).index, (ℛ k h).left i *
        ∑ j ∈ (ℛ k ((ℛ k h).right i)).index, TensorProduct.rid k H (ψ.lTensor H
          (((1 : H) ⊗ₜ[k] (ℛ k ((ℛ k h).right i)).left j) * monodromy R *
            ((1 : H) ⊗ₜ[k] antipode k ((ℛ k ((ℛ k h).right i)).right j)))) =
      TensorProduct.rid k H (ψ.lTensor H (monodromy R)) * h := by
  set Q := monodromy R
  let P : H ⊗[k] H →ₗ[k] H := (TensorProduct.rid k H).toLinearMap ∘ₗ ψ.lTensor H
  have hPl : ∀ (a : H) V, P ((a ⊗ₜ[k] (1 : H)) * V) = a * P V := fun a V => by
    induction V using TensorProduct.induction_on with
    | zero => simp
    | tmul c d => simp [P]
    | add V W hV hW => simp only [mul_add, map_add, hV, hW]
  have hPr : ∀ (a : H) V, P (V * (a ⊗ₜ[k] (1 : H))) = P V * a := fun a V => by
    induction V using TensorProduct.induction_on with
    | zero => simp
    | tmul c d => simp [P]
    | add V W hV hW => simp only [add_mul, map_add, hV, hW]
  let f : H ⊗[k] (H ⊗[k] H) →ₗ[k] H := P ∘ₗ LinearMap.mul' k (H ⊗[k] H) ∘ₗ
    TensorProduct.map (LinearMap.mulRight k Q) (TensorProduct.mk k H H 1 ∘ₗ antipode k) ∘ₗ
      (TensorProduct.assoc k H H H).symm.toLinearMap
  let g : H ⊗[k] (H ⊗[k] H) →ₗ[k] H ⊗[k] H :=
    (LinearMap.mul' k H ∘ₗ (antipode k).lTensor H).lTensor H
  have hc := Coalgebra.sum_tmul_tmul_eq (ℛ k h) (fun i => ℛ k ((ℛ k h).left i))
    (fun i => ℛ k ((ℛ k h).right i))
  have h1 := congrArg f hc
  have h2 := congrArg g hc
  simp only [map_sum, f, g, LinearMap.comp_apply, LinearEquiv.coe_coe,
    TensorProduct.assoc_symm_tmul, TensorProduct.map_tmul, LinearMap.lTensor_tmul,
    LinearMap.mul'_apply, LinearMap.mulRight_apply, TensorProduct.mk_apply] at h1 h2
  calc _ = ∑ i ∈ (ℛ k h).index, ∑ j ∈ (ℛ k ((ℛ k h).right i)).index,
        P (((ℛ k h).left i ⊗ₜ[k] (ℛ k ((ℛ k h).right i)).left j) * Q *
          ((1 : H) ⊗ₜ[k] antipode k ((ℛ k ((ℛ k h).right i)).right j))) := by
        simp only [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        show _ * P _ = _
        rw [← hPl]
        simp only [← mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    _ = P (Q * ∑ i ∈ (ℛ k h).index, ∑ j ∈ (ℛ k ((ℛ k h).left i)).index,
          (ℛ k ((ℛ k h).left i)).left j ⊗ₜ[k]
            ((ℛ k ((ℛ k h).left i)).right j * antipode k ((ℛ k h).right i))) := by
        rw [← h1]
        simp only [Finset.mul_sum, map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← map_sum, ← Finset.sum_mul, ← Finset.sum_mul, (ℛ k ((ℛ k h).left i)).eq,
          ← hR.monodromy_mul_comul_comm, ← (ℛ k ((ℛ k h).left i)).eq]
        simp [Finset.mul_sum, Finset.sum_mul, Q, mul_assoc]
    _ = P Q * h := by
        rw [h2]
        simp only [← TensorProduct.tmul_sum, sum_mul_antipode_eq_smul,
          TensorProduct.tmul_smul, TensorProduct.smul_tmul']
        rw [← TensorProduct.sum_tmul, ← rightHit_eq_sum, rightHit_counit, hPr]

omit [FiniteDimensional k H] in
/-- The right contraction of the monodromy by a left integral and the inverse of a ribbon element:
`(id ⊗ χ (v⁻¹ ·)) Q = χ(v⁻¹) v`. -/
lemma IsLeftIntegral.rid_lTensor_mulLeft_inv (hχ : IsLeftIntegral χ) (hv : IsRibbonElement R v) :
    TensorProduct.rid k H
        ((χ ∘ₗ LinearMap.mulLeft k ((hv.isUnit.unit⁻¹ : Hˣ) : H)).lTensor H (monodromy R)) =
      χ ((hv.isUnit.unit⁻¹ : Hˣ) : H) • v := by
  set w : H := ((hv.isUnit.unit⁻¹ : Hˣ) : H)
  have h : w * TensorProduct.rid k H ((χ ∘ₗ LinearMap.mulLeft k w).lTensor H (monodromy R)) =
      χ w • (1 : H) := by
    rw [← hχ w, hv.comul_inv]
    generalize monodromy R = z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [w]
    | add a b ha hb => simp only [map_add, mul_add, ha, hb]
  calc _ = v * (w * TensorProduct.rid k H
        ((χ ∘ₗ LinearMap.mulLeft k w).lTensor H (monodromy R))) := by
        rw [← mul_assoc, hv.isUnit.mul_val_inv, one_mul]
    _ = _ := by rw [h, mul_smul_comm, mul_one]

namespace IsRibbonElement

variable (hv : IsRibbonElement R v) (hχ : IsLeftIntegral χ)

include hv hχ

/-- A left integral with `χ(v⁻¹) ≠ 0` contracts the monodromy in its second leg to a central
element. -/
theorem rid_lTensor_monodromy_mem_center (hneg : χ ((hv.isUnit.unit⁻¹ : Hˣ) : H) ≠ 0) (h : H) :
    TensorProduct.rid k H (χ.lTensor H (monodromy R)) * h =
      h * TensorProduct.rid k H (χ.lTensor H (monodromy R)) := by
  have hR := hv.isUniversalRMatrix
  set w : H := ((hv.isUnit.unit⁻¹ : Hˣ) : H) with hw
  set Q := monodromy R
  have hP : ∀ (ψ φ : H →ₗ[k] k) (V : H ⊗[k] H), φ (TensorProduct.rid k H (ψ.lTensor H V)) =
      ψ (TensorProduct.lid k H (φ.rTensor H V)) := fun ψ φ V => by
    induction V using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [mul_comm]
    | add a b ha hb => simp [ha, hb]
  have hlid : ∀ (φ : H →ₗ[k] k) (a b : H) (V : H ⊗[k] H),
      TensorProduct.lid k H (φ.rTensor H (((1 : H) ⊗ₜ[k] a) * V * ((1 : H) ⊗ₜ[k] b))) =
        a * TensorProduct.lid k H (φ.rTensor H V) * b := fun φ a b V => by
    induction V using TensorProduct.induction_on with
    | zero => simp
    | tmul c d => simp
    | add c d hc hd => simp only [mul_add, add_mul, map_add, hc, hd]
  let K : (H →ₗ[k] k) → H → H := fun ψ y => ∑ j ∈ (ℛ k y).index, TensorProduct.rid k H
    (ψ.lTensor H (((1 : H) ⊗ₜ[k] (ℛ k y).left j) * Q *
      ((1 : H) ⊗ₜ[k] antipode k ((ℛ k y).right j))))
  have hK : ∀ (ψ φ : H →ₗ[k] k) (y : H), φ (K ψ y) =
      ψ (∑ j ∈ (ℛ k y).index, (ℛ k y).left j * drinfeldMap R φ *
        antipode k ((ℛ k y).right j)) := fun ψ φ y => by
    simp only [K, map_sum, hP, hlid]
    rfl
  -- `v` lies in the image of the Drinfeld map
  have hSw : antipode k w = w := hv.reverse.antipode_eq
  have hvC : v ∈ LinearMap.range (drinfeldMap R) := by
    refine ⟨(χ w)⁻¹ • ((χ ∘ₗ antipode k) ∘ₗ LinearMap.mulLeft k w), ?_⟩
    rw [map_smul, hχ.comp_antipode.drinfeldMap_mulLeft_inv hv, LinearMap.comp_apply, ← hw, hSw,
      smul_smul, inv_mul_cancel₀ hneg, one_smul]
  -- `χ (v⁻¹ ·)` is invariant on the image
  have hG : ∀ y, K (χ ∘ₗ LinearMap.mulLeft k w) y = counit (R := k) y • (χ w • v) := fun y => by
    set ψ := χ ∘ₗ LinearMap.mulLeft k w
    have hz : TensorProduct.rid k H (ψ.lTensor H Q) = χ w • v := hχ.rid_lTensor_mulLeft_inv hv
    have h0 : ∀ x, ∑ i ∈ (ℛ k x).index, (ℛ k x).left i * K ψ ((ℛ k x).right i) =
        (χ w • v) * x := fun x => by
      rw [← hz]; exact hR.sum_mul_rid_lTensor_adjoint ψ x
    let Kl : H →ₗ[k] H := (TensorProduct.rid k H).toLinearMap ∘ₗ ψ.lTensor H ∘ₗ
      LinearMap.mul' k (H ⊗[k] H) ∘ₗ TensorProduct.map
        (LinearMap.mulRight k Q ∘ₗ TensorProduct.mk k H H 1)
        (TensorProduct.mk k H H 1 ∘ₗ antipode k) ∘ₗ comul
    have hKl : ∀ x, Kl x = K ψ x := fun x => by
      simp only [Kl, K, LinearMap.comp_apply]
      rw [← (ℛ k x).eq]
      simp [map_sum]
    let W : H →ₗ[k] H := LinearMap.mulLeft k (χ w • v)
    have hWV : toConv LinearMap.id * toConv Kl = toConv W := by
      ext x
      rw [(ℛ k x).convMul_apply]
      simp only [LinearMap.id_apply, hKl, h0]
      rfl
    have hfin : toConv Kl = toConv (antipode k) * toConv W := by
      rw [← hWV, ← mul_assoc, LinearMap.antipode_mul_id, one_mul]
    rw [← hKl, show Kl y = (toConv (antipode k) * toConv W).ofConv y from
      LinearMap.congr_fun (congrArg ofConv hfin) y, (ℛ k y).convMul_apply]
    calc _ = (χ w • v) * ∑ i ∈ (ℛ k y).index, antipode k ((ℛ k y).left i) * (ℛ k y).right i := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [W, LinearMap.mulLeft_apply, smul_mul_assoc, mul_smul_comm]
          rw [← mul_assoc v, hv.mem_center (antipode k _), mul_assoc]
      _ = _ := by rw [sum_antipode_mul_eq_smul, mul_smul_comm, mul_one]
  -- hence so is `χ`
  have hχC : ∀ y, K χ y = counit (R := k) y • TensorProduct.rid k H (χ.lTensor H Q) :=
    fun y => by
    rw [← sub_eq_zero]
    refine (Module.forall_dual_apply_eq_zero_iff k _).1 fun φ => ?_
    rw [map_sub, map_smul, hP, hK, sub_eq_zero, smul_eq_mul]
    obtain ⟨ξ, hξ⟩ := hR.mul_mem_range_drinfeldMap hvC (LinearMap.mem_range_self (drinfeldMap R) φ)
    have h' := congr(ξ $(hG y))
    rw [hK, hξ, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h'
    have hv' : χ (drinfeldMap R φ) = χ w * ξ v := by
      have h'' := congr(ξ $(hχ.rid_lTensor_mulLeft_inv hv))
      rw [hP, map_smul, smul_eq_mul] at h''
      rw [← h'']
      show _ = χ (w * drinfeldMap R ξ)
      rw [hξ, ← mul_assoc, hv.isUnit.val_inv_mul, one_mul]
    show _ = counit (R := k) y * χ (drinfeldMap R φ)
    rw [hv', ← h', LinearMap.comp_apply, LinearMap.mulLeft_apply, Finset.mul_sum]
    refine congrArg χ (Finset.sum_congr rfl fun j _ => ?_)
    simp only [← mul_assoc]
    rw [hv.inv_mem_center, mul_assoc _ w v, hv.isUnit.val_inv_mul, mul_one]
  rw [← hR.sum_mul_rid_lTensor_adjoint χ h]
  calc _ = ∑ i ∈ (ℛ k h).index, (ℛ k h).left i * K χ ((ℛ k h).right i) := rfl
    _ = _ := by
      simp only [hχC, mul_smul_comm, ← smul_mul_assoc, ← Finset.sum_mul, ← rightHit_eq_sum,
        rightHit_counit]

/-- The contraction `Z` of the monodromy absorbs it, `(Z ⊗ 1) Q = Z ⊗ 1`, where `χ(v⁻¹) ≠ 0`. -/
theorem rid_lTensor_monodromy_tmul_one_mul (hneg : χ ((hv.isUnit.unit⁻¹ : Hˣ) : H) ≠ 0) :
    (TensorProduct.rid k H (χ.lTensor H (monodromy R)) ⊗ₜ[k] (1 : H)) * monodromy R =
      TensorProduct.rid k H (χ.lTensor H (monodromy R)) ⊗ₜ[k] 1 := by
  have hR := hv.isUniversalRMatrix
  set Q := monodromy R with hQ
  set Z := TensorProduct.rid k H (χ.lTensor H Q) with hZ
  have hcen : ∀ h, Z * h = h * Z := hv.rid_lTensor_monodromy_mem_center hχ hneg
  have hcen2 : ∀ V : H ⊗[k] H, (Z ⊗ₜ[k] 1) * V = V * (Z ⊗ₜ[k] 1) := fun V => by
    induction V using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [hcen]
    | add a b ha hb => simp [mul_add, add_mul, ha, hb]
  let E : H ⊗[k] (H ⊗[k] H) →ₗ[k] H ⊗[k] H :=
    ((TensorProduct.rid k H).toLinearMap ∘ₗ χ.lTensor H).lTensor H
  -- `(Z ⊗ 1) Q = Z ⊗ 1`
  have hE : E ((comul (R := k) (A := H)).lTensor H Q) = Z ⊗ₜ[k] 1 := by
    rw [hZ]
    generalize Q = V
    induction V using TensorProduct.induction_on with
    | zero => simp [E]
    | tmul a b =>
      simp only [E, LinearMap.lTensor_tmul, LinearMap.comp_apply, LinearEquiv.coe_coe,
        TensorProduct.rid_tmul]
      rw [hχ b, TensorProduct.tmul_smul, TensorProduct.smul_tmul']
    | add a b ha hb => simp only [map_add, TensorProduct.add_tmul, ha, hb]
  rw [hR.comul_lTensor_monodromy] at hE
  have hEl : ∀ A B : H ⊗[k] H, E (tensorLeg12 k A * tensorLeg13 k Q * tensorLeg12 k B) =
      A * (Z ⊗ₜ[k] 1) * B := fun A B => by
    rw [hZ]
    generalize Q = V
    induction A using TensorProduct.induction_on with
    | zero => simp
    | tmul p q =>
      induction B using TensorProduct.induction_on with
      | zero => simp
      | tmul p' q' =>
        induction V using TensorProduct.induction_on with
        | zero => simp
        | tmul a b =>
          simp [E, tensorLeg12, tensorLeg13, TensorProduct.tmul_smul, TensorProduct.smul_tmul']
        | add a b ha hb =>
          simp only [map_add, mul_add, add_mul, TensorProduct.add_tmul, ha, hb]
      | add a b ha hb => simp only [map_add, mul_add, ha, hb]
    | add a b ha hb => simp only [map_add, add_mul, ha, hb]
  rw [hEl, ← hcen2, mul_assoc] at hE
  exact hE

/-- A left integral with `χ(v) ≠ 0` and `χ(v⁻¹) ≠ 0` gives a central `z` with `χ(z) ≠ 0` on which
`Δ` is group-like modulo `z` and which absorbs the distinguished group-like element. -/
theorem exists_central_mul_comul (hpos : χ v ≠ 0) (hneg : χ ((hv.isUnit.unit⁻¹ : Hˣ) : H) ≠ 0) :
    ∃ z : H, (∀ x, z * x = x * z) ∧ χ z ≠ 0 ∧ (z ⊗ₜ[k] 1) * comul z = z ⊗ₜ[k] z ∧
      ((1 : H) ⊗ₜ[k] z) * comul z = z ⊗ₜ[k] z ∧ ∀ x, z * leftHit χ x = χ x • z := by
  have hR := hv.isUniversalRMatrix
  set w : H := ((hv.isUnit.unit⁻¹ : Hˣ) : H) with hw
  set Q := monodromy R with hQ
  set Z := TensorProduct.rid k H (χ.lTensor H Q) with hZ
  have hcen : ∀ h, Z * h = h * Z := hv.rid_lTensor_monodromy_mem_center hχ hneg
  let E : H ⊗[k] (H ⊗[k] H) →ₗ[k] H ⊗[k] H :=
    ((TensorProduct.rid k H).toLinearMap ∘ₗ χ.lTensor H).lTensor H
  -- `(Z ⊗ 1) Q = Z ⊗ 1`
  have hZQ : (Z ⊗ₜ[k] (1 : H)) * Q = Z ⊗ₜ[k] 1 :=
    hv.rid_lTensor_monodromy_tmul_one_mul hχ hneg
  set z := antipode k Z with hz
  have hzc : ∀ x, z * x = x * z := fun x => by
    obtain ⟨y, rfl⟩ := hR.antipode_bijective.2 x
    rw [hz, ← antipode_mul_antidistrib, ← hcen, antipode_mul_antidistrib]
  have hzQ : (z ⊗ₜ[k] (1 : H)) * tensorFlip k Q = z ⊗ₜ[k] 1 := by
    have h := congrArg (TensorProduct.map (antipode k) (antipode k)) hZQ
    rw [map_antipode_mul, hR.map_antipode_monodromy, TensorProduct.map_tmul,
        antipode_one, ← hz] at h
    calc _ = tensorFlip k Q * (z ⊗ₜ[k] (1 : H)) := by
          generalize tensorFlip k Q = V
          induction V using TensorProduct.induction_on with
          | zero => simp
          | tmul a b => simp [hzc]
          | add a b ha hb => simp [mul_add, add_mul, ha, hb]
      _ = _ := h
  have hcontract : ∀ f : H →ₗ[k] k,
      Z * TensorProduct.rid k H (f.lTensor H Q) = f 1 • Z ∧
        z * drinfeldMap R f = f 1 • z := fun f => by
    have e : ∀ (a : H) (V : H ⊗[k] H),
        TensorProduct.rid k H (f.lTensor H ((a ⊗ₜ[k] (1 : H)) * V)) =
          a * TensorProduct.rid k H (f.lTensor H V) := fun a V => by
      induction V using TensorProduct.induction_on with
      | zero => simp
      | tmul c d => simp
      | add c d hc hd => simp only [mul_add, map_add, hc, hd]
    have e' : TensorProduct.rid k H (f.lTensor H (tensorFlip k Q)) = drinfeldMap R f := by
      show _ = TensorProduct.lid k H (f.rTensor H Q)
      generalize Q = V
      induction V using TensorProduct.induction_on with
      | zero => simp
      | tmul c d => simp [tensorFlip]
      | add c d hc hd => simp only [map_add, hc, hd]
    refine ⟨?_, ?_⟩
    · rw [← e, hZQ]; simp
    · rw [← e', ← e, hzQ]; simp
  have hZv : Z * v = Z := by
    have h := (hcontract (χ ∘ₗ LinearMap.mulLeft k w)).1
    rw [hχ.rid_lTensor_mulLeft_inv hv, mul_smul_comm, LinearMap.comp_apply,
      LinearMap.mulLeft_apply, mul_one] at h
    exact smul_right_injective H hneg h
  have hzw : z * w = z := by
    have h := congrArg (antipode k) hZv
    rw [antipode_mul_antidistrib, hv.antipode_eq, ← hz, ← hzc] at h
    calc z * w = z * v * w := by rw [h]
      _ = z := by rw [mul_assoc, hv.isUnit.mul_val_inv, mul_one]
  have hSw : antipode k w = w := hv.reverse.antipode_eq
  refine ⟨z, hzc, ?_, ?_⟩
  · -- `χ z = χ(v⁻¹) χ(v)`
    have h := apply_drinfeldMap (R := R) ((χ ∘ₗ antipode k) ∘ₗ LinearMap.mulLeft k w) χ
    rw [hχ.comp_antipode.drinfeldMap_mulLeft_inv hv] at h
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, map_smul, smul_eq_mul, ← hw, hSw,
      antipode_mul_antidistrib, ← hQ, ← hZ, ← hz, hzw] at h
    rw [← h]
    exact mul_ne_zero hneg hpos
  -- `(Z ⊗ 1) Δ Z = Z ⊗ Z`
  have hΔZ : (Z ⊗ₜ[k] (1 : H)) * comul Z = Z ⊗ₜ[k] Z := by
    have hE : E (TensorProduct.assoc k H H H ((comul (R := k) (A := H)).rTensor H Q)) =
        comul Z := by
      rw [hZ]
      generalize Q = V
      induction V using TensorProduct.induction_on with
      | zero => simp
      | tmul a b =>
        simp only [E, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, TensorProduct.rid_tmul,
          map_smul]
        generalize comul (R := k) a = D
        induction D using TensorProduct.induction_on with
        | zero => simp
        | tmul c d => simp [TensorProduct.tmul_smul]
        | add c d hc hd => simp only [map_add, TensorProduct.add_tmul, smul_add, hc, hd]
      | add a b ha hb => simp only [map_add, ha, hb]
    have hEl : ∀ (a : H) (X : H ⊗[k] (H ⊗[k] H)),
        E ((a ⊗ₜ[k] ((1 : H) ⊗ₜ[k] (1 : H))) * X) = (a ⊗ₜ[k] 1) * E X := fun a X => by
      induction X using TensorProduct.induction_on with
      | zero => simp
      | tmul b V =>
        simp [E, ← Algebra.TensorProduct.one_def]
      | add p q hp hq => simp only [mul_add, map_add, hp, hq]
    rw [← hE, ← hEl, hR.comul_rTensor_monodromy, ← hQ]
    have e1 : ∀ X, ((Z ⊗ₜ[k] ((1 : H) ⊗ₜ[k] (1 : H))) : H ⊗[k] (H ⊗[k] H)) *
        tensorLeg23 k X = tensorLeg23 k X * (Z ⊗ₜ[k] ((1 : H) ⊗ₜ[k] (1 : H))) := fun X => by
      simp [tensorLeg23, ← Algebra.TensorProduct.one_def]
    have e2 : (Z ⊗ₜ[k] ((1 : H) ⊗ₜ[k] (1 : H))) * tensorLeg13 k Q =
        Z ⊗ₜ[k] ((1 : H) ⊗ₜ[k] (1 : H)) := by
      have h := congrArg (tensorLeg13 k) hZQ
      simpa [map_mul, tensorLeg13, ← Algebra.TensorProduct.one_def] using h
    rw [← mul_assoc, ← mul_assoc, e1, mul_assoc (tensorLeg23 k _), e2, mul_assoc, e1]
    rw [← mul_assoc, ← map_mul]
    show E (tensorLeg23 k Q * _) = _
    simp [E, tensorLeg23, ← Algebra.TensorProduct.one_def, hZ]
  have h2 : ((1 : H) ⊗ₜ[k] z) * comul z = z ⊗ₜ[k] z := by
    have h := congrArg (fun t => TensorProduct.map (antipode k) (antipode k) (tensorFlip k t)) hΔZ
    simp only [map_mul, map_antipode_mul, tensorFlip, Algebra.TensorProduct.comm_tmul,
      TensorProduct.map_tmul, antipode_one, ← hz] at h
    have hc : comul (R := k) z =
        TensorProduct.map (antipode k) (antipode k) (tensorFlip k (comul Z)) := by
      rw [hz, comul_antipode]
      generalize comul (R := k) Z = V
      induction V using TensorProduct.induction_on with
      | zero => simp
      | tmul a b => simp [tensorFlip]
      | add a b ha hb => simp only [map_add, ha, hb]
    rw [hc]
    simp only [tensorFlip]
    refine Eq.trans ?_ h
    generalize TensorProduct.map (antipode k) (antipode k)
      (Algebra.TensorProduct.comm k H H (comul Z)) = V
    induction V using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [hzc]
    | add a b ha hb => simp only [mul_add, add_mul, ha, hb]
  refine ⟨?_, h2, fun x => ?_⟩
  · have h := congrArg (tensorFlip k) h2
    rw [map_mul] at h
    simp only [tensorFlip, Algebra.TensorProduct.comm_tmul] at h
    apply hR.isUnit.mul_right_injective
    show R * _ = R * _
    have e : ∀ (a b : H), (∀ y, a * y = y * a) → (∀ y, b * y = y * b) →
        R * (a ⊗ₜ[k] b) = (a ⊗ₜ[k] b) * R := fun a b ha hb => by
      suffices he : ∀ X : H ⊗[k] H, X * (a ⊗ₜ[k] b) = (a ⊗ₜ[k] b) * X from he R
      intro X
      induction X using TensorProduct.induction_on with
      | zero => simp
      | tmul c d => simp [ha, hb]
      | add c d hc hd => simp [mul_add, add_mul, hc, hd]
    have h1c : ∀ y : H, (1 : H) * y = y * 1 := fun y => by simp
    rw [← mul_assoc, e z 1 hzc h1c, mul_assoc, ← hR.flip_comul_mul, ← mul_assoc]
    simp only [tensorFlip] at h ⊢
    rw [h]
    exact (e z z hzc hzc).symm
  · -- the distinguished group-like element is absorbed
    by_cases hne : χ = 0
    · subst hne; simp [leftHit]
    have hg := hR.leftHit_integral hχ hne
    set g := hχ.modularRElement hne R * antipode k (drinfeldElement R) *
      ((hR.isUnit_drinfeldElement.unit⁻¹ : Hˣ) : H)
    have h1 : leftHit χ w = w * drinfeldMap R (χ ∘ₗ LinearMap.mulLeft k w) := by
      rw [leftHit, LinearMap.comp_apply, LinearMap.comp_apply, hv.comul_inv]
      show _ = _ * TensorProduct.lid k H ((χ ∘ₗ LinearMap.mulLeft k w).rTensor H Q)
      rw [← hQ]
      generalize Q = V
      induction V using TensorProduct.induction_on with
      | zero => simp
      | tmul a b => simp [← hw]
      | add a b ha hb => simp only [map_add, mul_add, ha, hb]
    have h3 : χ w • (z * g) = χ w • z := by
      rw [← mul_smul_comm, ← hg w, h1, ← mul_assoc, hzw, (hcontract _).2]
      simp
    rw [hg x, mul_smul_comm, smul_right_injective H hneg h3]

end IsRibbonElement

/-- The criterion: if `χ(z r) ≠ 0` for a central `z` and Radford's element `r`, then `χ` is
ad-invariant. -/
theorem IsLeftIntegral.isAdInvariant_of_apply_mul_modularRElement_ne_zero
    (hχ : IsLeftIntegral χ) (hne : χ ≠ 0) (hR : IsUniversalRMatrix R) {z : H}
    (hz : ∀ x, z * x = x * z) (h : χ (z * hχ.modularRElement hne R) ≠ 0) : IsAdInvariant χ := by
  obtain ⟨s, hs⟩ := exists_sum_tmul R
  set α := hχ.modularCharacter hne
  set φ := α.toLinearMap ∘ₗ antipode k with hφ
  set r := hχ.modularRElement hne R with hr
  have hφm : ∀ a b, φ (a * b) = φ a * φ b := fun a b => by
    simp [φ, antipode_mul_antidistrib, mul_comm]
  have hswap : ∀ y, r * rightHit φ y = leftHit φ y * r := fun y => by
    have e := congrArg (fun t => TensorProduct.rid k H (φ.lTensor H t)) (hR.flip_comul_mul y)
    rw [← (ℛ k y).eq, hs] at e
    simp only [map_sum, tensorFlip, Algebra.TensorProduct.comm_tmul, Finset.sum_mul,
      Finset.mul_sum, Algebra.TensorProduct.tmul_mul_tmul, LinearMap.lTensor_tmul,
      TensorProduct.rid_tmul, hφm] at e
    rw [rightHit_eq_sum, leftHit, LinearMap.comp_apply, LinearMap.comp_apply, ← (ℛ k y).eq,
      hr, IsLeftIntegral.modularRElement, rMatrixHit, ← hφ, hs]
    simp only [map_sum, LinearMap.lTensor_tmul, LinearMap.rTensor_tmul, LinearEquiv.coe_coe,
      TensorProduct.rid_tmul, TensorProduct.lid_tmul, Finset.mul_sum, Finset.sum_mul,
      smul_mul_assoc, mul_smul_comm]
    refine Eq.trans ?_ (Eq.trans e.symm ?_)
    · refine Finset.sum_congr rfl fun _ _ => ?_
      rw [Finset.smul_sum]
      simp only [smul_smul, mul_comm (φ ((ℛ k y).right _))]
    · simp only [Finset.smul_sum, smul_smul, mul_comm]
  have hφS : ∀ x, φ (antipode k (antipode k x)) = φ x := fun x =>
    algHom_antipode_antipode α (antipode k x)
  have hnak : ∀ y, ∑ i ∈ (ℛ k y).index,
      antipode k ((ℛ k y).right i) * leftHit φ (antipode k (antipode k ((ℛ k y).left i))) =
        φ y • (1 : H) := fun y => by
    have hc : ∀ x : H, leftHit φ (antipode k (antipode k x)) =
        antipode k (antipode k (leftHit φ x)) := fun x => by
      simp only [leftHit, LinearMap.comp_apply, LinearEquiv.coe_coe, comul_antipode]
      generalize comul (R := k) x = t
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul a b => simp [tensorFlip, hφS]
      | add a b ha hb => simp only [map_add, ha, hb]
    let f : H ⊗[k] (H ⊗[k] H) →ₗ[k] H := (TensorProduct.lid k H).toLinearMap ∘ₗ
      TensorProduct.map φ (antipode k ∘ₗ LinearMap.mul' k H ∘ₗ (antipode k).rTensor H)
    have e := congrArg f (Coalgebra.sum_tmul_tmul_eq (ℛ k y) (fun i => ℛ k ((ℛ k y).left i))
      (fun i => ℛ k ((ℛ k y).right i)))
    simp only [map_sum, f, LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.rTensor_tmul,
      LinearMap.mul'_apply, LinearEquiv.coe_coe, TensorProduct.lid_tmul] at e
    calc _ = ∑ i ∈ (ℛ k y).index, ∑ j ∈ (ℛ k ((ℛ k y).left i)).index,
          φ ((ℛ k ((ℛ k y).left i)).left j) • antipode k
            (antipode k ((ℛ k ((ℛ k y).left i)).right j) * (ℛ k y).right i) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hc, leftHit, LinearMap.comp_apply, LinearMap.comp_apply,
            ← (ℛ k ((ℛ k y).left i)).eq]
          simp [map_sum, Finset.mul_sum, antipode_mul_antidistrib]
      _ = _ := by
          rw [e]
          simp only [← Finset.smul_sum, ← map_sum, sum_antipode_mul_eq_smul, map_smul, antipode_one,
            smul_smul, ← Finset.sum_smul]
          congr 1
          conv_rhs => rw [← rightHit_counit (k := k) y, rightHit_eq_sum, map_sum]
          simp [mul_comm]
  refine (hχ.isAdInvariant_iff_modularCharacter hne).2 fun y => ?_
  have hε : ∀ x, φ x = counit (R := k) x := fun x => by
    have e : χ ((∑ i ∈ (ℛ k x).index, (ℛ k x).left i * antipode k ((ℛ k x).right i)) * (z * r)) =
        φ x * χ (z * r) := by
      simp only [Finset.sum_mul, map_sum]
      calc _ = ∑ i ∈ (ℛ k x).index, χ (z * (antipode k ((ℛ k x).right i) *
            (leftHit φ (antipode k (antipode k ((ℛ k x).left i))) * r))) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [mul_assoc, hχ.mul_comm_modularCharacter hne, ← hswap]
            simp only [← mul_assoc, ← hz]
            rfl
        _ = _ := by
            simp only [← map_sum, ← Finset.mul_sum, ← mul_assoc (antipode k _), ← Finset.sum_mul,
              hnak, smul_mul_assoc, one_mul, mul_smul_comm, map_smul, smul_eq_mul]
    rw [sum_mul_antipode_eq_smul, smul_mul_assoc, one_mul, map_smul, smul_eq_mul] at e
    exact (mul_right_cancel₀ h e).symm
  calc α y = φ (antipode k y) := (algHom_antipode_antipode α y).symm
    _ = counit (R := k) y := by rw [hε, counit_antipode]

/-- A central `z` with `χ(z) ≠ 0`, group-like modulo itself and absorbing the distinguished
group-like element, has `χ(z r) = χ(z)`. -/
theorem IsLeftIntegral.apply_mul_modularRElement (hχ : IsLeftIntegral χ) (hne : χ ≠ 0)
    (hR : IsUniversalRMatrix R) {z : H} (hz : ∀ x, z * x = x * z) (hz₀ : χ z ≠ 0)
    (hzl : (z ⊗ₜ[k] 1) * comul z = z ⊗ₜ[k] z) (hzr : ((1 : H) ⊗ₜ[k] z) * comul z = z ⊗ₜ[k] z)
    (hzg : ∀ x, z * leftHit χ x = χ x • z) :
    χ (z * hχ.modularRElement hne R) = χ z := by
  classical
  obtain ⟨s, hs⟩ := exists_sum_tmul R
  set t := χ ∘ₗ LinearMap.mulLeft k z with ht'
  have ht : ∀ x, t x = χ (z * x) := fun x => rfl
  set e := rMatrixHit t (tensorFlip k R) with he'
  have hb : ∀ f : H →ₗ[k] k, rMatrixHit f (tensorFlip k R) = ∑ i ∈ s, f i.1 • i.2 := fun f => by
    simp [rMatrixHit, hs, tensorFlip, map_sum]
  have he : e = ∑ i ∈ s, t i.1 • i.2 := hb t
  have hconv : ∀ f f' : H →ₗ[k] k,
      rMatrixHit f (tensorFlip k R) * rMatrixHit f' (tensorFlip k R) =
        rMatrixHit (toConv f * toConv f').ofConv (tensorFlip k R) := fun f f' => by
    have h := congrArg ((TensorProduct.lid k H).toLinearMap ∘ₗ
      (LinearMap.mul' k k ∘ₗ TensorProduct.map f f').rTensor H) (hR.sum_comul_tmul hs)
    simp only [map_sum, LinearMap.comp_apply, LinearMap.rTensor_tmul, LinearEquiv.coe_coe,
      TensorProduct.lid_tmul, TensorProduct.map_tmul, LinearMap.mul'_apply] at h
    simp only [hb, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm,
      LinearMap.convMul_def, ofConv_toConv, LinearMap.comp_apply]
    rw [h, Finset.sum_comm]
    simp only [Finset.smul_sum, smul_smul, mul_comm]
  -- `χ (z ·)` is a two-sided integral modulo `z`
  have hzz : ∀ y, (z ⊗ₜ[k] z) * comul y = (z ⊗ₜ[k] 1) * comul (z * y) ∧
      (z ⊗ₜ[k] z) * comul y = ((1 : H) ⊗ₜ[k] z) * comul (z * y) := fun y => by
    rw [Bialgebra.comul_mul, ← mul_assoc, ← mul_assoc, hzl, hzr]
    exact ⟨rfl, rfl⟩
  have hRt : ∀ y, z * rightHit t y = t y • z := fun y => by
    have h := congrArg (fun V => TensorProduct.rid k H (χ.lTensor H V)) (hzz y).1
    rw [← (ℛ k y).eq, ← (ℛ k (z * y)).eq] at h
    simp only [Finset.mul_sum, Algebra.TensorProduct.tmul_mul_tmul, one_mul, map_sum,
      LinearMap.lTensor_tmul, TensorProduct.rid_tmul] at h
    calc _ = ∑ i ∈ (ℛ k y).index, χ (z * (ℛ k y).right i) • (z * (ℛ k y).left i) := by
          simp [rightHit_eq_sum, Finset.mul_sum, ht]
      _ = z * rightHit χ (z * y) := by rw [h]; simp [rightHit_eq_sum, Finset.mul_sum]
      _ = _ := by rw [isLeftIntegral_iff_rightHit.1 hχ, mul_smul_comm, mul_one, ← ht]
  have hLt : ∀ y, z * leftHit t y = t y • z := fun y => by
    have h := congrArg (fun V => TensorProduct.lid k H (χ.rTensor H V)) (hzz y).2
    rw [← (ℛ k y).eq, ← (ℛ k (z * y)).eq] at h
    simp only [Finset.mul_sum, Algebra.TensorProduct.tmul_mul_tmul, one_mul, map_sum,
      LinearMap.rTensor_tmul, TensorProduct.lid_tmul] at h
    have hl : ∀ (f : H →ₗ[k] k) (x : H),
        leftHit f x = ∑ i ∈ (ℛ k x).index, f ((ℛ k x).left i) • (ℛ k x).right i := fun f x => by
      rw [leftHit, LinearMap.comp_apply, LinearMap.comp_apply, ← (ℛ k x).eq]
      simp [map_sum]
    calc _ = ∑ i ∈ (ℛ k y).index, χ (z * (ℛ k y).left i) • (z * (ℛ k y).right i) := by
          simp [hl, Finset.mul_sum, ht]
      _ = z * leftHit χ (z * y) := by rw [h]; simp [hl, Finset.mul_sum]
      _ = _ := by rw [hzg, ← ht]
  have hconvt : ∀ φ₀ : H →ₗ[k] k,
      e * rMatrixHit (φ₀ ∘ₗ LinearMap.mulLeft k z) (tensorFlip k R) = φ₀ z • e := fun φ₀ => by
    have h : (toConv t * toConv (φ₀ ∘ₗ LinearMap.mulLeft k z)).ofConv = φ₀ z • t :=
      LinearMap.ext fun y => by
        have h := congr(φ₀ $(hLt y))
        rw [leftHit, LinearMap.comp_apply, LinearMap.comp_apply, ← (ℛ k y).eq] at h
        rw [(ℛ k y).convMul_apply]
        simpa [map_sum, Finset.mul_sum, mul_comm] using h
    rw [he', hconv, h, hb, hb, Finset.smul_sum]
    simp [smul_smul]
  have hee : e * e = χ z • e := hconvt χ
  -- `z a ⊗ b e = z ⊗ e` and `z a ⊗ S(b) e = z ⊗ e`
  have hze : ∑ i ∈ s, (z * i.1) ⊗ₜ[k] (i.2 * e) = z ⊗ₜ[k] e := by
    have h := congrArg (TensorProduct.map (LinearMap.mulLeft k z ∘ₗ
      (TensorProduct.rid k H).toLinearMap ∘ₗ t.lTensor H) (LinearMap.id (R := k) (M := H)))
      (hR.sum_comul_tmul hs)
    simp only [map_sum, TensorProduct.map_tmul, LinearMap.comp_apply, LinearMap.id_apply,
      LinearEquiv.coe_coe, LinearMap.lTensor_tmul, TensorProduct.rid_tmul,
      LinearMap.mulLeft_apply] at h
    calc _ = ∑ i ∈ s, ∑ j ∈ s, (z * (t j.1 • i.1)) ⊗ₜ[k] (i.2 * j.2) := by
          simp [he, Finset.mul_sum, TensorProduct.tmul_sum, TensorProduct.tmul_smul,
            TensorProduct.smul_tmul']
      _ = ∑ i ∈ s, (z * rightHit t i.1) ⊗ₜ[k] i.2 := h.symm
      _ = _ := by
          simp only [hRt, he, TensorProduct.tmul_sum, TensorProduct.tmul_smul,
            TensorProduct.smul_tmul']
  have hzS : ∑ i ∈ s, (z * i.1) ⊗ₜ[k] (antipode k i.2 * e) = z ⊗ₜ[k] e := by
    calc _ = ∑ j ∈ s, ((1 : H) ⊗ₜ[k] antipode k j.2) *
          (∑ i ∈ s, (z * i.1) ⊗ₜ[k] (i.2 * e)) * (j.1 ⊗ₜ[k] 1) := by
          rw [hze]
          simp
      _ = (∑ i ∈ s, ∑ j ∈ s, (i.1 * j.1) ⊗ₜ[k] (antipode k j.2 * i.2)) * (z ⊗ₜ[k] e) := by
          rw [Finset.sum_comm]
          simp only [Finset.mul_sum, Finset.sum_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
            mul_one, mul_assoc, ← hz]
      _ = _ := by rw [hR.sum_mul_tmul_antipode_mul hs, one_mul]
  -- `t e ≠ 0`
  have hte : t e ≠ 0 := fun h0 => by
    set Z := antipode k z
    have hSZ : antipode k Z = z := by
      refine hR.isUnit_drinfeldElement.mul_left_injective ?_
      show antipode k (antipode k z) * _ = z * _
      rw [← hR.drinfeldElement_mul, hz]
    have hY : ∀ Y, ∑ i ∈ s, ∑ j ∈ s, (t (i.1 * j.1) * t (Y * i.2)) • (Z * j.2) =
        Z * ∑ l ∈ (ℛ k Y).index,
          t ((ℛ k Y).right l * e) • antipode k ((ℛ k Y).left l) := fun Y => by
      calc _ = Z * rightHit (t ∘ₗ LinearMap.mulLeft k Y) e := by
            have h := congrArg (TensorProduct.lift ((LinearMap.lsmul k H).comp t) ∘ₗ
              ((TensorProduct.rid k H).toLinearMap ∘ₗ
                (t ∘ₗ LinearMap.mulLeft k Y).lTensor H).lTensor H) (hR.sum_tmul_comul hs)
            simp only [map_sum, LinearMap.comp_apply, LinearMap.lTensor_tmul,
              LinearEquiv.coe_coe, TensorProduct.rid_tmul, TensorProduct.lift.tmul,
              LinearMap.lsmul_apply] at h
            rw [he, map_sum]
            simp only [map_smul, rightHit, LinearMap.comp_apply, LinearEquiv.coe_coe]
            rw [h, Finset.mul_sum]
            simp only [Finset.mul_sum, mul_smul_comm, smul_smul, LinearMap.mulLeft_apply]
        _ = Z * antipode k (rightHit (χ ∘ₗ LinearMap.mulRight k e) (z * Y)) := by
            rw [← hχ.rightHit_mulLeft]
            congr 3
            exact LinearMap.ext fun x => by simp [ht]
        _ = _ := by
            rw [show Z * antipode k (rightHit (χ ∘ₗ LinearMap.mulRight k e) (z * Y)) =
              antipode k (z * rightHit (χ ∘ₗ LinearMap.mulRight k e) (z * Y)) by
                rw [hz (rightHit _ _), antipode_mul_antidistrib]]
            have h := congrArg (fun V => TensorProduct.rid k H
              ((χ ∘ₗ LinearMap.mulRight k e).lTensor H V)) (hzz Y).1
            rw [← (ℛ k Y).eq, ← (ℛ k (z * Y)).eq] at h
            simp only [Finset.mul_sum, Algebra.TensorProduct.tmul_mul_tmul, one_mul, map_sum,
              LinearMap.lTensor_tmul, TensorProduct.rid_tmul] at h
            rw [rightHit_eq_sum, Finset.mul_sum]
            simp only [mul_smul_comm, ← h, map_sum, map_smul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun l _ => ?_
            rw [show Z * antipode k ((ℛ k Y).left l) = antipode k (z * (ℛ k Y).left l) by
              rw [hz ((ℛ k Y).left l), antipode_mul_antidistrib]]
            simp [ht, mul_assoc]
    let L : H ⊗[k] H →ₗ[k] k := TensorProduct.lift (LinearMap.mk₂ k
      (fun c y => ∑ i ∈ s, χ (i.1 * c) * χ (antipode k y * i.2))
      (fun c c' y => by simp [mul_add, add_mul, Finset.sum_add_distrib])
      (fun a c y => by simp [Finset.mul_sum, mul_assoc])
      (fun c y y' => by simp [add_mul, mul_add, Finset.sum_add_distrib])
      (fun a c y => by simp [Finset.mul_sum, mul_left_comm]))
    have hL : ∀ c y, L (c ⊗ₜ[k] y) = ∑ i ∈ s, χ (i.1 * c) * χ (antipode k y * i.2) :=
      fun c y => rfl
    let F : (H →ₗ[k] k) →ₗ[k] H :=
      { toFun := fun φ => ∑ i ∈ s, φ (z * i.1) • (Z * i.2)
        map_add' := fun φ ψ => by simp [add_smul, Finset.sum_add_distrib]
        map_smul' := fun a φ => by simp [Finset.smul_sum, smul_smul] }
    -- `L` vanishes on the legs of `(z ⊗ Z) R`
    have hvan : ∀ φ₀ ψ₀ : H →ₗ[k] k,
        L ((∑ j ∈ s, ψ₀ (Z * j.2) • (z * j.1)) ⊗ₜ[k] F φ₀) = 0 := fun φ₀ ψ₀ => by
      set y := ∑ l ∈ s, φ₀ (z * l.1) • l.2 with hy
      have hF : F φ₀ = Z * y := by
        show ∑ i ∈ s, φ₀ (z * i.1) • (Z * i.2) = _
        simp [hy, Finset.mul_sum]
      have hSy : Z * ∑ l ∈ (ℛ k (antipode k y)).index,
          t ((ℛ k (antipode k y)).right l * e) • antipode k ((ℛ k (antipode k y)).left l) = 0 := by
        let G : H ⊗[k] H →ₗ[k] H := (TensorProduct.rid k H).toLinearMap ∘ₗ
          TensorProduct.map (antipode k) (t ∘ₗ LinearMap.mulRight k e)
        have hG : ∀ x, G (comul x) =
            ∑ l ∈ (ℛ k x).index, t ((ℛ k x).right l * e) • antipode k
                ((ℛ k x).left l) := fun x => by
          rw [← (ℛ k x).eq]
          simp [G, map_sum]
        have hflip : ∀ d : H, G (comul (antipode k d)) =
            (G ∘ₗ (TensorProduct.comm k H H).toLinearMap ∘ₗ
              TensorProduct.map (antipode k) (antipode k)) (comul d) := fun d => by
          rw [comul_antipode]
          rfl
        have h := congrArg (TensorProduct.lift ((LinearMap.lsmul k H).comp
          (φ₀ ∘ₗ LinearMap.mulLeft k z)) ∘ₗ
          (G ∘ₗ (TensorProduct.comm k H H).toLinearMap ∘ₗ
            TensorProduct.map (antipode k) (antipode k)).lTensor H) (hR.sum_tmul_comul hs)
        simp only [map_sum, LinearMap.comp_apply, LinearMap.lTensor_tmul, LinearEquiv.coe_coe,
          TensorProduct.lift.tmul, LinearMap.lsmul_apply, LinearMap.mulLeft_apply,
          TensorProduct.map_tmul, TensorProduct.comm_tmul] at h
        rw [← hG, hy, map_sum, map_sum, map_sum]
        simp only [map_smul, hflip, LinearMap.comp_apply, LinearEquiv.coe_coe]
        rw [h]
        have hin : ∀ i : H × H, ∑ j ∈ s,
            (φ₀ (z * (i.1 * j.1)) * t (antipode k j.2 * e)) = φ₀ (i.1 * z) * t e := fun i => by
          have h := congrArg (TensorProduct.lift
            ((LinearMap.mul k k).compl₁₂ (φ₀ ∘ₗ LinearMap.mulLeft k i.1) t)) hzS
          simp only [map_sum, TensorProduct.lift.tmul, LinearMap.compl₁₂_apply,
            LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mul_apply'] at h
          rw [← h]
          simp only [← mul_assoc, hz]
        simp only [G, LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.map_tmul,
          TensorProduct.rid_tmul, smul_smul, LinearMap.mulRight_apply]
        simp only [← Finset.sum_smul, hin, h0, mul_zero, zero_smul, Finset.sum_const_zero,
          mul_zero]
      have h := congr(ψ₀ $(hY (antipode k y)))
      rw [hSy, map_zero] at h
      rw [hF, TensorProduct.sum_tmul, map_sum]
      simp only [map_sum, map_smul, smul_eq_mul] at h
      simp only [← TensorProduct.smul_tmul', map_smul, hL, Finset.mul_sum, smul_eq_mul]
      rw [Finset.sum_comm, ← h]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [antipode_mul_antidistrib, hSZ, ← hz (antipode k y), ← mul_assoc i.1, ← hz i.1, ht, ht,
        mul_assoc z i.1, mul_assoc z (antipode k y)]
      ring
    -- but its value at `(z ⊗ Z) R` is `χ(z)²`
    set R' := ∑ j ∈ s, (z * j.1) ⊗ₜ[k] (Z * j.2) with hR'
    have hval : L R' = χ z * χ z := by
      rw [hR', map_sum]
      simp only [hL]
      have h := congrArg (LinearMap.mul' k k ∘ₗ TensorProduct.map t t)
        (hR.sum_mul_tmul_antipode_mul hs)
      simp only [map_sum, LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.mul'_apply,
        Algebra.TensorProduct.one_def] at h
      rw [show χ z * χ z = t 1 * t 1 by simp [ht], ← h, Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [antipode_mul_antidistrib, hSZ, ← mul_assoc, ← hz, ← hz (antipode k j.2), ht, ht,
        mul_assoc, mul_assoc]
    obtain ⟨P₀, hP₀⟩ :=
      LinearMap.exists_leftInverse_of_injective (LinearMap.range F).subtype
        (Submodule.ker_subtype _)
    let P : H →ₗ[k] H := (LinearMap.range F).subtype ∘ₗ P₀
    have hPfix : ∀ φ, P (F φ) = F φ := fun φ =>
      congrArg Subtype.val (LinearMap.congr_fun hP₀ ⟨F φ, LinearMap.mem_range_self _ _⟩)
    let b := Module.finBasis k H
    have hPR : P.lTensor H R' = R' := by
      have h : R' = ∑ n, b n ⊗ₜ[k] F (b.coord n) := by
        show _ = ∑ n, b n ⊗ₜ[k] ∑ i ∈ s, b.coord n (z * i.1) • (Z * i.2)
        simp only [TensorProduct.tmul_sum, TensorProduct.tmul_smul, TensorProduct.smul_tmul']
        rw [hR', Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← TensorProduct.sum_tmul]
        simp [b.sum_repr]
      conv_lhs => rw [h]
      conv_rhs => rw [h]
      simp [map_sum, hPfix]
    have h' : R' = ∑ n, (∑ j ∈ s, b.coord n (Z * j.2) • (z * j.1)) ⊗ₜ[k] b n := by
      simp only [TensorProduct.sum_tmul, TensorProduct.smul_tmul]
      rw [hR', Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← TensorProduct.tmul_sum]
      simp [b.sum_repr]
    have hzero : L R' = 0 := by
      rw [← hPR, h', map_sum, map_sum]
      refine Finset.sum_eq_zero fun n _ => ?_
      obtain ⟨φ, hφ⟩ := LinearMap.mem_range.1 (P₀ (b n)).2
      rw [LinearMap.lTensor_tmul]
      show L (_ ⊗ₜ[k] ((P₀ (b n)) : H)) = 0
      rw [← hφ]
      exact hvan φ _
    rw [hzero] at hval
    exact mul_ne_zero hz₀ hz₀ hval.symm
  -- the Nakayama automorphism on `e`
  set φ := (hχ.modularCharacter hne).toLinearMap ∘ₗ antipode k with hφ
  set r := hχ.modularRElement hne R with hr
  set u := drinfeldElement R with hu
  set w : H := ((hR.isUnit_drinfeldElement.unit⁻¹ : Hˣ) : H)
  have hwu : w * u = 1 := hR.isUnit_drinfeldElement.val_inv_mul
  have hr2 : antipode k (antipode k r) = r := by
    have hφS : ∀ x, φ (antipode k (antipode k x)) = φ x := fun x =>
      algHom_antipode_antipode (hχ.modularCharacter hne) (antipode k x)
    have h := congrArg (fun V => TensorProduct.rid k H (φ.lTensor H V)) hR.map_antipodeSq
    simp only [hs, map_sum, Algebra.TensorProduct.map_tmul, antipodeSq_apply,
      LinearMap.lTensor_tmul, TensorProduct.rid_tmul, hφS] at h
    rw [hr, IsLeftIntegral.modularRElement, rMatrixHit, ← hφ, hs]
    simpa [map_sum] using h
  have hur : u * r = r * u := by rw [hu, hR.drinfeldElement_mul, hr2]
  have hN : rightHit φ (antipode k (antipode k e)) =
      rMatrixHit ((χ ∘ₗ LinearMap.mulRight k u ∘ₗ LinearMap.mulLeft k w ∘ₗ
        LinearMap.mulLeft k r) ∘ₗ LinearMap.mulLeft k z) (tensorFlip k R) := by
    let C : H →ₗ[k] H := LinearMap.mulLeft k w ∘ₗ LinearMap.mulRight k u
    have hC : ∀ a, C (antipode k (antipode k a)) = a := fun a => by
      simp only [C, LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply]
      rw [hu, ← hR.drinfeldElement_mul, ← mul_assoc, ← hu, hwu, one_mul]
    have h1 : ∑ i ∈ s, i.1 ⊗ₜ[k] antipode k (antipode k i.2) = ∑ i ∈ s, C i.1 ⊗ₜ[k] i.2 := by
      have h := congrArg (C.rTensor H) hR.map_antipodeSq
      simp only [hs, map_sum, Algebra.TensorProduct.map_tmul, antipodeSq_apply,
        LinearMap.rTensor_tmul, hC] at h
      exact h
    have h2 := hR.lTensor_rightHit φ
    rw [show rMatrixHit φ R = r from rfl, hs, map_sum] at h2
    simp only [LinearMap.lTensor_tmul, Finset.mul_sum, Algebra.TensorProduct.tmul_mul_tmul,
      one_mul] at h2
    have h3 := congrArg ((TensorProduct.lid k H).toLinearMap ∘ₗ t.rTensor H ∘ₗ
        (rightHit φ).lTensor H) h1
    have h4 := congrArg ((TensorProduct.lid k H).toLinearMap ∘ₗ (t ∘ₗ C).rTensor H) h2
    simp only [map_sum, LinearMap.comp_apply, LinearMap.lTensor_tmul, LinearMap.rTensor_tmul,
      LinearEquiv.coe_coe, TensorProduct.lid_tmul] at h3 h4
    rw [he, hb, map_sum, map_sum, map_sum]
    simp only [map_smul]
    rw [h3, h4]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [C, t, LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply]
    congr 2
    simp only [← mul_assoc]
    rw [hz w, mul_assoc w z r, hz r, ← mul_assoc]
  have h := hχ.mul_comm_modularCharacter hne e (z * e)
  rw [hN, ← mul_assoc e, ← hz, mul_assoc z, mul_assoc z, hee, hconvt, mul_smul_comm, map_smul,
    mul_smul_comm, map_smul, smul_eq_mul, smul_eq_mul] at h
  have h' := mul_right_cancel₀ (b := χ (z * e)) hte h
  rw [h']
  simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply]
  congr 1
  rw [← hz r, ← mul_assoc, ← hz w, mul_assoc z w r, mul_assoc z, mul_assoc w, ← hur,
    ← mul_assoc w, hwu, one_mul]

/-- A left integral of a ribbon Hopf algebra that is non-zero at the ribbon element and at its
inverse is ad-invariant, and the Hopf algebra is unimodular. -/
theorem IsRibbonElement.isAdInvariant (hv : IsRibbonElement R v) (hχ : IsLeftIntegral χ)
    (hpos : χ v ≠ 0) (hneg : χ ((hv.isUnit.unit⁻¹ : Hˣ) : H) ≠ 0) : IsAdInvariant χ := by
  have hne : χ ≠ 0 := fun h => hpos (by simp [h])
  obtain ⟨z, hz, hz₀, hzl, hzr, hzg⟩ := hv.exists_central_mul_comul hχ hpos hneg
  refine hχ.isAdInvariant_of_apply_mul_modularRElement_ne_zero hne hv.isUniversalRMatrix hz ?_
  rwa [hχ.apply_mul_modularRElement hne hv.isUniversalRMatrix hz hz₀ hzl hzr hzg]

end Canon

end
