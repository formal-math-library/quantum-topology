import Canon.Other.Proofs.Lemmas.HopfAlgebra.AntipodeBijective
import Canon.Other.Proofs.Lemmas.HopfAlgebra.DrinfeldMap
import Canon.Other.Proofs.Lemmas.HopfAlgebra.RadfordGrouplike
import Canon.Other.Proofs.Lemmas.HopfAlgebra.Ribbon
import Canon.Other.Proofs.HopfAlgebra.Ribbon.Reverse

/-!
# Integrals of ribbon Hopf algebras

For a ribbon Hopf algebra with balanced element `G` and an ad-invariant left integral `χ` the
distinguished group-like element is `G⁻²`, `χ (G⁻² S x) = χ x`, and the Drinfeld map sends the
clasp functionals `χ (r ^ (±1) ·) ∘ S` to `χ(r ^ (±1)) r ^ (∓1)`. A factorizable Hopf algebra is
unimodular, and the values of a non-zero left integral at the powers `r ^ (±1)` are then not zero.

## Main results

* `Canon.IsFactorizable.isAdInvariant`: left integrals of a factorizable algebra are ad-invariant.
* `Canon.IsRibbonElement.apply_inv_sq_mul_antipode`: `χ (G⁻² S x) = χ x`.
* `Canon.IsRibbonElement.drinfeldMap_mulLeft_inv_comp_antipode`,
  `Canon.IsRibbonElement.drinfeldMap_mulLeft_comp_antipode`: the clasp identities.
* `Canon.IsRibbonElement.apply_ne_zero`, `Canon.IsRibbonElement.apply_inv_ne_zero`: the values at
  `r ^ (±1)`.
-/

noncomputable section

open scoped TensorProduct
open Coalgebra HopfAlgebra WithConv

namespace Canon

section CommRing

variable {k H : Type*} [CommRing k] [Ring H] [HopfAlgebra k H] {R : H ⊗[k] H} {v : H}

/-- An ad-invariant functional stays one after multiplication by a central element. -/
theorem IsAdInvariant.comp_mulLeft {χ : H →ₗ[k] k} (hχ : IsAdInvariant χ) {z : H}
    (hz : ∀ x, z * x = x * z) : IsAdInvariant (χ ∘ₗ LinearMap.mulLeft k z) :=
  isAdInvariant_of_mul_comm fun x y => by
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply]
    rw [← mul_assoc, hz x, mul_assoc, hχ.mul_comm, mul_assoc]

/-- The inverse of a ribbon element is central. -/
theorem IsRibbonElement.inv_mem_center (hv : IsRibbonElement R v) (x : H) :
    ((hv.isUnit.unit⁻¹ : Hˣ) : H) * x = x * ((hv.isUnit.unit⁻¹ : Hˣ) : H) :=
  hv.reverse.mem_center x

/-- `Δ(v⁻¹) = (v⁻¹ ⊗ v⁻¹) R₂₁ R`. -/
theorem IsRibbonElement.comul_inv (hv : IsRibbonElement R v) :
    comul (R := k) ((hv.isUnit.unit⁻¹ : Hˣ) : H) =
      (((hv.isUnit.unit⁻¹ : Hˣ) : H) ⊗ₜ[k] ((hv.isUnit.unit⁻¹ : Hˣ) : H)) * monodromy R := by
  refine (left_inv_eq_right_inv (a := comul (R := k) v) ?_ ?_).symm
  · rw [mul_assoc, hv.monodromy_mul_comul, Algebra.TensorProduct.tmul_mul_tmul,
      hv.isUnit.val_inv_mul, Algebra.TensorProduct.one_def]
  · rw [← Bialgebra.comul_mul, hv.isUnit.mul_val_inv, Bialgebra.comul_one]

/-- A right integral `ρ` has `(ρ (v⁻¹ ·) ⊗ id)(R₂₁ R) = ρ(v⁻¹) v`. -/
theorem IsRightIntegral.drinfeldMap_mulLeft_inv {ρ : H →ₗ[k] k} (hρ : IsRightIntegral ρ)
    (hv : IsRibbonElement R v) :
    drinfeldMap R (ρ ∘ₗ LinearMap.mulLeft k ((hv.isUnit.unit⁻¹ : Hˣ) : H)) =
      ρ ((hv.isUnit.unit⁻¹ : Hˣ) : H) • v := by
  set w : H := ((hv.isUnit.unit⁻¹ : Hˣ) : H)
  have h : w * drinfeldMap R (ρ ∘ₗ LinearMap.mulLeft k w) = ρ w • (1 : H) := by
    rw [← hρ w, hv.comul_inv]
    show w * (TensorProduct.lid k H ((ρ ∘ₗ LinearMap.mulLeft k w).rTensor H (monodromy R))) = _
    generalize monodromy R = z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [w]
    | add a b ha hb => simp only [map_add, mul_add, ha, hb]
  calc _ = v * (w * drinfeldMap R (ρ ∘ₗ LinearMap.mulLeft k w)) := by
        rw [← mul_assoc, hv.isUnit.mul_val_inv, one_mul]
    _ = _ := by rw [h, mul_smul_comm, mul_one]

end CommRing

section Field

variable {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
  {R : H ⊗[k] H} {v : H} {χ : H →ₗ[k] k}

/-- A left integral composed with the antipode is a right integral. -/
theorem IsLeftIntegral.comp_antipode (hχ : IsLeftIntegral χ) :
    IsRightIntegral (χ ∘ₗ antipode k) := fun x => by
  apply (antipode_bijective (k := k) (H := H)).1
  have h := hχ (antipode k x)
  rw [comul_antipode] at h
  simp only [LinearMap.comp_apply, map_smul, antipode_one]
  refine Eq.trans ?_ h
  generalize comul (R := k) x = z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp [tensorFlip]
  | add a b ha hb => simp only [map_add, ha, hb]

/-- A right integral composed with the antipode is a left integral. -/
theorem IsRightIntegral.comp_antipode {ρ : H →ₗ[k] k} (hρ : IsRightIntegral ρ) :
    IsLeftIntegral (ρ ∘ₗ antipode k) := fun x => by
  apply (antipode_bijective (k := k) (H := H)).1
  have h := hρ (antipode k x)
  rw [comul_antipode] at h
  simp only [LinearMap.comp_apply, map_smul, antipode_one]
  refine Eq.trans ?_ h
  generalize comul (R := k) x = z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp [tensorFlip]
  | add a b ha hb => simp only [map_add, ha, hb]

/-- The antipode of the integral element is its right hit by the modular character. -/
theorem IsLeftIntegral.antipode_integralElement (hχ : IsLeftIntegral χ) (hne : χ ≠ 0) :
    antipode k (hχ.integralElement hne) =
      rightHit (hχ.modularCharacter hne).toLinearMap (hχ.integralElement hne) := by
  have h := hχ.antipode_rightHit_mulRight (hχ.integralElement hne) (hχ.integralElement hne)
  rw [show χ ∘ₗ LinearMap.mulRight k (hχ.integralElement hne) = counit from
    LinearMap.ext (hχ.apply_mul_integralElement hne), rightHit_counit] at h
  exact h

/-- A factorizable Hopf algebra is unimodular: its left integrals are ad-invariant. -/
theorem IsFactorizable.isAdInvariant (hR : IsFactorizable R) (hχ : IsLeftIntegral χ) :
    IsAdInvariant χ := by
  by_cases hne : χ = 0
  · subst hne
    exact fun h x => by simp
  refine (hχ.isAdInvariant_iff_modularCharacter hne).2 fun h => ?_
  exact LinearMap.congr_fun (hR.bijective.1
    ((hR.isUniversalRMatrix.drinfeldMap_modularCharacter hχ hne).trans
      (drinfeldMap_counit hR.isUniversalRMatrix).symm)) h

namespace IsRibbonElement

variable (hv : IsRibbonElement R v) (hχ : IsLeftIntegral χ) (had : IsAdInvariant χ)

include hv hχ had

/-- The distinguished group-like element of a unimodular ribbon Hopf algebra is `G⁻²`. -/
theorem leftHit_eq (x : H) :
    leftHit χ x =
      χ x • (antipode k (balancedElement hv) * antipode k (balancedElement hv)) := by
  by_cases hne : χ = 0
  · subst hne
    simp [leftHit]
  rw [hv.isUniversalRMatrix.leftHit_integral hχ hne]
  congr 1
  have hα := (hχ.isAdInvariant_iff_modularCharacter hne).1 had
  obtain ⟨s, hs⟩ := exists_sum_tmul R
  have hr : hχ.modularRElement hne R = 1 := by
    refine Eq.trans ?_ (hv.isUniversalRMatrix.sum_counit_smul_fst hs)
    simp [IsLeftIntegral.modularRElement, rMatrixHit, hs, map_sum, hα]
  have hg := (isPivotalElement_balancedElement hv).isGroupLikeElem
  set G := balancedElement hv
  set w : H := ((hv.isUnit.unit⁻¹ : Hˣ) : H)
  have hu : drinfeldElement R = G * v := (balancedElement_mul_ribbon hv).symm
  have hwu : ((hv.isUniversalRMatrix.isUnit_drinfeldElement.unit⁻¹ : Hˣ) : H) =
      w * antipode k G := by
    refine left_inv_eq_right_inv
      hv.isUniversalRMatrix.isUnit_drinfeldElement.val_inv_mul ?_
    rw [hu, mul_assoc, ← mul_assoc v, hv.isUnit.mul_val_inv, one_mul, hg.mul_antipode_cancel]
  rw [hr, one_mul, hwu, hu, antipode_mul_antidistrib, hv.antipode_eq, hv.mem_center, mul_assoc,
    ← mul_assoc v, hv.isUnit.mul_val_inv, one_mul]

/-- `χ (G⁻² S x) = χ x` for an ad-invariant left integral. -/
theorem apply_inv_sq_mul_antipode (x : H) :
    χ (antipode k (balancedElement hv) * antipode k (balancedElement hv) * antipode k x) =
      χ x := by
  by_cases hne : χ = 0
  · simp [hne]
  set p := antipode k (balancedElement hv) * antipode k (balancedElement hv) with hp
  have hG := (isPivotalElement_balancedElement hv).isGroupLikeElem.antipode
  have hpg : IsGroupLikeElem k p := hG.mul hG
  let μ : H →ₗ[k] k := χ ∘ₗ LinearMap.mulLeft k p ∘ₗ antipode k
  have hμ : IsLeftIntegral μ := fun y => by
    apply (antipode_bijective (k := k) (H := H)).1
    have hpu : IsUnit p := hpg.isUnit
    apply hpu.mul_right_injective
    have h := hv.leftHit_eq hχ had (p * antipode k y)
    rw [← hp] at h
    simp only [map_smul, antipode_one, mul_smul_comm, mul_one]
    refine Eq.trans ?_ h
    rw [leftHit, LinearMap.comp_apply, LinearMap.comp_apply, Bialgebra.comul_mul,
      hpg.comul_eq_tmul_self, comul_antipode]
    generalize comul (R := k) y = z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [μ, tensorFlip]
    | add a b ha hb => simp only [map_add, mul_add, ha, hb]
  obtain ⟨a, ha⟩ := hχ.exists_eq_smul hne hμ
  have hΛ := hχ.apply_mul_integralElement hne 1
  rw [one_mul, Bialgebra.counit_one] at hΛ
  have hα : (hχ.modularCharacter hne).toLinearMap = counit :=
    LinearMap.ext ((hχ.isAdInvariant_iff_modularCharacter hne).1 had)
  have h1 : μ (hχ.integralElement hne) = 1 := by
    simp only [μ, LinearMap.comp_apply, LinearMap.mulLeft_apply]
    rw [hχ.antipode_integralElement hne, hα, rightHit_counit, hχ.apply_mul_integralElement,
      hpg.counit_eq_one]
  rw [ha, LinearMap.smul_apply, hΛ, smul_eq_mul, mul_one] at h1
  have h2 := LinearMap.congr_fun ha x
  rw [h1, one_smul] at h2
  exact h2

/-- `χ (S x) = χ (x G⁻²)` for an ad-invariant left integral. -/
theorem apply_antipode (x : H) :
    χ (antipode k x) =
      χ (x * (antipode k (balancedElement hv) * antipode k (balancedElement hv))) := by
  set G := balancedElement hv
  have hg : IsGroupLikeElem k (antipode k G) :=
    (isPivotalElement_balancedElement hv).isGroupLikeElem.antipode
  rw [← hv.apply_inv_sq_mul_antipode hχ had (x * _), antipode_mul_antidistrib, ← mul_assoc,
    (hg.mul hg).mul_antipode_cancel, one_mul]

omit had in
/-- The clasp identity of the negative sign: `χ (r⁻¹ ·) ∘ S` goes to `χ(r⁻¹) r`. -/
theorem drinfeldMap_mulLeft_inv_comp_antipode :
    drinfeldMap R ((χ ∘ₗ LinearMap.mulLeft k ((hv.isUnit.unit⁻¹ : Hˣ) : H)) ∘ₗ antipode k) =
      χ ((hv.isUnit.unit⁻¹ : Hˣ) : H) • v := by
  set w : H := ((hv.isUnit.unit⁻¹ : Hˣ) : H)
  have hSw : antipode k w = w := hv.reverse.antipode_eq
  have e : (χ ∘ₗ LinearMap.mulLeft k w) ∘ₗ antipode k =
      (χ ∘ₗ antipode k) ∘ₗ LinearMap.mulLeft k w := LinearMap.ext fun x => by
    simp [antipode_mul_antidistrib, hSw, hv.inv_mem_center, w]
  rw [e, hχ.comp_antipode.drinfeldMap_mulLeft_inv hv, LinearMap.comp_apply, hSw]

/-- The clasp identity of the positive sign: `χ (r ·) ∘ S` goes to `χ(r) r⁻¹`. -/
theorem drinfeldMap_mulLeft_comp_antipode :
    drinfeldMap R ((χ ∘ₗ LinearMap.mulLeft k v) ∘ₗ antipode k) =
      χ v • ((hv.isUnit.unit⁻¹ : Hˣ) : H) := by
  set w : H := ((hv.isUnit.unit⁻¹ : Hˣ) : H)
  set G := balancedElement hv
  have hpiv := isPivotalElement_balancedElement hv
  set p := antipode k G * antipode k G with hp
  have hpg : IsGroupLikeElem k p :=
    hpiv.isGroupLikeElem.antipode.mul hpiv.isGroupLikeElem.antipode
  have hR := hv.isUniversalRMatrix
  obtain ⟨s, hs⟩ := exists_sum_tmul R
  set f := χ ∘ₗ LinearMap.mulLeft k v
  have hf : IsAdInvariant f := had.comp_mulLeft hv.mem_center
  -- `f (G⁻² S x) = f x`, and `f (G⁻² S² (b) z) = f (G⁻² z b)`
  have hfp : ∀ x, f (p * antipode k x) = f x := fun x => by
    simp only [f, LinearMap.comp_apply, LinearMap.mulLeft_apply]
    rw [← hv.apply_inv_sq_mul_antipode hχ had (v * x), antipode_mul_antidistrib, hv.antipode_eq,
      ← hp, ← mul_assoc p, hv.mem_center]
  have hcyc : ∀ b z, f (p * (antipode k (antipode k b) * z)) = f (p * (z * b)) := fun b z => by
    have hb : antipode k G * antipode k (antipode k b) = b * antipode k G := by
      apply hpiv.isGroupLikeElem.isUnit.mul_right_injective
      show G * _ = G * _
      rw [← mul_assoc, hpiv.isGroupLikeElem.mul_antipode_cancel, one_mul, ← mul_assoc, hpiv.mul_eq,
        mul_assoc, hpiv.isGroupLikeElem.mul_antipode_cancel, mul_one]
    have h := congrArg hf.onCoinvariants
      (universalQuantumTrace_cyclic hpiv b (antipode k G * z))
    simp only [IsAdInvariant.onCoinvariants_apply] at h
    rw [hp]
    simp only [mul_assoc]
    rw [← mul_assoc (antipode k G) (antipode k (antipode k b)), hb, mul_assoc, h]
    simp only [mul_assoc]
    rfl
  -- the contraction of the reverse monodromy with `f (G⁻² ·)`
  have hX : drinfeldMap hR.reverseElement (f ∘ₗ LinearMap.mulLeft k p) = f p • w := by
    have hc : comul (R := k) v = (v ⊗ₜ[k] v) * monodromy hR.reverseElement := by
      have hinv : ((hv.reverse.isUnit.unit⁻¹ : Hˣ) : H) = v :=
        left_inv_eq_right_inv hv.reverse.isUnit.val_inv_mul hv.isUnit.val_inv_mul
      have h := hv.reverse.comul_inv
      rwa [hinv] at h
    have h := hv.leftHit_eq hχ had (p * v)
    rw [← hp, leftHit, LinearMap.comp_apply, LinearMap.comp_apply, Bialgebra.comul_mul,
      hpg.comul_eq_tmul_self, hc] at h
    have h' : p * v * drinfeldMap hR.reverseElement (f ∘ₗ LinearMap.mulLeft k p) =
        χ (p * v) • p := by
      refine Eq.trans ?_ h
      show p * v * (TensorProduct.lid k H ((f ∘ₗ LinearMap.mulLeft k p).rTensor H
        (monodromy hR.reverseElement))) = _
      generalize monodromy hR.reverseElement = z
      induction z using TensorProduct.induction_on with
      | zero => simp
      | tmul a b =>
        simp [f, mul_assoc]
        congr 1
        rw [← mul_assoc v, hv.mem_center, mul_assoc]
      | add a b ha hb => simp only [map_add, mul_add, ha, hb]
    apply (hpg.isUnit.mul hv.isUnit).mul_right_injective
    simp only [h']
    rw [mul_smul_comm, mul_assoc p v w, hv.isUnit.mul_val_inv, mul_one]
    simp [f, hv.mem_center]
  -- the contraction of the monodromy with `f` in its second leg
  have hB : TensorProduct.rid k H (f.lTensor H (monodromy R)) = f p • w := by
    rw [← hX]
    have e1 : TensorProduct.rid k H (f.lTensor H (monodromy R)) =
        ∑ i ∈ s, ∑ j ∈ s, f (p * (antipode k j.2 * antipode k i.1)) • (i.2 * j.1) := by
      simp only [← antipode_mul_antidistrib, hfp]
      simp [monodromy, hs, tensorFlip, map_sum, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_comm
    have e2 : ∀ i : H × H, ∑ j ∈ s, f (p * (antipode k j.2 * antipode k i.1)) • (i.2 * j.1) =
        ∑ j ∈ s, f (p * (antipode k i.1 * j.2)) • (i.2 * antipode k j.1) := fun i => by
      let F : H ⊗[k] H →ₗ[k] H := (TensorProduct.rid k H).toLinearMap ∘ₗ
        TensorProduct.map (LinearMap.mulLeft k i.2)
          (f ∘ₗ LinearMap.mulLeft k p ∘ₗ LinearMap.mulRight k (antipode k i.1) ∘ₗ antipode k)
      have h := hR.map_sum_antipode F hs
      simp only [F, LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.map_tmul,
        LinearMap.mulLeft_apply, LinearMap.mulRight_apply, TensorProduct.rid_tmul] at h
      rw [← h]
      simp only [hcyc]
    rw [e1, Finset.sum_congr rfl fun i _ => e2 i, IsUniversalRMatrix.reverseElement,
      hR.inv_eq_antipode_rTensor]
    simp [drinfeldMap, monodromy, hs, tensorFlip, map_sum, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_comm
  have hd : f p = χ v := by
    have h := hfp 1
    rw [antipode_one, mul_one] at h
    simpa [f] using h
  rw [hd] at hB
  apply hR.antipode_bijective.1
  rw [map_smul, show antipode k w = w from hv.reverse.antipode_eq, ← hB]
  -- move both antipodes onto the R-matrices
  have e3 : antipode k (drinfeldMap R (f ∘ₗ antipode k)) =
      ∑ i ∈ s, ∑ j ∈ s,
        f (antipode k j.1 * antipode k i.2) • (antipode k j.2 * antipode k i.1) := by
    simp [drinfeldMap, monodromy, hs, tensorFlip, map_sum, Finset.sum_mul, Finset.mul_sum,
      antipode_mul_antidistrib]
    exact Finset.sum_comm
  have e4 : ∀ i : H × H,
      ∑ j ∈ s, f (antipode k j.1 * antipode k i.2) • (antipode k j.2 * antipode k i.1) =
        ∑ j ∈ s, f (j.1 * antipode k i.2) • (j.2 * antipode k i.1) := fun i => by
    have h := hR.map_sum_antipode ((TensorProduct.lid k H).toLinearMap ∘ₗ
      TensorProduct.map (f ∘ₗ LinearMap.mulRight k (antipode k i.2))
        (LinearMap.mulRight k (antipode k i.1))) hs
    simpa using h
  have e5 : ∀ j : H × H,
      ∑ i ∈ s, f (j.1 * antipode k i.2) • (j.2 * antipode k i.1) =
        ∑ i ∈ s, f (j.1 * i.2) • (j.2 * i.1) := fun j => by
    have h := hR.map_sum_antipode ((TensorProduct.rid k H).toLinearMap ∘ₗ
      TensorProduct.map (LinearMap.mulLeft k j.2) (f ∘ₗ LinearMap.mulLeft k j.1)) hs
    simpa using h
  rw [e3, Finset.sum_congr rfl fun i _ => e4 i, Finset.sum_comm,
    Finset.sum_congr rfl fun j _ => e5 j]
  simp [monodromy, hs, tensorFlip, map_sum, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_comm

omit had in
/-- In a factorizable ribbon Hopf algebra a non-zero left integral is non-zero at `r⁻¹`. -/
theorem apply_inv_ne_zero (hR : IsFactorizable R) (hne : χ ≠ 0) :
    χ ((hv.isUnit.unit⁻¹ : Hˣ) : H) ≠ 0 := fun h0 => hne <| by
  have h := hv.drinfeldMap_mulLeft_inv_comp_antipode hχ
  rw [h0, zero_smul, ← map_zero (drinfeldMap R)] at h
  refine LinearMap.ext fun y => ?_
  obtain ⟨x, hx⟩ := (antipode_bijective (k := k) (H := H)).2 (v * y)
  have := LinearMap.congr_fun (hR.bijective.1 h) x
  rwa [LinearMap.comp_apply, hx, LinearMap.comp_apply, LinearMap.mulLeft_apply, ← mul_assoc,
    hv.isUnit.val_inv_mul, one_mul] at this

omit had in
/-- In a factorizable ribbon Hopf algebra a non-zero left integral is non-zero at `r`. -/
theorem apply_ne_zero (hR : IsFactorizable R) (hne : χ ≠ 0) : χ v ≠ 0 := fun h0 => hne <| by
  have h := hv.drinfeldMap_mulLeft_comp_antipode hχ (hR.isAdInvariant hχ)
  rw [h0, zero_smul, ← map_zero (drinfeldMap R)] at h
  refine LinearMap.ext fun y => ?_
  obtain ⟨x, hx⟩ :=
    (antipode_bijective (k := k) (H := H)).2 (((hv.isUnit.unit⁻¹ : Hˣ) : H) * y)
  have := LinearMap.congr_fun (hR.bijective.1 h) x
  rwa [LinearMap.comp_apply, hx, LinearMap.comp_apply, LinearMap.mulLeft_apply, ← mul_assoc,
    hv.isUnit.mul_val_inv, one_mul] at this

end IsRibbonElement

end Field

end Canon

end
