import Canon.Other.Proofs.HopfAlgebra.Ribbon.Reverse
import Canon.Other.Proofs.Lemmas.HopfAlgebra.Ribbon

/-!
# Identities of an R-matrix behind slides and kinks

The products of legs of two copies of an R-matrix that a strand picks up when it passes an
extremum cancel, the R-matrix satisfies the Yang–Baxter equation, and the two ways of closing a
kink with the balanced element agree.
-/

open scoped TensorProduct
open Coalgebra HopfAlgebra

namespace Canon

variable {k H : Type*} [CommRing k] [Ring H] [HopfAlgebra k H] {R : H ⊗[k] H}

namespace IsUniversalRMatrix

variable (hR : IsUniversalRMatrix R) {s : Finset (H × H)}

include hR

/-- The Yang–Baxter equation `R₁₂ R₁₃ R₂₃ = R₂₃ R₁₃ R₁₂`. -/
lemma yangBaxter :
    tensorLeg12 k R * tensorLeg13 k R * tensorLeg23 k R =
      tensorLeg23 k R * tensorLeg13 k R * tensorLeg12 k R := by
  have hflip : ∀ x : H, tensorFlip k (comul x) * R = R * comul x := hR.flip_comul_mul
  let T : H ⊗[k] (H ⊗[k] H) →ₐ[k] H ⊗[k] (H ⊗[k] H) :=
    (Algebra.TensorProduct.map (AlgHom.id k H) (tensorFlip (H := H) k).toAlgHom)
  have h₁ : ((Algebra.TensorProduct.map (AlgHom.id k H) (Bialgebra.comulAlgHom k H)) R) =
      tensorLeg13 k R * tensorLeg12 k R := hR.comul_lTensor
  have hL : ∀ z : H ⊗[k] H, T (tensorLeg12 k z) = tensorLeg13 k z ∧
      T (tensorLeg13 k z) = tensorLeg12 k z := fun z => by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [T, tensorLeg12, tensorLeg13, tensorFlip]
    | add x y hx hy => simp [map_add, hx.1, hx.2, hy.1, hy.2]
  have h₂ : T ((Algebra.TensorProduct.map (AlgHom.id k H) (Bialgebra.comulAlgHom k H)) R) =
      tensorLeg12 k R * tensorLeg13 k R := by
    rw [h₁, map_mul, (hL R).1, (hL R).2]
  have key : ∀ z : H ⊗[k] H,
      T ((Algebra.TensorProduct.map (AlgHom.id k H) (Bialgebra.comulAlgHom k H)) z) *
          tensorLeg23 k R =
        tensorLeg23 k R *
          (Algebra.TensorProduct.map (AlgHom.id k H) (Bialgebra.comulAlgHom k H)) z := fun z => by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [T, tensorLeg23, hflip]
    | add x y hx hy => simp only [map_add, add_mul, mul_add, hx, hy]
  have e := key R
  rw [h₂, h₁, ← mul_assoc] at e
  exact e

/-- `∑ S(aᵢ) aⱼ ⊗ bᵢ bⱼ = 1`. -/
lemma sum_antipode_mul_tmul_mul (hs : R = ∑ i ∈ s, i.1 ⊗ₜ[k] i.2) :
    ∑ i ∈ s, ∑ j ∈ s, (antipode k i.1 * j.1) ⊗ₜ[k] (i.2 * j.2) = 1 := by
  have h := hR.antipode_rTensor_mul
  rw [hs] at h
  simpa [Finset.sum_mul_sum] using h

/-- `∑ aᵢ S(aⱼ) ⊗ bᵢ bⱼ = 1`. -/
lemma sum_mul_antipode_tmul_mul (hs : R = ∑ i ∈ s, i.1 ⊗ₜ[k] i.2) :
    ∑ i ∈ s, ∑ j ∈ s, (i.1 * antipode k j.1) ⊗ₜ[k] (i.2 * j.2) = 1 := by
  have h := hR.mul_antipode_rTensor
  rw [hs] at h
  simpa [Finset.sum_mul_sum] using h

/-- `(a, b) ↦ b S²(a)` on the R-matrix is a left inverse of the Drinfeld element. -/
lemma sum_mul_drinfeldElement (hs : R = ∑ i ∈ s, i.1 ⊗ₜ[k] i.2) :
    (∑ i ∈ s, i.2 * antipode k (antipode k i.1)) * drinfeldElement R = 1 := by
  let f : H ⊗[k] (H ⊗[k] H) →ₗ[k] H :=
    LinearMap.mul' k H ∘ₗ (TensorProduct.comm k H H).toLinearMap ∘ₗ
      (LinearMap.mul' k H ∘ₗ (antipode k).lTensor H).lTensor H
  have h := congrArg f (hR.sum_tmul_comul hs)
  simp [f, map_sum, ← Algebra.smul_def] at h
  rw [hR.sum_counit_smul_fst hs] at h
  calc _ = ∑ i ∈ s, i.2 * drinfeldElement R * i.1 := by
        simp [Finset.sum_mul, mul_assoc, ← hR.drinfeldElement_mul]
    _ = ∑ i ∈ s, ∑ j ∈ s, i.2 * antipode k j.2 * (j.1 * i.1) := by
        rw [hs, drinfeldElement_sum]; simp [Finset.sum_mul, Finset.mul_sum, mul_assoc]
    _ = 1 := by rw [Finset.sum_comm]; exact h.symm

end IsUniversalRMatrix

namespace IsRibbonElement

variable {v : H} (hv : IsRibbonElement R v)

/-- The reverse structure has the same balanced element. -/
theorem balancedElement_reverse :
    balancedElement hv.reverse = balancedElement hv := by
  have hR := hv.isUniversalRMatrix
  have hg := isPivotalElement_balancedElement hv
  set g := balancedElement hv
  have h1 : drinfeldElement hR.reverseElement * (v * antipode k g) = 1 := by
    have h := hR.drinfeldElement_reverse
    rw [← balancedElement_mul_ribbon hv, antipode_mul_antidistrib, hv.antipode_eq] at h
    exact h
  have h2 : drinfeldElement hR.reverseElement * v = g := by
    calc _ = drinfeldElement hR.reverseElement * v * (antipode k g * g) := by
          rw [hg.isGroupLikeElem.antipode_mul_cancel, mul_one]
      _ = g := by rw [← mul_assoc, mul_assoc _ v, h1, one_mul]
  change drinfeldElement hR.reverseElement * _ = g
  rw [← h2]
  congr 1
  exact Units.inv_eq_of_mul_eq_one_right hv.isUnit.val_inv_mul

include hv

/-- A kink is the inverse of the ribbon element: `∑ bᵢ G aᵢ = v⁻¹`. -/
theorem sum_mul_balancedElement_mul {s : Finset (H × H)}
    (hs : R = ∑ i ∈ s, i.1 ⊗ₜ[k] i.2) :
    ∑ i ∈ s, i.2 * balancedElement hv * i.1 = ((hv.isUnit.unit⁻¹ : Hˣ) : H) := by
  refine left_inv_eq_right_inv ?_ hv.isUnit.mul_val_inv
  have hmove : ∀ x, balancedElement hv * x = antipode k (antipode k x) * balancedElement hv :=
    (isPivotalElement_balancedElement hv).mul_eq
  calc (∑ i ∈ s, i.2 * balancedElement hv * i.1) * v
      = (∑ i ∈ s, i.2 * antipode k (antipode k i.1)) * (balancedElement hv * v) := by
        simp [Finset.sum_mul, mul_assoc, hmove]
    _ = 1 := by
        rw [balancedElement_mul_ribbon hv, hv.isUniversalRMatrix.sum_mul_drinfeldElement hs]

/-- A kink closed on either side gives the same element: `∑ bᵢ G aᵢ = ∑ aᵢ G⁻¹ bᵢ`. -/
theorem sum_kink_eq {s : Finset (H × H)} (hs : R = ∑ i ∈ s, i.1 ⊗ₜ[k] i.2) :
    ∑ i ∈ s, i.2 * balancedElement hv * i.1 =
      ∑ i ∈ s, i.1 * antipode k (balancedElement hv) * i.2 := by
  have hR := hv.isUniversalRMatrix
  have hg := isPivotalElement_balancedElement hv
  set g := balancedElement hv with hgdef
  have hgS : g * antipode k g = 1 := hg.isGroupLikeElem.mul_antipode_cancel
  have hSg : antipode k g * g = 1 := hg.isGroupLikeElem.antipode_mul_cancel
  have hmove : ∀ x, g * x = antipode k (antipode k x) * g := hg.mul_eq
  have hmove' : ∀ x, x * antipode k g = antipode k g * antipode k (antipode k x) := fun x => by
    calc x * antipode k g = antipode k g * (g * x) * antipode k g := by
          rw [← mul_assoc (antipode k g) g, hSg, one_mul]
      _ = _ := by rw [hmove, mul_assoc, mul_assoc, hgS, mul_one]
  have hvi : ∀ y, y * v = 1 → y = ((hv.isUnit.unit⁻¹ : Hˣ) : H) := fun y h =>
    left_inv_eq_right_inv h hv.isUnit.mul_val_inv
  rw [hv.sum_mul_balancedElement_mul hs]
  symm
  apply hvi
  have hu' : drinfeldElement hR.reverseElement =
      ∑ i ∈ s, antipode k (antipode k i.1) * i.2 := by
    rw [IsUniversalRMatrix.reverseElement, hR.inv_eq_antipode_rTensor]
    simp [hs, drinfeldElement, tensorFlip, map_sum]
  have hB : ∑ i ∈ s, i.1 * antipode k g * i.2 =
      antipode k g * drinfeldElement hR.reverseElement := by
    simp [hu', Finset.mul_sum, hmove', mul_assoc]
  have hrev : drinfeldElement hR.reverseElement * v = g := by
    have h := balancedElement_mul_ribbon hv.reverse
    rw [balancedElement_reverse hv] at h
    rw [← h, mul_assoc, hv.isUnit.val_inv_mul, mul_one]
  rw [hB, mul_assoc, hrev, hSg]

end IsRibbonElement

end Canon
