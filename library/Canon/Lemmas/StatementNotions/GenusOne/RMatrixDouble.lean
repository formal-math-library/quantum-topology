/-
The double braiding of an R-matrix with one leg on an object.
-/
import Canon.Lemmas.Hopf.Antipode
import Canon.Lemmas.StatementNotions.GenusOne.RMatrixLegs

/-!
# The double braiding of an R-matrix with one leg on an object

Let `L` and `L'` be the two elements of `E ⊗ H` that an R-matrix gives on an object.  The antipode
on the second leg of the double braiding `L' L`, moved over by the opposite coproduct, is the
conjugate of an element of `E`.

## Main results

* `StatementNotions.GenusOne.IsRMatrixOn.mul_mul_eq`: `L' Φ(L' L) L = t ⊗ 1` for the map
  `Φ(x ⊗ u) = (x ⊗ 1) Δᵒᵖ(S u)` and `t` the contraction of `L' L`.
-/

open TensorProduct Coalgebra HopfAlgebra
open Algebra.TensorProduct (includeLeft includeRight)

noncomputable section

namespace StatementNotions.GenusOne

variable {k E H M : Type*} [CommRing k] [Ring E] [Algebra k E] [Ring H] [HopfAlgebra k H]
  [AddCommGroup M] [Module k M]

variable (k E H) in
/-- The counit on the first of two legs undoes the coproduct. -/
theorem exists_counit_first : ∃ π : E ⊗[k] (H ⊗[k] H) →ₐ[k] E ⊗[k] H,
    (∀ X, π (secondLeg E (Bialgebra.comulAlgHom k H) X) = X) ∧
      (∀ X, π (secondLeg E includeRight X) = X) ∧ ∀ X, π (secondLeg E includeLeft X) =
        secondLeg E ((Algebra.ofId k H).comp (Bialgebra.counitAlgHom k H)) X := by
  set π : H ⊗[k] H →ₐ[k] H := (Algebra.TensorProduct.lid k H).toAlgHom.comp
    (Algebra.TensorProduct.map (Bialgebra.counitAlgHom k H) (.id k H))
  have h (f : H →ₐ[k] H ⊗[k] H) (X : E ⊗[k] H) :
      secondLeg E π (secondLeg E f X) = secondLeg E (π.comp f) X :=
    (AlgHom.congr_fun (Algebra.TensorProduct.map_id_comp π f) X).symm
  have h' (X : E ⊗[k] H) : secondLeg E (.id k H) X = X :=
    AlgHom.congr_fun Algebra.TensorProduct.map_id X
  refine ⟨secondLeg E π, fun X ↦ ?_, fun X ↦ ?_, fun X ↦ ?_⟩
  · have h1 : π.comp (Bialgebra.comulAlgHom k H) = .id k H := by
      ext u
      have h2 := congr(TensorProduct.lid k H $(rTensor_counit_comul (R := k) u))
      simpa [LinearMap.rTensor] using! h2
    rw [h, h1, h']
  · have h1 : π.comp includeRight = .id k H := by
      ext u
      simp [π]
    rw [h, h1, h']
  · have h1 : π.comp includeLeft = (Algebra.ofId k H).comp (Bialgebra.counitAlgHom k H) := by
      ext u
      simp [π, Algebra.ofId_apply, Algebra.algebraMap_eq_smul_one]
    rw [h, h1]

/-- The map `x ⊗ u ↦ (x ⊗ 1) z g(u)`. -/
def mulLegs (z : E ⊗[k] H) (g : M →ₗ[k] E ⊗[k] H) : E ⊗[k] M →ₗ[k] E ⊗[k] H :=
  LinearMap.mul' k _ ∘ₗ
    TensorProduct.map (LinearMap.mulRight k z ∘ₗ includeLeft.toLinearMap) g

/-- The value on a pure tensor. -/
@[simp]
theorem mulLegs_tmul (z : E ⊗[k] H) (g : M →ₗ[k] E ⊗[k] H) (x : E) (m : M) :
    mulLegs z g (x ⊗ₜ m) = (x ⊗ₜ 1) * z * g m := by
  simp [mulLegs]

/-- An algebra map after the antipode takes a product to an iterated product of legs. -/
theorem mulLegs_mul (f : H →ₐ[k] E ⊗[k] H) (X Y : E ⊗[k] H) :
    mulLegs 1 (f.toLinearMap ∘ₗ antipode k) (X * Y) =
      mulLegs (mulLegs 1 (f.toLinearMap ∘ₗ antipode k) Y) (f.toLinearMap ∘ₗ antipode k) X := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => rw [add_mul, map_add, map_add, ha, hb]
  | tmul x u =>
    rw [mulLegs_tmul]
    induction Y using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => rw [mul_add, map_add, map_add, ha, hb, mul_add, add_mul]
    | tmul y v =>
      simp [antipode_mul_antidistrib, mul_assoc, ← mul_assoc (x ⊗ₜ[k] (1 : H)) (y ⊗ₜ 1)]

variable {ρ : H →ₐ[k] E} {L L' : E ⊗[k] H}

/-- The contraction is a product of legs. -/
theorem mulLegs_includeLeft (X : E ⊗[k] H) :
    mulLegs 1 ((includeLeft.comp ρ).toLinearMap ∘ₗ antipode k) X =
      contractLegs ρ X ⊗ₜ (1 : H) := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => rw [map_add, ha, hb, map_add, add_tmul]
  | tmul x u => simp [contractLegs]

variable (ρ) in
/-- The map `u ⊗ v ↦ ρ(S v) ⊗ S u`. -/
def flipAntipode : H ⊗[k] H →ₗ[k] E ⊗[k] H :=
  TensorProduct.map (ρ.toLinearMap ∘ₗ antipode k) (antipode k) ∘ₗ
    (TensorProduct.comm k H H).toLinearMap

/-- The coproduct after the antipode. -/
theorem mulLegs_firstLeg (z X : E ⊗[k] H) :
    mulLegs z ((firstLeg ρ).toLinearMap ∘ₗ antipode k) X =
      mulLegs z (flipAntipode ρ) (secondLeg E (Bialgebra.comulAlgHom k H) X) := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => rw [map_add, ha, hb, map_add, map_add]
  | tmul x u =>
    have h : firstLeg ρ (antipode k u) = flipAntipode ρ (comul u) := by
      rw [flipAntipode, firstLeg, AlgHom.comp_apply, Bialgebra.comulAlgHom_apply,
        Hopf.comul_antipode, LinearMap.comp_apply, LinearEquiv.coe_coe]
      generalize TensorProduct.comm k H H (comul u) = Y
      induction Y using TensorProduct.induction_on with
      | zero => simp
      | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
      | tmul a b => simp
    simp [h]

/-- The counit on the second leg of `L` is `1`. -/
theorem IsRMatrixOn.counit_lower (h : IsRMatrixOn ρ L L') :
    secondLeg E ((Algebra.ofId k H).comp (Bialgebra.counitAlgHom k H)) L = 1 := by
  obtain ⟨π, h1, h2, h3⟩ := exists_counit_first k E H
  have key := congr(π $h.comul_lower)
  rw [map_mul, h1, h2, h3] at key
  exact h.isUnit_lower.mul_left_cancel (key.symm.trans (mul_one L).symm)

/-- The counit on the second leg of `L'` is `1`. -/
theorem IsRMatrixOn.counit_upper (h : IsRMatrixOn ρ L L') :
    secondLeg E ((Algebra.ofId k H).comp (Bialgebra.counitAlgHom k H)) L' = 1 := by
  obtain ⟨π, h1, h2, h3⟩ := exists_counit_first k E H
  have key := congr(π $h.comul_upper)
  rw [map_mul, h1, h2, h3] at key
  exact h.isUnit_upper.mul_right_cancel (key.symm.trans (one_mul L').symm)

/-- The coproduct of `L` in a product of legs. -/
theorem mulLegs_lower (z X Y : E ⊗[k] H) :
    mulLegs z (flipAntipode ρ) (secondLeg E includeRight X * secondLeg E includeLeft Y) =
      mulLegs (mulLegs z ((includeRight : H →ₐ[k] E ⊗[k] H).toLinearMap ∘ₗ antipode k) Y)
        ((includeLeft.comp ρ).toLinearMap ∘ₗ antipode k) X := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => rw [map_add, add_mul, map_add, map_add, ha, hb]
  | tmul x u =>
    rw [mulLegs_tmul]
    induction Y using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => rw [map_add, mul_add, map_add, map_add, ha, hb, mul_add, add_mul]
    | tmul y v =>
      simp [flipAntipode, mul_assoc, ← mul_assoc (x ⊗ₜ[k] (1 : H)) (y ⊗ₜ 1)]

/-- The coproduct of `L'` in a product of legs. -/
theorem mulLegs_upper (t : E) (X Y : E ⊗[k] H) :
    mulLegs (t ⊗ₜ 1) (flipAntipode ρ) (secondLeg E includeLeft X * secondLeg E includeRight Y) =
      (antipode k).lTensor E X *
        mulLegs (t ⊗ₜ 1) ((includeLeft.comp ρ).toLinearMap ∘ₗ antipode k) Y := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => rw [map_add, add_mul, map_add, map_add, ha, hb, add_mul]
  | tmul x u =>
    induction Y using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => rw [map_add, mul_add, map_add, map_add, ha, hb, mul_add]
    | tmul y v => simp [flipAntipode, mul_assoc]

variable (k H) in
/-- The map `u ⊗ v ↦ u S(v)`. -/
def mulAntipode : H ⊗[k] H →ₗ[k] H :=
  LinearMap.mul' k H ∘ₗ (antipode k).lTensor H

/-- The product with the antipode undoes the coproduct. -/
theorem lTensor_mulAntipode (X : E ⊗[k] H) :
    (mulAntipode k H).lTensor E (secondLeg E (Bialgebra.comulAlgHom k H) X) =
      secondLeg E ((Algebra.ofId k H).comp (Bialgebra.counitAlgHom k H)) X := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
  | tmul x u => simp [mulAntipode, Algebra.ofId_apply]

/-- The antipode on one leg of the coproduct of `L`. -/
theorem lTensor_mulAntipode_lower (X Y : E ⊗[k] H) :
    (mulAntipode k H).lTensor E (secondLeg E includeRight X * secondLeg E includeLeft Y) =
      mulLegs Y ((includeRight : H →ₐ[k] E ⊗[k] H).toLinearMap ∘ₗ antipode k) X := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => rw [map_add, add_mul, map_add, map_add, ha, hb]
  | tmul x u =>
    rw [mulLegs_tmul]
    induction Y using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => rw [map_add, mul_add, map_add, ha, hb, mul_add, add_mul]
    | tmul y v => simp [mulAntipode]

/-- The antipode on one leg of the coproduct of `L'`. -/
theorem lTensor_mulAntipode_upper (X Y : E ⊗[k] H) :
    (mulAntipode k H).lTensor E (secondLeg E includeLeft X * secondLeg E includeRight Y) =
      X * (antipode k).lTensor E Y := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => rw [map_add, add_mul, map_add, ha, hb, add_mul]
  | tmul x u =>
    induction Y using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => rw [map_add, mul_add, map_add, ha, hb, map_add, mul_add]
    | tmul y v => simp [mulAntipode]

/-- The opposite coproduct in a product of legs with `L` on the right. -/
theorem IsRMatrixOn.mulLegs_mul_lower (h : IsRMatrixOn ρ L L') (z X : E ⊗[k] H) :
    mulLegs z ((firstLegOp ρ).toLinearMap ∘ₗ antipode k) X * L =
      mulLegs (z * L) ((firstLeg ρ).toLinearMap ∘ₗ antipode k) X := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => rw [map_add, add_mul, ha, hb, map_add]
  | tmul x u => simp [mul_assoc, h.lower_mul]

/-- **The double braiding of an R-matrix with one leg on an object.**  The antipode on the second
leg of `L' L`, moved over by the opposite coproduct, is the conjugate of an element of `E`. -/
theorem IsRMatrixOn.mul_mul_eq (h : IsRMatrixOn ρ L L') :
    L' * LinearMap.mul' k _ (TensorProduct.map includeLeft.toLinearMap
        ((firstLegOp ρ).toLinearMap ∘ₗ antipode k) (L' * L)) * L =
      contractLegs ρ (L' * L) ⊗ₜ 1 := by
  have h1 : mulLegs L ((includeRight : H →ₐ[k] E ⊗[k] H).toLinearMap ∘ₗ antipode k) L = 1 := by
    rw [← lTensor_mulAntipode_lower, ← h.comul_lower, lTensor_mulAntipode, h.counit_lower]
  have h2 : L' * (antipode k).lTensor E L' = 1 := by
    rw [← lTensor_mulAntipode_upper, ← h.comul_upper, lTensor_mulAntipode, h.counit_upper]
  have h3 : LinearMap.mul' k _ (TensorProduct.map includeLeft.toLinearMap
      ((firstLegOp ρ).toLinearMap ∘ₗ antipode k) (L' * L)) =
        mulLegs 1 ((firstLegOp ρ).toLinearMap ∘ₗ antipode k) (L' * L) := by
    simp [mulLegs]
  rw [h3, mulLegs_mul, mul_assoc, h.mulLegs_mul_lower, h.mulLegs_mul_lower, one_mul,
    mulLegs_firstLeg L, h.comul_lower, mulLegs_lower, h1, mulLegs_includeLeft,
    mulLegs_firstLeg, h.comul_upper, mulLegs_upper, ← mul_assoc, h2, one_mul,
    ← mulLegs_includeLeft, ← mulLegs_mul, mulLegs_includeLeft]

end StatementNotions.GenusOne
