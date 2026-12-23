/-
The automorphism of a loop algebra that the other loop of the handle gives.
-/
import Canon.Lemmas.StatementNotions.GenusOne.RMatrixDouble

/-!
# The automorphism of a loop algebra that the other loop gives

Let `F` be the algebra of one loop of a handle, `l : F → B` an action on a module `P` for which the
dual of `P` is free of rank one, and `r : H → B` the second factor of the moment map, which commutes
with `l`.  It becomes an algebra map `θ : H → F`.  The other loop of the handle gives a unit `Θ` on
every object, and conjugation by it carries the coproduct of `F` over `θ` to the coproduct of `H`.

## Main results

* `StatementNotions.GenusOne.IsRMatrixOn.exists_intertwiner`
-/

open TensorProduct Coalgebra HopfAlgebra WithConv
open Algebra.TensorProduct (includeLeft includeRight)

noncomputable section

namespace StatementNotions.GenusOne

variable {k E H F B : Type*} [CommRing k] [Ring E] [Algebra k E] [Ring H] [HopfAlgebra k H] [Ring F]
  [Algebra k F] [Ring B] [Algebra k B]

variable {ρ : H →ₐ[k] E} {L L' : E ⊗[k] H}

/-- The antipode cancels the first leg of the coproduct. -/
theorem sum_tmul_mul_firstLeg (ρ : H →ₐ[k] E) (u : H) :
    ∑ i ∈ (ℛ k u).index, ρ (antipode k ((ℛ k u).left i)) ⊗ₜ[k] (1 : H) *
      firstLeg ρ ((ℛ k u).right i) = 1 ⊗ₜ u := by
  let f : H →ₐ[k] E ⊗[k] H := includeLeft.comp ρ
  have h1 : toConv (firstLeg ρ).toLinearMap =
      toConv f.toLinearMap * toConv (includeRight : H →ₐ[k] E ⊗[k] H).toLinearMap := by
    ext c
    rw [(ℛ k c).convMul_apply]
    simp [f, firstLeg, ← (ℛ k c).eq]
  have h2 := congrArg (fun g => toConv (f.toLinearMap ∘ₗ antipode k) * g) h1
  rw [← mul_assoc, Hopf.toConv_comp_antipode_mul, one_mul] at h2
  exact ((ℛ k u).convMul_apply ..).symm.trans (LinearMap.congr_fun (congrArg ofConv h2) u)

/-- **The other loop gives an automorphism of a loop algebra.**  Let conjugation by `T` take the
coproduct `D` of the loop algebra to its second leg, the second leg of the other factor to its
coproduct, and let `T` exchange the double braiding with the loop `X`.  Then the value of `T` on the
functional that generates the dual gives a unit `Θ`, and conjugation by `Θ` carries `D` over `θ` to
the coproduct of `H` and `X` to the double braiding. -/
theorem IsRMatrixOn.exists_intertwiner [IsDedekindFiniteMonoid (E ⊗[k] F)]
    (h : IsRMatrixOn ρ L L') {t : E} (ht : IsUnit t) (htL : Commute (t ⊗ₜ[k] (1 : H)) L')
    (hL : contractLegs ρ (L' * L) = t) {l : F →ₐ[k] B} {r : H →ₐ[k] B}
    (hlr : ∀ f u, Commute (l f) (r u))
    {π : B →ₗ[k] F} (hπl : ∀ f, π (l f) = f) (hπ : ∀ b c, π (b * c) = π (l (π b) * c))
    {θ : H →ₐ[k] F} (hθ : ∀ u, π (r u) = θ (antipode k u))
    (hS : Function.Surjective (antipode k (A := H))) {D : F →ₐ[k] E ⊗[k] F} {R : Subalgebra k F}
    (hR : ∀ z ∈ R, D z = 1 ⊗ₜ z ∧ ∀ f, Commute z f) (hRθ : R ⊔ θ.range = ⊤) {T : E ⊗[k] B}
    (hT : IsUnit T) (hTl : ∀ f, T * secondLeg E l (D f) = 1 ⊗ₜ l f * T)
    (hTr : ∀ u, T * (1 ⊗ₜ r u) = secondLeg E r (firstLeg ρ u) * T) {X : E ⊗[k] F}
    (hTX : secondLeg E r (L' * L) * T * secondLeg E l X = t ⊗ₜ 1 * T) :
    ∃ Θ : (E ⊗[k] F)ˣ, (∀ u, Θ * D (θ u) = secondLeg E θ (firstLeg ρ u) * Θ) ∧
      Θ * X = secondLeg E θ (L' * L) * Θ := by
  let Λ : E ⊗[k] B →ₗ[k] E ⊗[k] F := LinearMap.lTensor E π
  have hΛ (Y Z : E ⊗[k] B) : Λ (Y * Z) = Λ (secondLeg E l (Λ Y) * Z) := by
    induction Y using TensorProduct.induction_on with
    | zero => rw [zero_mul, map_zero, map_zero, zero_mul, map_zero]
    | add Y Y' hY hY' =>
      rw [add_mul, map_add, hY, hY', map_add, map_add (secondLeg E l), add_mul, map_add]
    | tmul x b =>
      induction Z using TensorProduct.induction_on with
      | zero => rw [mul_zero, mul_zero]
      | add Z Z' hZ hZ' => rw [mul_add, map_add, hZ, hZ', mul_add, map_add]
      | tmul y c =>
        simp only [Λ, Algebra.TensorProduct.tmul_mul_tmul, LinearMap.lTensor_tmul,
          Algebra.TensorProduct.map_tmul, AlgHom.coe_id, id_eq, hπ b c]
  have hΛl (Y : E ⊗[k] F) : Λ (secondLeg E l Y) = Y := by
    induction Y using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero]
    | add Y Y' hY hY' => rw [map_add, map_add, hY, hY']
    | tmul x f => exact congrArg (x ⊗ₜ[k] ·) (hπl f)
  have hΛx (x : E) (Y : E ⊗[k] B) : Λ (x ⊗ₜ 1 * Y) = x ⊗ₜ 1 * Λ Y := by
    induction Y using TensorProduct.induction_on with
    | zero => rw [mul_zero, map_zero, mul_zero]
    | add Y Y' hY hY' => rw [mul_add, map_add, hY, hY', map_add, mul_add]
    | tmul y b =>
      simp only [Λ, Algebra.TensorProduct.tmul_mul_tmul, LinearMap.lTensor_tmul, one_mul]
  -- the images of the multiples of `T`
  have h1 (b : B) : Λ (1 ⊗ₜ b * T) = Λ T * D (π b) := by
    rw [hΛ]
    refine (congrArg Λ (hTl (π b)).symm).trans ?_
    rw [hΛ, ← map_mul, hΛl]
  have h2 (v : H) : Λ T * D (θ v) = secondLeg E θ (firstLegOp ρ v) * Λ T := by
    obtain ⟨u, rfl⟩ := hS v
    have h3 (b : H) : Λ (T * 1 ⊗ₜ r b) = 1 ⊗ₜ θ (antipode k b) * Λ T := by
      have h4 : Commute (secondLeg E l (Λ T)) (1 ⊗ₜ r b) := by
        induction Λ T using TensorProduct.induction_on with
        | zero => rw [map_zero]; exact .zero_left _
        | add Y Y' hY hY' => rw [map_add]; exact hY.add_left hY'
        | tmul x f =>
          simp only [Commute, SemiconjBy, Algebra.TensorProduct.map_tmul,
            Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, (hlr f b).eq]
      rw [hΛ, h4.eq, hΛ]
      have h5 : secondLeg E l (Λ (1 ⊗ₜ r b)) = secondLeg E l (1 ⊗ₜ θ (antipode k b)) := by
        rw [← hθ]
        rfl
      rw [h5, ← map_mul, hΛl]
    have h4 : (1 : E) ⊗ₜ r u * T = ∑ i ∈ (ℛ k u).index,
        ρ (antipode k ((ℛ k u).left i)) ⊗ₜ[k] 1 * (T * 1 ⊗ₜ r ((ℛ k u).right i)) := by
      have h5 := congrArg (secondLeg E r · * T) (sum_tmul_mul_firstLeg ρ u)
      simp only [map_sum, map_mul, Finset.sum_mul] at h5
      refine h5.symm.trans (Finset.sum_congr rfl fun i _ => ?_)
      rw [mul_assoc, ← hTr, Algebra.TensorProduct.map_tmul, map_one]
      rfl
    have h5 : firstLegOp ρ (antipode k u) = ∑ i ∈ (ℛ k u).index,
        ρ (antipode k ((ℛ k u).left i)) ⊗ₜ[k] antipode k ((ℛ k u).right i) := by
      have h6 := Hopf.comul_antipode_eq_sum (ℛ k u).index _ _ (ℛ k u).eq.symm
      simp only [firstLegOp, AlgHom.comp_apply, Bialgebra.comulAlgHom_apply, h6, map_sum]
      rfl
    rw [← hθ, ← h1, h4, h5, map_sum, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hΛx, h3, ← mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
    rfl
  -- the image of `T` is a unit
  have h3 (f : F) : ∃ Y, Λ T * D f = Y * Λ T := by
    have hf : f ∈ R ⊔ θ.range := hRθ ▸ trivial
    induction hf using Algebra.adjoin_induction with
    | mem f hf =>
      rcases hf with hf | ⟨v, rfl⟩
      · refine ⟨1 ⊗ₜ f, ?_⟩
        rw [(hR f hf).1]
        induction Λ T using TensorProduct.induction_on with
        | zero => rw [zero_mul, mul_zero]
        | add Y Y' hY hY' => rw [add_mul, hY, hY', mul_add]
        | tmul x g =>
          rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
            one_mul, ((hR f hf).2 g).eq]
      · exact ⟨_, h2 v⟩
    | algebraMap c => exact ⟨algebraMap k _ c, by rw [AlgHom.commutes, Algebra.commutes]⟩
    | add f g _ _ hf hg =>
      obtain ⟨Y, hY⟩ := hf
      obtain ⟨Z, hZ⟩ := hg
      exact ⟨Y + Z, by rw [map_add, mul_add, hY, hZ, add_mul]⟩
    | mul f g _ _ hf hg =>
      obtain ⟨Y, hY⟩ := hf
      obtain ⟨Z, hZ⟩ := hg
      exact ⟨Y * Z, by rw [map_mul, ← mul_assoc, hY, mul_assoc, hZ, mul_assoc]⟩
  have h4 (Y : E ⊗[k] B) : ∃ Z, Λ (Y * T) = Z * Λ T := by
    induction Y using TensorProduct.induction_on with
    | zero => exact ⟨0, by rw [zero_mul, map_zero, zero_mul]⟩
    | add Y Y' hY hY' =>
      obtain ⟨Z, hZ⟩ := hY
      obtain ⟨Z', hZ'⟩ := hY'
      exact ⟨Z + Z', by rw [add_mul, map_add, hZ, hZ', add_mul]⟩
    | tmul x b =>
      obtain ⟨Y, hY⟩ := h3 (π b)
      refine ⟨x ⊗ₜ 1 * Y, ?_⟩
      rw [mul_assoc, ← hY, ← h1, ← hΛx, ← mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
        one_mul]
  obtain ⟨P, hP⟩ : IsUnit (Λ T) := by
    obtain ⟨Y, hY⟩ := hT.exists_left_inv
    obtain ⟨Z, hZ⟩ := h4 Y
    have h5 : Z * Λ T = 1 := by
      rw [← hZ, hY]
      have h6 := hΛl 1
      rwa [map_one] at h6
    exact ⟨⟨Λ T, Z, mul_eq_one_symm h5, h5⟩, rfl⟩
  obtain ⟨Q, hQ⟩ := h.isUnit_lower.map (secondLeg E θ)
  refine ⟨Q⁻¹ * P, fun u => ?_, ?_⟩
  · have h5 := congrArg (secondLeg E θ) (h.lower_mul u)
    rw [map_mul, map_mul, ← hQ] at h5
    rw [Units.val_mul, hP, mul_assoc, h2, ← mul_assoc, ← mul_assoc,
      (Units.inv_mul_eq_iff_eq_mul Q).2 (by
        rw [← mul_assoc, h5, mul_assoc, Units.mul_inv, mul_one])]
  let Φ : E ⊗[k] H →ₗ[k] E ⊗[k] H := LinearMap.mul' k _ ∘ₗ
    TensorProduct.map includeLeft.toLinearMap ((firstLegOp ρ).toLinearMap ∘ₗ antipode k)
  have h5 (Z : E ⊗[k] H) : Λ (secondLeg E r Z * T) = secondLeg E θ (Φ Z) * Λ T := by
    induction Z using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero, map_zero, zero_mul, map_zero, zero_mul]
    | add Z Z' hZ hZ' =>
      rw [map_add, add_mul, map_add, hZ, hZ', map_add, map_add, add_mul]
    | tmul x u =>
      have h6 : secondLeg E r (x ⊗ₜ u) = x ⊗ₜ 1 * 1 ⊗ₜ r u := by
        rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
        rfl
      have h7 : secondLeg E θ (x ⊗ₜ 1) = x ⊗ₜ 1 := congrArg (x ⊗ₜ ·) (map_one θ)
      rw [h6, mul_assoc, hΛx, h1, hθ, h2, ← mul_assoc, ← h7, ← map_mul]
      rfl
  have h6 : secondLeg E θ (Φ (L' * L)) * Λ T * X = t ⊗ₜ 1 * Λ T := by
    rw [← h5, ← hΛx, ← hTX, hΛ _ (secondLeg E l X), ← map_mul, hΛl]
  have h7 := congrArg (secondLeg E θ) h.mul_mul_eq
  have h8 : secondLeg E θ (t ⊗ₜ 1) = t ⊗ₜ 1 := congrArg (t ⊗ₜ ·) (map_one θ)
  have h9 := htL.map (secondLeg E θ)
  rw [map_mul, map_mul, hL, h8, ← hQ] at h7
  rw [h8] at h9
  refine (ht.map (includeLeft : E →ₐ[k] E ⊗[k] F)).mul_left_cancel ?_
  change t ⊗ₜ 1 * _ = t ⊗ₜ 1 * _
  rw [Units.val_mul, hP, map_mul, ← hQ]
  calc t ⊗ₜ 1 * (↑Q⁻¹ * Λ T * X)
      = secondLeg E θ L' * (secondLeg E θ (Φ (L' * L)) * Λ T * X) := by
        rw [← h7, mul_assoc, mul_assoc, mul_assoc, Units.mul_inv_cancel_left, mul_assoc]
        rfl
    _ = t ⊗ₜ 1 * (secondLeg E θ L' * ↑Q * (↑Q⁻¹ * Λ T)) := by
        rw [h6, ← mul_assoc, ← h9.eq, mul_assoc, mul_assoc, Units.mul_inv_cancel_left]

end StatementNotions.GenusOne
