/-
The central part of a matrix with the exchange relation of the monodromy.
-/
import Canon.Hopf.Quasitriangular
import Mathlib.RingTheory.HopfAlgebra.Convolution

/-!
# The central part of a boundary matrix

Let `R` be the R-matrix of a Hopf algebra `H` that acts on an algebra `A`, and let `φ` be an algebra
map from `H` to a quotient of `A` that is exchanged with the elements by this action.  A matrix over
the quotient with the exchange relation of the monodromy `R₂₁ R` is this monodromy up to a matrix
that commutes with all elements.

## Main result

* `StatementNotions.Thickening.exists_central_part`: this matrix.
-/

open Coalgebra HopfAlgebra TensorProduct WithConv

noncomputable section

namespace StatementNotions.Thickening

variable {k H A A' E : Type*} [CommRing k] [Ring H] [HopfAlgebra k H] [Ring A] [Algebra k A]
  [Ring A'] [Algebra k A'] [Ring E] [Algebra k E] {α : H →ₐ[k] Module.End k A} {π : A →ₐ[k] A'}
  {R : H ⊗[k] H} {ρ : H →ₐ[k] E} {φ : H →ₐ[k] A'} {ι : Type*} {s : Finset ι} {x y : ι → H}

/-- The exchange of the R-matrix with the elements. -/
private theorem map_mul_one_tmul (hR : Hopf.IsUniversalRMatrix k R)
    (hφ : ∀ h a, φ h * π a =
      ∑ i ∈ (ℛ k h).index, π (α ((ℛ k h).left i) a) * φ ((ℛ k h).right i))
    (hxy : ∑ i ∈ s, x i ⊗ₜ[k] y i = R) (a : A) :
    Algebra.TensorProduct.map ρ φ R * 1 ⊗ₜ π a =
      ∑ j ∈ s, 1 ⊗ₜ π (α (y j) a) * Algebra.TensorProduct.map ρ φ R * ρ (x j) ⊗ₜ 1 := by
  let F : (H ⊗[k] H) ⊗[k] H →ₗ[k] E ⊗[k] A' := (LinearMap.mul' k A').lTensor E ∘ₗ
    (TensorProduct.assoc k E A' A').toLinearMap ∘ₗ TensorProduct.map (TensorProduct.map
      ρ.toLinearMap (π.toLinearMap ∘ₗ LinearMap.applyₗ a ∘ₗ α.toLinearMap)) φ.toLinearMap
  have hF (u h : H) : F ((TensorProduct.assoc k H H H).symm (u ⊗ₜ comul h)) =
      ρ u ⊗ₜ (φ h * π a) := by
    rw [hφ, ← (ℛ k h).eq]
    simp [F, tmul_sum]
  have h1 : F (Hopf.leg13 k R * Hopf.leg12 k R) =
      ∑ i ∈ s, ∑ j ∈ s, (ρ (x i) * ρ (x j)) ⊗ₜ (π (α (y j) a) * φ (y i)) := by
    simp [← hxy, F, Hopf.leg13, Hopf.leg12, Finset.sum_mul_sum, map_sum]
  have h := congrArg F hR.comul_snd
  rw [h1, Finset.sum_comm, ← hxy] at h
  simp only [map_sum, LinearMap.lTensor_tmul, hF] at h
  rw [← hxy]
  simpa [Finset.sum_mul, Finset.mul_sum, map_sum] using h

/-- The exchange of the flipped R-matrix with the elements. -/
private theorem map_comm_mul_one_tmul (hR : Hopf.IsUniversalRMatrix k R)
    (hφ : ∀ h a, φ h * π a =
      ∑ i ∈ (ℛ k h).index, π (α ((ℛ k h).left i) a) * φ ((ℛ k h).right i))
    (hxy : ∑ i ∈ s, x i ⊗ₜ[k] y i = R) (a : A) :
    Algebra.TensorProduct.map ρ φ (TensorProduct.comm k H H R) * 1 ⊗ₜ π a =
      ∑ i ∈ s, ρ (y i) ⊗ₜ π (α (x i) a) *
        Algebra.TensorProduct.map ρ φ (TensorProduct.comm k H H R) := by
  let F : (H ⊗[k] H) ⊗[k] H →ₗ[k] E ⊗[k] A' := (TensorProduct.comm k A' E).toLinearMap ∘ₗ
    TensorProduct.map (LinearMap.mul' k A' ∘ₗ TensorProduct.map
      (π.toLinearMap ∘ₗ LinearMap.applyₗ a ∘ₗ α.toLinearMap) φ.toLinearMap) ρ.toLinearMap
  have hF (u h : H) : F (comul h ⊗ₜ u) = ρ u ⊗ₜ (φ h * π a) := by
    rw [hφ, ← (ℛ k h).eq]
    simp [F, tmul_sum, sum_tmul]
  have h1 : F (Hopf.leg13 k R * Hopf.leg23 k R) =
      ∑ i ∈ s, ∑ j ∈ s, (ρ (y i) * ρ (y j)) ⊗ₜ (π (α (x i) a) * φ (x j)) := by
    simp [← hxy, F, Hopf.leg13, Hopf.leg23, Finset.sum_mul_sum, map_sum]
  have h := congrArg F hR.comul_fst
  rw [h1, ← hxy] at h
  simp only [map_sum, LinearMap.rTensor_tmul, hF] at h
  rw [← hxy]
  simpa [Finset.sum_mul, Finset.mul_sum, map_sum] using h

/-- **The central part.**  A matrix with the exchange relation of the monodromy is the monodromy
times a central matrix that commutes with the representation. -/
theorem exists_central_part (hR : Hopf.IsUniversalRMatrix k R) (hπ : Function.Surjective π)
    (hφ : ∀ h a, φ h * π a =
      ∑ i ∈ (ℛ k h).index, π (α ((ℛ k h).left i) a) * φ ((ℛ k h).right i))
    (hxy : ∑ i ∈ s, x i ⊗ₜ[k] y i = R) {M : E ⊗[k] A'} (hM : ∀ a, M * 1 ⊗ₜ π a =
      ∑ i ∈ s, ∑ j ∈ s, ρ (y i) ⊗ₜ π (α (x i * y j) a) * M * ρ (x j) ⊗ₜ 1)
    (hM' : ∀ h, Commute M (Algebra.TensorProduct.map ρ φ (comul h))) :
    ∃ ξ : E ⊗[k] A', M = Algebra.TensorProduct.map ρ φ (TensorProduct.comm k H H R) * ξ *
        Algebra.TensorProduct.map ρ φ R ∧
      (∀ a, Commute ξ (1 ⊗ₜ a)) ∧ ∀ h, Commute ξ (ρ h ⊗ₜ 1) := by
  let Φ := Algebra.TensorProduct.map ρ φ
  have hu : IsUnit (Φ R) := hR.isUnit.map Φ
  have hv : IsUnit (Φ (TensorProduct.comm k H H R)) :=
    (hR.isUnit.map (Algebra.TensorProduct.comm k H H)).map Φ
  obtain ⟨ξ, rfl⟩ : ∃ ξ, M = Φ (TensorProduct.comm k H H R) * ξ * Φ R :=
    ⟨↑hv.unit⁻¹ * M * ↑hu.unit⁻¹, by simp [← mul_assoc, mul_assoc M]⟩
  have h1 : ∀ a : A', Commute ξ (1 ⊗ₜ a) := hπ.forall.2 fun a => by
    let D : A' →ₗ[k] E ⊗[k] A' := (LinearMap.mulLeft k ξ - LinearMap.mulRight k ξ) ∘ₗ
      (Algebra.TensorProduct.includeRight : A' →ₐ[k] E ⊗[k] A').toLinearMap
    let L (a : A) : H ⊗[k] H →ₗ[k] E ⊗[k] A' := LinearMap.mul' k _ ∘ₗ
      (TensorProduct.comm k _ _).toLinearMap ∘ₗ TensorProduct.map (LinearMap.mulLeft k (Φ R) ∘ₗ
        (Algebra.TensorProduct.includeLeft : E →ₐ[k] E ⊗[k] A').toLinearMap ∘ₗ ρ.toLinearMap)
        (D ∘ₗ π.toLinearMap ∘ₗ LinearMap.applyₗ a ∘ₗ α.toLinearMap)
    have hL (a : A) (g h : H) : L a (g ⊗ₜ h) =
        (ξ * 1 ⊗ₜ π (α h a) - 1 ⊗ₜ π (α h a) * ξ) * (Φ R * ρ g ⊗ₜ 1) := rfl
    have hL0 (a : A) : L a R = 0 := by
      refine hv.mul_right_eq_zero.1 ?_
      have h2 := hM a
      rw [mul_assoc, map_mul_one_tmul hR hφ hxy, Finset.sum_comm] at h2
      have h3 (j : ι) : ∑ i ∈ s, ρ (y i) ⊗ₜ π (α (x i * y j) a) *
          (Φ (TensorProduct.comm k H H R) * ξ * Φ R) * ρ (x j) ⊗ₜ 1 =
            Φ (TensorProduct.comm k H H R) * (1 ⊗ₜ π (α (y j) a) * ξ * (Φ R * ρ (x j) ⊗ₜ 1)) := by
        have h4 := congrArg (· * (ξ * (Φ R * ρ (x j) ⊗ₜ 1)))
          (map_comm_mul_one_tmul (ρ := ρ) hR hφ hxy (α (y j) a))
        simpa [Finset.sum_mul, mul_assoc] using h4.symm
      have h4 : L a R = ∑ j ∈ s, (ξ * 1 ⊗ₜ π (α (y j) a) - 1 ⊗ₜ π (α (y j) a) * ξ) *
          (Φ R * ρ (x j) ⊗ₜ 1) := (congrArg (L a) hxy.symm).trans (map_sum _ _ _)
      simp only [h3, Finset.mul_sum] at h2
      simp only [h4, Finset.mul_sum, sub_mul, mul_sub, Finset.sum_sub_distrib, ← h2, sub_eq_zero]
      exact Finset.sum_congr rfl fun j _ => by simp only [mul_assoc]; rfl
    have hLR (a : A) (t : H ⊗[k] H) : L a (R * t) = 0 := by
      induction t with
      | zero => rw [mul_zero, map_zero]
      | add t t' h h' => rw [mul_add, map_add, h, h', add_zero]
      | tmul g h =>
        have h2 : L a (R * g ⊗ₜ h) = L (α h a) R * ρ g ⊗ₜ 1 := by
          simp [← hxy, Finset.sum_mul, hL, mul_assoc]
        rw [h2, hL0, zero_mul]
    have h2 := hLR a ↑hR.isUnit.unit⁻¹
    rw [hR.isUnit.mul_val_inv, Algebra.TensorProduct.one_def, hL, map_one, map_one,
      ← Algebra.TensorProduct.one_def, mul_one, hu.mul_left_eq_zero, sub_eq_zero] at h2
    exact h2
  refine ⟨ξ, rfl, h1, fun h => ?_⟩
  have h2 (h : H) : Commute ξ (Φ (TensorProduct.comm k H H (comul h))) := by
    have h3 : Φ R * Φ (comul h) = Φ (TensorProduct.comm k H H (comul h)) * Φ R := by
      rw [← map_mul, hR.mul_comul, map_mul]
    have h4 : Φ (TensorProduct.comm k H H R) * Φ (TensorProduct.comm k H H (comul h)) =
        Φ (comul h) * Φ (TensorProduct.comm k H H R) := by
      have h5 := congrArg (Algebra.TensorProduct.comm k H H) (hR.mul_comul h)
      rw [map_mul, map_mul] at h5
      exact (map_mul Φ _ _).symm.trans ((congrArg Φ (h5.trans (congrArg (· * _)
        (TensorProduct.comm_comm ..)))).trans (map_mul Φ _ _))
    have h5 := (hM' h).eq
    rw [mul_assoc, h3, ← mul_assoc, ← mul_assoc, ← mul_assoc] at h5
    refine hv.mul_left_cancel (hu.mul_right_cancel ?_)
    rw [← mul_assoc, ← mul_assoc, h4]
    exact h5
  let f := (Algebra.TensorProduct.includeRight : A' →ₐ[k] E ⊗[k] A').comp φ
  let g := ((Algebra.TensorProduct.includeLeft : E →ₐ[k] E ⊗[k] A').comp ρ).toLinearMap
  have hf : toConv (f.toLinearMap ∘ₗ antipode k) * toConv f.toLinearMap = 1 := by
    ext h
    rw [(ℛ k h).convMul_apply]
    simp [← map_mul, ← map_sum, sum_antipode_mul_eq_algebraMap_counit]
  have hfg (h : H) : (toConv f.toLinearMap * toConv g) h =
      Φ (TensorProduct.comm k H H (comul h)) := by
    rw [(ℛ k h).convMul_apply, ← (ℛ k h).eq]
    simp [f, g, Φ]
  have h3 : ρ h ⊗ₜ 1 = (toConv (f.toLinearMap ∘ₗ antipode k) *
      (toConv f.toLinearMap * toConv g)) h := by rw [← mul_assoc, hf, one_mul]; rfl
  rw [h3, (ℛ k h).convMul_apply]
  refine Commute.sum_right _ _ _ fun i _ => ?_
  rw [hfg]
  exact (h1 _).mul_right (h2 _)

end StatementNotions.Thickening

end
