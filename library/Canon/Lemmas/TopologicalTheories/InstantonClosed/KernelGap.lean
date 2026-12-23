/-
The lower bound of an operator with compact resolvent off its kernel.
-/
import Canon.Lemmas.SpectralFlow.CompactResolvent.Range

/-!
# A bound below off the kernel

A self-adjoint operator with compact resolvent plus the projection on its kernel is a bijection
of Banach spaces, so on the elements orthogonal to the kernel it is bounded below.

* `FarTopology.InstantonClosed.exists_norm_le_of_orthogonal_ker`: the bound.
-/

open Module
open scoped RealInnerProductSpace

noncomputable section

namespace FarTopology.InstantonClosed

variable {X 𝓗 : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗] [CompleteSpace 𝓗] {j T : X →L[ℝ] 𝓗}

/-- An operator with compact resolvent is bounded below on the elements of its domain that are
orthogonal to its kernel. -/
theorem exists_norm_le_of_orthogonal_ker (h : SpectralFlow.CompactResolvent j T) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a, (∀ v, T v = 0 → ⟪j v, j a⟫ = 0) → ‖j a‖ ≤ C * ‖T a‖ := by
  set W := (LinearMap.ker (T : X →ₗ[ℝ] 𝓗)).map (j : X →ₗ[ℝ] 𝓗)
  have := h.finiteDimensional_map_ker
  set K : X →L[ℝ] 𝓗 := W.starProjection ∘L j
  have hK : IsCompactOperator K := h.isCompactOperator.clm_comp W.starProjection
  have hKs : ∀ a b, ⟪K a, j b⟫ = ⟪j a, K b⟫ := fun a b =>
    W.inner_starProjection_left_eq_right (j a) (j b)
  have hS := h.add hK hKs
  have hTW : ∀ a, ∀ z ∈ W, ⟪T a, z⟫ = 0 := by
    rintro a _ ⟨v, hv, rfl⟩
    change ⟪T a, j v⟫ = 0
    rw [h.symm, show T v = 0 from hv, inner_zero_right]
  have hinj : Function.Injective (T + K) := by
    refine (injective_iff_map_eq_zero _).2 fun a ha => ?_
    have hneg : T a = -(W.starProjection (j a)) := eq_neg_of_add_eq_zero_left ha
    have hTa : T a = 0 := inner_self_eq_zero.1
      (hTW a (T a) (hneg ▸ W.neg_mem (W.starProjection_apply_mem _)))
    have hja : j a ∈ W := ⟨a, hTa, rfl⟩
    rw [hTa, zero_eq_neg, W.starProjection_eq_self_iff.2 hja] at hneg
    exact h.injective (hneg.trans (map_zero j).symm)
  set L : X ≃L[ℝ] 𝓗 := SpectralFlow.CompactResolvent.equivOfBijective
    (hS.bijective_of_injective (c := 0) (by simpa using hinj))
  refine ⟨‖j‖ * ‖(L.symm : 𝓗 →L[ℝ] X)‖, by positivity, fun a ha => ?_⟩
  have hP : W.starProjection (j a) = 0 := by
    obtain ⟨v, hv, hjv⟩ := W.starProjection_apply_mem (j a)
    have hjv' : j v = W.starProjection (j a) := hjv
    refine (inner_self_eq_zero (𝕜 := ℝ)).1 ?_
    rw [W.inner_starProjection_left_eq_right,
      W.starProjection_eq_self_iff.2 (W.starProjection_apply_mem _), ← hjv', real_inner_comm]
    exact ha v hv
  have hL : L a = T a := by
    simp [L, K, hP]
  calc ‖j a‖ = ‖j (L.symm (T a))‖ := by rw [← hL, L.symm_apply_apply]
    _ ≤ ‖j‖ * (‖(L.symm : 𝓗 →L[ℝ] X)‖ * ‖T a‖) :=
        (j.le_opNorm _).trans (mul_le_mul_of_nonneg_left
          ((L.symm : 𝓗 →L[ℝ] X).le_opNorm _) (norm_nonneg _))
    _ = _ := by ring

end FarTopology.InstantonClosed

end
