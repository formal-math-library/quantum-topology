/-
The range of a self-adjoint operator with compact resolvent.
-/
import Canon.Lemmas.SpectralFlow.CompactResolvent.Flow
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# The range of an operator with compact resolvent

A self-adjoint operator with compact resolvent has a kernel of finite dimension and its range is
the orthogonal complement of the kernel: the operator plus the projection on its kernel is a
compact symmetric perturbation without kernel, hence bijective.

## Main results

* `SpectralFlow.CompactResolvent.finiteDimensional_map_ker`: the kernel has finite dimension.
* `SpectralFlow.CompactResolvent.exists_apply_eq`: the range.
-/

open Module Filter Topology
open scoped RealInnerProductSpace

noncomputable section

namespace SpectralFlow.CompactResolvent

variable {X 𝓗 : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗] [CompleteSpace 𝓗] {j T : X →L[ℝ] 𝓗}

/-- The image of the kernel in the Hilbert space has finite dimension. -/
theorem finiteDimensional_map_ker (h : CompactResolvent j T) :
    FiniteDimensional ℝ ((LinearMap.ker (T : X →ₗ[ℝ] 𝓗)).map (j : X →ₗ[ℝ] 𝓗)) := by
  have := h.finiteDimensional_spectralSubspace 0 0
  refine Submodule.finiteDimensional_of_le (S₂ := spectralSubspace (toPMap j T) (Set.Icc (0 : ℝ) 0))
    ?_
  have h0 := eigenspace_toPMap (T := T) h.injective 0
  simp only [zero_smul, sub_zero] at h0
  rw [← h0]
  exact eigenspace_le_spectralSubspace _ (Set.left_mem_Icc.2 le_rfl)

/-- **The range is the orthogonal complement of the kernel.**  An element orthogonal to the kernel
is the image of exactly the element of the domain which is orthogonal to the kernel. -/
theorem exists_apply_eq (h : CompactResolvent j T) {y : 𝓗}
    (hy : ∀ v, T v = 0 → ⟪j v, y⟫ = 0) :
    ∃ a, T a = y ∧ ∀ v, T v = 0 → ⟪j v, j a⟫ = 0 := by
  set W := (LinearMap.ker (T : X →ₗ[ℝ] 𝓗)).map (j : X →ₗ[ℝ] 𝓗)
  have := h.finiteDimensional_map_ker
  set P : 𝓗 →L[ℝ] 𝓗 := W.starProjection
  have hPW : ∀ z, P z ∈ W := fun z => W.starProjection_apply_mem z
  have hPs : ∀ z z', ⟪P z, z'⟫ = ⟪z, P z'⟫ := fun z z' =>
    W.inner_starProjection_left_eq_right z z'
  set K : X →L[ℝ] 𝓗 := P ∘L j
  have hK : IsCompactOperator K := h.isCompactOperator.clm_comp P
  have hKs : ∀ a b, ⟪K a, j b⟫ = ⟪j a, K b⟫ := fun a b => hPs (j a) (j b)
  have hS := h.add hK hKs
  have hTW : ∀ a, ∀ z ∈ W, ⟪T a, z⟫ = 0 := by
    rintro a _ ⟨v, hv, rfl⟩
    change ⟪T a, j v⟫ = 0
    rw [h.symm, show T v = 0 from hv, inner_zero_right]
  have hinj : Function.Injective (T + K) := by
    refine (injective_iff_map_eq_zero _).2 fun a ha => ?_
    have hneg : T a = -(P (j a)) := eq_neg_of_add_eq_zero_left ha
    have hTa : T a = 0 := by
      have h1 := hTW a (T a) (hneg ▸ W.neg_mem (hPW _))
      exact inner_self_eq_zero.1 h1
    have hja : j a ∈ W := ⟨a, hTa, rfl⟩
    rw [hTa, zero_eq_neg, show P (j a) = j a from W.starProjection_eq_self_iff.2 hja] at hneg
    exact h.injective (hneg.trans (map_zero j).symm)
  obtain ⟨a, ha⟩ := (hS.bijective_of_injective (c := 0) (by simpa using hinj)).2 y
  have ha' : T a + P (j a) = y := by simpa [K] using ha
  have hP0 : P (j a) = 0 := by
    refine (inner_self_eq_zero (𝕜 := ℝ)).1 ?_
    obtain ⟨v, hv, hjv⟩ := hPW (j a)
    have h1 := hy v hv
    rw [← ha', inner_add_right, real_inner_comm (T a) (j v), hTW a (j v) ⟨v, hv, rfl⟩,
      zero_add] at h1
    have hjv' : j v = P (j a) := hjv
    rwa [hjv'] at h1
  refine ⟨a, by simpa [hP0] using ha', fun v hv => ?_⟩
  have hjv : j v ∈ W := ⟨v, hv, rfl⟩
  rw [← W.starProjection_eq_self_iff.2 hjv]
  change ⟪P (j v), j a⟫ = 0
  rw [hPs, hP0, inner_zero_right]

end SpectralFlow.CompactResolvent

end
