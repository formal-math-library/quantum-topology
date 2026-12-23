/-
The flow of an operator and of its negative under an intertwining map.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Flow.RelativeFlow

/-!
# The flow of an operator and of its negative under an intertwining map
-/

open Set Filter Module
open scoped ContDiff Quaternion RealInnerProductSpace

set_option maxSynthPendingDepth 3

noncomputable section

namespace FarTopology.InstantonClosed

open SpectralFlow SpectralFlow.CompactResolvent

/-- A bounded operator is symmetric if its sum with a symmetric operator is, on elements that
separate. -/
theorem mem_symmOps_of_perturbed {X 𝓗 C : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗] [CompleteSpace 𝓗] {j T : X →L[ℝ] 𝓗}
    (hT : ∀ a b, ⟪T a, j b⟫ = ⟪j a, T b⟫) (c : C → X)
    (hzero : ∀ d : 𝓗, (∀ i, ⟪d, j (c i)⟫ = 0) → d = 0) {K : 𝓗 →L[ℝ] 𝓗}
    (h : ∀ i i', ⟪perturbed j T K (c i), j (c i')⟫ = ⟪j (c i), perturbed j T K (c i')⟫) :
    K ∈ symmOps 𝓗 := by
  have hsm : ∀ i i', ⟪K (j (c i)), j (c i')⟫ = ⟪j (c i), K (j (c i'))⟫ := fun i i' => by
    have h0 := h i i'
    rw [perturbed_apply, perturbed_apply, inner_add_left, inner_add_right, hT] at h0
    exact add_left_cancel h0
  have h1 : ∀ i, ContinuousLinearMap.adjoint K (j (c i)) = K (j (c i)) := fun i =>
    sub_eq_zero.1 <| hzero _ fun i' => by
      rw [inner_sub_left, ContinuousLinearMap.adjoint_inner_left, ← hsm, sub_self]
  have h2 : ∀ v, ContinuousLinearMap.adjoint K v = K v := fun v => sub_eq_zero.1 <|
    hzero _ fun i => by
      rw [inner_sub_left, ContinuousLinearMap.adjoint_inner_left,
        ← ContinuousLinearMap.adjoint_inner_right K v, h1, sub_self]
  exact fun v w => by rw [← ContinuousLinearMap.adjoint_inner_right, h2]

/-- The flow from a perturbation to the one that an isometry carries to it. -/
theorem boundedFlow_eq_neg_of_intertwines {X 𝓗 : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗] [CompleteSpace 𝓗]
    {j T : X →L[ℝ] 𝓗} (hT : CompactResolvent j T) {U : 𝓗 ≃ₗᵢ[ℝ] 𝓗} {K Z₀ Z₁ : 𝓗 →L[ℝ] 𝓗}
    (h : Intertwines j T j T U K) (h0 : Z₀ ∈ symmOps 𝓗) (h1 : Z₁ ∈ symmOps 𝓗)
    (hZ : K + conjOp U Z₁ = Z₀) : boundedFlow j T Z₀ Z₁ = -boundedFlow j T 0 K := by
  have hmap := h.boundedFlow_map hT hT zero_mem_symmOps h1
  rw [hZ, show K + conjOp U 0 = K by ext f; simp] at hmap
  have a1 := boundedFlow_add hT h0 zero_mem_symmOps h1
  have a2 := boundedFlow_add hT h0 zero_mem_symmOps h0
  rw [boundedFlow_self hT h0] at a2
  have a3 := boundedFlow_add hT zero_mem_symmOps (h.mem_symmOps hT hT) h0
  omega

end FarTopology.InstantonClosed

end
