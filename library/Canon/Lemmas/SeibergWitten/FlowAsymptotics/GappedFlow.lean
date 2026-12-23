/-
Spectral flows and the numbers of small eigenvalues.
-/
import Canon.Lemmas.SeibergWitten.FlowAsymptotics.EigenvalueCount
import Canon.Lemmas.SeibergWitten.FlowAsymptotics.FlowBound

/-!
# Flows along paths of operators with few small eigenvalues

Let `T` be self-adjoint with compact resolvent.  If no vector that satisfies finitely many linear
conditions is nearly in the kernel of `T`, then the number of conditions bounds the number of small
eigenvalues.  The flow along a segment of operators with few small eigenvalues is at most a multiple
of their number.

## Main results

* `SeibergWitten.FlowAsymptotics.eigenCount_le_finrank`: few small eigenvalues.
* `SeibergWitten.FlowAsymptotics.abs_boundedFlow_le_mul`: the flow.
-/

open Set Module AffineMap
open FarTopology.InstantonClosed SpectralFlow SpectralFlow.CompactResolvent

noncomputable section

namespace SeibergWitten.FlowAsymptotics

variable {X 𝓗 : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup 𝓗]
  [InnerProductSpace ℝ 𝓗] {j T : X →L[ℝ] 𝓗}

/-- **The number of small eigenvalues** is at most the number of conditions off which the operator
is not small. -/
theorem eigenCount_le_finrank (hT : CompactResolvent j T) {m : ℝ} (hm : 0 ≤ m) {V : Type*}
    [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] (Λ : 𝓗 →ₗ[ℝ] V)
    (h : ∀ a, Λ (j a) = 0 → ‖T a‖ ≤ m * ‖j a‖ → j a = 0) :
    eigenCount (toPMap j T) (Icc (-m) m) ≤ finrank ℝ V := by
  refine LinearMap.finrank_le_finrank_of_injective
    (f := Λ.domRestrict (spectralSubspace (toPMap j T) _))
    (LinearMap.ker_eq_bot.1 (LinearMap.ker_eq_bot'.2 fun v hv => ?_))
  obtain ⟨a, ha, h1⟩ := exists_norm_le_of_mem_spectralSubspace hT hm v.2
  exact Subtype.ext (ha ▸ h a (by rwa [ha]) (by rwa [ha]))

variable [CompleteSpace X] [CompleteSpace 𝓗]

/-- **A flow is bounded by the numbers of small eigenvalues** along the way. -/
theorem abs_boundedFlow_le_mul (hT : CompactResolvent j T) {K K' : 𝓗 →L[ℝ] 𝓗}
    (hK : K ∈ symmOps 𝓗) (hK' : K' ∈ symmOps 𝓗) {m : ℝ} (hm : 0 < m) {k N : ℕ}
    (h : ∀ t ∈ Icc (0 : ℝ) 1,
      eigenCount (toPMap j (perturbed j T (lineMap K K' t))) (Icc (-m) m) ≤ N)
    (hk : ∀ v, ‖K' v - K v‖ ≤ k * m * ‖v‖) : |boundedFlow j T K K'| ≤ k * N := by
  have hs (t : ℝ) : lineMap K K' t ∈ symmOps 𝓗 := by
    rw [lineMap_apply_module]
    exact add_mem_symmOps (smul_mem_symmOps hK _) (smul_mem_symmOps hK' _)
  obtain rfl | hk0 := k.eq_zero_or_pos
  · have h0 : K' = K := ContinuousLinearMap.ext fun v =>
      sub_eq_zero.1 (norm_le_zero_iff.1 (by simpa using hk v))
    rw [h0, boundedFlow_self hT hK]
    simp
  have hk1 : (0 : ℝ) < k := Nat.cast_pos.2 hk0
  have key (i : ℕ) (hi : i ≤ k) : |boundedFlow j T K (lineMap K K' (i / k : ℝ))| ≤ i * N := by
    induction i with
    | zero => simp [boundedFlow_self hT hK]
    | succ i ih =>
      have h1 := boundedFlow_add hT hK (hs (i / k)) (hs ((i + 1 : ℕ) / k))
      have h2 := abs_boundedFlow_le hT (hs (i / k)) (hs ((i + 1 : ℕ) / k)) hm fun v => by
        have h3 : lineMap K K' ((i + 1 : ℕ) / k : ℝ) v - lineMap K K' (i / k : ℝ) v =
            (k : ℝ)⁻¹ • (K' v - K v) := by
          simp only [lineMap_apply_module', _root_.add_apply, _root_.smul_apply, _root_.sub_apply,
            add_sub_add_right_eq_sub, ← sub_smul, Nat.cast_succ]
          congr 1
          field_simp
          ring
        rw [h3, norm_smul, norm_inv, RCLike.norm_natCast, inv_mul_le_iff₀ hk1, ← mul_assoc]
        exact hk v
      have h3 := ih (i.le_succ.trans hi)
      have h4 : (eigenCount (toPMap j (perturbed j T (lineMap K K' (i / k : ℝ))))
          (Icc (-m) m) : ℤ) ≤ N := Nat.cast_le.2
        (h _ ⟨by positivity, (div_le_one hk1).2 (Nat.cast_le.2 (i.le_succ.trans hi))⟩)
      rw [← h1, show ((i + 1 : ℕ) : ℤ) * N = i * N + N by push_cast; ring]
      exact (abs_add_le _ _).trans (add_le_add h3 (h2.trans h4))
  simpa [hk0.ne'] using key k le_rfl

end SeibergWitten.FlowAsymptotics
