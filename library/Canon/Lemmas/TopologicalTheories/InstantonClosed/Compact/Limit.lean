/-
Compactness for families bounded in every jet norm along a frame.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Compact.Embedding

/-!
# Compactness in every order

On a closed framed three-manifold a sequence of smooth functions bounded in every jet norm has a
subsequence converging in every jet norm to a smooth function: Rellich's theorem gives convergence
in square mean and interpolation the higher orders.

* `FarTopology.InstantonClosed.exists_subseq_tendsto_jetNorm`: the theorem.
-/

open scoped Manifold ContDiff Topology
open Set Filter MeasureTheory Manifold Module

noncomputable section

namespace FarTopology.InstantonClosed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [CompactSpace M] [T2Space M]
  {ι : Type*} [Fintype ι] {e : ι → (x : M) → TangentSpace I x}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Convergence in square mean and bounds in every order give convergence in every order. -/
theorem tendsto_jetNorm_of_bounded (he : IsLocalFrameOn I E ∞ e univ) {α : Type*} {l : Filter α}
    {v : α → M → V} (hv : ∀ a, ContMDiff I 𝓘(ℝ, V) ∞ (v a))
    (hb : ∀ k, ∃ R, ∀ a, jetNorm e k (v a) ≤ R)
    (h0 : Tendsto (fun a => meanNorm e (v a)) l (𝓝 0)) :
    ∀ k, Tendsto (fun a => jetNorm e k (v a)) l (𝓝 0)
  | 0 => h0
  | k + 1 => by
    obtain ⟨C, hC0, hC⟩ := exists_jetNorm_sq_le (W := V) he k
    obtain ⟨R, hR⟩ := hb (k + 2)
    have h := (Real.continuous_sqrt.tendsto _).comp
      ((tendsto_jetNorm_of_bounded he hv hb h0 k).const_mul (C * R))
    rw [mul_zero, Real.sqrt_zero] at h
    refine squeeze_zero (fun a => jetNorm_nonneg _ _) (fun a => ?_) h
    refine Real.le_sqrt_of_sq_le ((hC _ (hv a)).trans ?_)
    calc C * (jetNorm e k (v a) * jetNorm e (k + 2) (v a))
        ≤ C * (jetNorm e k (v a) * R) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hR a) (jetNorm_nonneg _ _)) hC0
      _ = C * R * jetNorm e k (v a) := by ring

variable [FiniteDimensional ℝ V]

/-- **Compactness in every order.** A sequence of smooth functions bounded in every order has a
subsequence converging in every order to a smooth function. -/
theorem exists_subseq_tendsto_jetNorm (he : IsLocalFrameOn I E ∞ e univ) {f : ℕ → M → V}
    (hf : ∀ n, ContMDiff I 𝓘(ℝ, V) ∞ (f n)) (hb : ∀ k, ∃ R, ∀ n, jetNorm e k (f n) ≤ R) :
    ∃ (φ : ℕ → ℕ) (F : M → V), StrictMono φ ∧ ContMDiff I 𝓘(ℝ, V) ∞ F ∧
      ∀ k, Tendsto (fun n => jetNorm e k (f (φ n) - F)) atTop (𝓝 0) := by
  obtain ⟨R, hR⟩ := hb 1
  obtain ⟨φ, hφ, hcauchy⟩ := exists_subseq_cauchy_meanNorm he hf hR
  have hsub : Tendsto (fun a : ℕ × ℕ => meanNorm e (f (φ a.1) - f (φ a.2))) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := hcauchy ε hε
    refine ⟨(N, N), fun a ha => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (show 0 ≤ meanNorm e _ from ENNReal.toReal_nonneg)]
    exact hN a.1 ha.1 a.2 ha.2
  have hC : ∀ k, ∀ ε > 0, ∃ N, ∀ i, N ≤ i → ∀ j, N ≤ j →
      jetNorm e k (f (φ i) - f (φ j)) < ε := by
    intro k ε hε
    have h := tendsto_jetNorm_of_bounded he (v := fun a : ℕ × ℕ => f (φ a.1) - f (φ a.2))
      (l := atTop) (fun a => (hf _).sub (hf _))
      (fun k => (hb k).elim fun R hR => ⟨R + R, fun a =>
        (jetNorm_sub_le he k (hf _) (hf _)).trans (add_le_add (hR _) (hR _))⟩) hsub k
    obtain ⟨⟨N₁, N₂⟩, hN⟩ := eventually_atTop.1 (h.eventually (gt_mem_nhds hε))
    exact ⟨max N₁ N₂, fun i hi j hj => hN (i, j)
      ⟨(le_max_left _ _).trans hi, (le_max_right _ _).trans hj⟩⟩
  obtain ⟨F, hF, hlim⟩ := exists_contMDiff_tendsto_of_cauchy he (fun n => hf (φ n)) hC
  refine ⟨φ, F, hφ, hF, tendsto_jetNorm_of_bounded he (fun n => (hf (φ n)).sub hF)
    (fun k => (hb k).elim fun R hR => ⟨R + jetNorm e k F, fun n =>
      (jetNorm_sub_le he k (hf _) hF).trans (add_le_add (hR _) le_rfl)⟩) hlim⟩

end FarTopology.InstantonClosed

end
