/-
Paths with ends are bounded and move at a bounded speed.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.ChainJets
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.EndPath

/-!
# The speed of a path with ends

A path which approaches two connections exponentially with all derivatives is bounded, and its
velocity is.  So it is Lipschitz in the time, uniformly in space.

* `FarTopology.InstantonClosed.exists_bound_isEndPath`: the bounds.
-/

open scoped Manifold ContDiff Quaternion
open Set InstantonFloer.Closed

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] {o : Manifold.Orientation (𝓡 3) M}
  {e : OrientedFrame o} {α β : Form M} {A : ℝ → Form M}

/-- **The bounds of a path with ends.** -/
theorem exists_bound_isEndPath (hA : IsEndPath e α β A) (hα : IsConnection α)
    (hβ : IsConnection β) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t i x, ‖A t i x‖ ≤ K ∧
      ∀ s, ‖A t i x - A s i x‖ ≤ K * |t - s| := by
  obtain ⟨-, hs, ⟨δ, hδ, h₀⟩, ⟨δ', hδ', h₁⟩⟩ := hA
  obtain ⟨C, hC⟩ := h₀ 0 []
  obtain ⟨D, hD⟩ := h₁ 0 []
  obtain ⟨C', hC'⟩ := h₀ 1 []
  obtain ⟨D', hD'⟩ := h₁ 1 []
  obtain ⟨Rα, hRα0, hRα⟩ := hα.exists_norm_le
  obtain ⟨Rβ, hRβ0, hRβ⟩ := hβ.exists_norm_le
  have hle : ∀ (c k t : ℝ), 0 < k → c * Real.exp (-k * |t|) ≤ |c| := fun c k t hk =>
    (mul_le_mul_of_nonneg_right (le_abs_self c) (Real.exp_pos _).le).trans
      (mul_le_of_le_one_right (abs_nonneg c)
        (Real.exp_le_one_iff.2 (by nlinarith [abs_nonneg t])))
  set K := |C| + |D| + |C'| + |D'| + (Rα + Rβ)
  have hvel : ∀ t i x, ‖deriv (fun r => A r i x) t‖ ≤ K := fun t i x => by
    rcases le_total t 0 with ht | ht
    · have h := ((hC' t ht x).2 i).trans (hle C' δ t hδ)
      rw [Function.iterate_one] at h
      change ‖deriv (fun r => A r i x - α i x) t‖ ≤ _ at h
      rw [deriv_sub_const] at h
      linarith [abs_nonneg C, abs_nonneg D, abs_nonneg D']
    · have h := ((hD' t ht x).2 i).trans (hle D' δ' t hδ')
      rw [Function.iterate_one] at h
      change ‖deriv (fun r => A r i x - β i x) t‖ ≤ _ at h
      rw [deriv_sub_const] at h
      linarith [abs_nonneg C, abs_nonneg D, abs_nonneg C']
  refine ⟨K, by positivity, fun t i x => ⟨?_, fun s => ?_⟩⟩
  · rcases le_total t 0 with ht | ht
    · have h := ((hC t ht x).2 i).trans (hle C δ t hδ)
      change ‖A t i x - α i x‖ ≤ _ at h
      linarith [norm_le_insert' (A t i x) (α i x), hRα i x, abs_nonneg D, abs_nonneg C',
        abs_nonneg D']
    · have h := ((hD t ht x).2 i).trans (hle D δ' t hδ')
      change ‖A t i x - β i x‖ ≤ _ at h
      linarith [norm_le_insert' (A t i x) (β i x), hRβ i x, abs_nonneg C, abs_nonneg C',
        abs_nonneg D']
  · simpa [Real.norm_eq_abs] using convex_univ.norm_image_sub_le_of_norm_deriv_le
      (f := fun r => A r i x) (fun r _ => (differentiable_path hs i x) r)
      (fun r _ => hvel r i x) (mem_univ s) (mem_univ t)

end FarTopology.InstantonClosed

end
