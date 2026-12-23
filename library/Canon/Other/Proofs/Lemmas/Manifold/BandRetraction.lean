import Canon.Other.Proofs.Lemmas.Manifold.CompactSupportFlow
import Canon.Other.Proofs.Lemmas.Manifold.FlowCollar
import Canon.Other.Proofs.Lemmas.Manifold.FlowSpeed

/-!
# A side retracts across a regular band

Let the values of a function between `a` and `b` be regular and taken on a compact set. Following
a flow that raises it at unit speed retracts the side `a ≤ u` onto the side `b ≤ u`.

## Main results

* `Canon.exists_retraction_of_regularBand`
-/

open Set Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [T2Space M] [SigmaCompactSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M]

omit [SigmaCompactSpace M] in
/-- Across a compact regular band of values `[a, b]` a continuous map keeps the points with
`b ≤ u` and carries those with `a ≤ u` among them. -/
theorem exists_retraction_of_regularBand {u : M → ℝ} {a b : ℝ}
    (hu : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ u) (hC : IsCompact {x | u x ∈ Icc a b})
    (hreg : ∀ x, u x ∈ Icc a b → mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) u x ≠ 0) :
    ∃ ρ : M → M, Continuous ρ ∧ (∀ x, a ≤ u x → b ≤ u (ρ x)) ∧ ∀ x, b ≤ u x → ρ x = x := by
  obtain ⟨X, K, V, hX, hK, hX0, hV, hCV, -, hXu⟩ :=
    exists_field_mfderiv_eq_one isOpen_univ hu.contMDiffOn hC (subset_univ _) hreg
  obtain ⟨Φ, h0, -, hint, -⟩ := exists_flow_of_eq_zero hX hK hX0
  have hΦ : Continuous fun p : ℝ × M => Φ p.1 p.2 :=
    (contMDiff_flow_of_eq_zero hX h0 hint hK hX0).continuous
  refine ⟨fun x => Φ (max 0 (b - u x)) x, ?_, fun x hx => ?_, fun x hx => ?_⟩
  · exact hΦ.comp ((continuous_const.max (continuous_const.sub hu.continuous)).prodMk continuous_id)
  · rcases le_total b (u x) with hb | hb
    · show b ≤ u (Φ (max 0 (b - u x)) x)
      rwa [max_eq_left (sub_nonpos.2 hb), h0]
    have hs : (0 : ℝ) ≤ b - u x := sub_nonneg.2 hb
    have h := map_curve_eq_add_smul (hint x) hu.continuous hV
      (fun y hy => ⟨(hu y).mdifferentiableAt (by simp), hXu y hy⟩) (t₀ := 0) (left_mem_Icc.2 hs)
      (fun r hr he => hCV ?_) (b - u x) (right_mem_Icc.2 hs)
    · show b ≤ u (Φ (max 0 (b - u x)) x)
      rw [max_eq_right hs, h, h0]
      simp
    · simp only [h0, sub_zero, smul_eq_mul, mul_one] at he
      exact ⟨by rw [he]; linarith [hr.1], by rw [he]; linarith [hr.2]⟩
  · simp only [max_eq_left (sub_nonpos.2 hx), h0]

end Canon
