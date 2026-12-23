/-
The edge of the region of the model.
-/
import Canon.Lemmas.Sutured.DiagramModel.Region

/-!
# The edge of the region

If the parts of the surface off the circles of one sign reach the edge of the compact part of the
surface, every component of the edge of the region meets the middle level.

## Main results

* `Sutured.DiagramModel.IsShell.exists_edge_preconnected`
-/

open Set Function Filter Topology Manifold
open scoped Manifold ContDiff

noncomputable section

namespace Sutured.DiagramModel

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {ι : Type}
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {a : ι → Circle × ℝ → S} {ε : ι → ℝ} {j : S × ℝ → N}
  {k : ι → ℂ × ℝ → N} {s R : N → ℝ} {ρ : S → ℝ}

/-- **The edge of the region** is joined to the middle level. -/
theorem IsShell.exists_edge_preconnected (hρ : IsShell a ρ) (h : IsSignedTubes a ε)
    (P : IsModelSpace a ε j k) (hsj : ∀ x ∉ slits a ε, s (j x) = x.2)
    (hsk : ∀ i p, s (k i p) = ε i * Real.exp (p.2 ^ 2 - ‖p.1‖ ^ 2))
    (hRj : ∀ x ∉ slits a ε, R (j x) = ρ x.1) (hRk : ∀ i p, R (k i p) = 0)
    (hreach : ∀ σ : ℝ, σ * σ = 1 → ∀ y, ρ y ≤ 1 → (∀ i z, ε i = σ → a i (z, 0) ≠ y) →
      ∃ C : Set S, IsPreconnected C ∧ y ∈ C ∧
        (∀ x ∈ C, ρ x ≤ 1 ∧ ∀ i z, ε i = σ → a i (z, 0) ≠ x) ∧ ∃ x ∈ C, ρ x = 1)
    {m : N} (hm : 1 - R m - s m ^ 2 / 4 = 0) :
    ∃ C : Set N, IsPreconnected C ∧ m ∈ C ∧ (∀ x ∈ C, 1 - R x - s x ^ 2 / 4 = 0) ∧
      ∃ x ∈ C, s x = 0 := by
  -- over the surface the path runs at the height given by `ρ`
  have hold : ∀ x ∉ slits a ε, 1 - R (j x) - s (j x) ^ 2 / 4 = 0 →
      ∃ C : Set N, IsPreconnected C ∧ j x ∈ C ∧ (∀ x ∈ C, 1 - R x - s x ^ 2 / 4 = 0) ∧
        ∃ x ∈ C, s x = 0 := by
    intro x hx hx0
    rw [hRj x hx, hsj x hx] at hx0
    obtain ⟨σ, hσ, hσx⟩ : ∃ σ : ℝ, σ * σ = 1 ∧ σ * (2 * √(1 - ρ x.1)) = x.2 := by
      rw [show 1 - ρ x.1 = (x.2 / 2) ^ 2 by linarith, Real.sqrt_sq_eq_abs]
      rcases le_total 0 x.2 with h1 | h1
      · exact ⟨1, one_mul 1, by rw [abs_of_nonneg (by linarith)]; ring⟩
      · exact ⟨-1, by norm_num, by rw [abs_of_nonpos (by linarith)]; ring⟩
    obtain ⟨C, hC, hxC, hC', z, hzC, hz⟩ := hreach σ hσ x.1 (by linarith [sq_nonneg x.2])
      fun i w hi hw => hx ⟨i, w, hw, by
        rw [← hσx, ← hw, hρ.apply_tube, hi, sub_zero, Real.sqrt_one, ← mul_assoc, hσ]
        norm_num⟩
    have hC0 : ∀ y ∈ C, (y, σ * (2 * √(1 - ρ y))) ∉ slits a ε := by
      rintro y hy ⟨i, w, hw, hi⟩
      have h1 : ε i = -σ := (mul_self_eq_mul_self_iff.1 ((h.mul_self i).trans hσ.symm)).resolve_left
        fun h1 => (hC' y hy).2 i w h1 hw
      rw [h1, neg_mul, ← mul_assoc, hσ, one_mul] at hi
      linarith [Real.sqrt_nonneg (1 - ρ y)]
    refine ⟨(fun y => j (y, σ * (2 * √(1 - ρ y)))) '' C, hC.image _ fun y hy => ?_,
      ⟨x.1, hxC, congrArg (fun t => j (x.1, t)) hσx⟩, ?_, _, ⟨z, hzC, rfl⟩, ?_⟩
    · exact ((P.isLocalDiffeomorphAt _ (hC0 y hy)).contMDiffAt.continuousAt.comp
        (f := fun y => (y, σ * (2 * √(1 - ρ y)))) (continuous_id.prodMk (continuous_const.mul
          (continuous_const.mul (continuous_const.sub hρ.contMDiff.continuous).sqrt))).continuousAt
        ).continuousWithinAt
    · rintro _ ⟨y, hy, rfl⟩
      rw [hRj _ (hC0 y hy), hsj _ (hC0 y hy)]
      linear_combination -Real.sq_sqrt (sub_nonneg.2 (hC' y hy).1) - (√(1 - ρ y)) ^ 2 * hσ
    · rw [hsj _ (hC0 z hzC), hz, sub_self, Real.sqrt_zero, mul_zero, mul_zero]
  rcases P.cover m with ⟨x, hx, rfl⟩ | ⟨i, p, hp, rfl⟩
  · exact hold x hx hm
  -- from the axis of a handle the path first leaves the axis at the height of the point
  have hp0 : p.1 = 0 := hp
  rw [hRk, hsk, hp0, norm_zero] at hm
  obtain ⟨τ, hτ, hτp⟩ : ∃ τ : ℝ, τ * τ = 1 ∧ τ * √(p.2 ^ 2) = p.2 := by
    rw [Real.sqrt_sq_eq_abs]
    rcases le_total 0 p.2 with h1 | h1
    · exact ⟨1, one_mul 1, by rw [abs_of_nonneg h1, one_mul]⟩
    · exact ⟨-1, by norm_num, by rw [abs_of_nonpos h1]; ring⟩
  let f : ℂ → N := fun w => k i (w, τ * √(p.2 ^ 2 + ‖w‖ ^ 2))
  have hf : Continuous f := (P.isLocalDiffeomorph i).contMDiff.continuous.comp (by fun_prop)
  have hf0 : ∀ w, 1 - R (f w) - s (f w) ^ 2 / 4 = 0 := fun w => by
    rw [hRk, hsk, mul_pow τ, sq τ, hτ, Real.sq_sqrt (by positivity)]
    rw [show 1 * (p.2 ^ 2 + ‖w‖ ^ 2) - ‖w‖ ^ 2 = p.2 ^ 2 - 0 ^ 2 by ring]
    exact hm
  have h1 : ((1, τ * √(p.2 ^ 2 + ‖(1 : ℂ)‖ ^ 2)) : ℂ × ℝ) ∉ axis := one_ne_zero
  have h2 : f 1 = j (handleMap a ε i (1, τ * √(p.2 ^ 2 + ‖(1 : ℂ)‖ ^ 2))) := P.apply_eq i _ h1
  obtain ⟨C, hC, h3, hC0, hC1⟩ := hold _ (P.notMem i _ h1) (h2 ▸ hf0 1)
  refine ⟨range f ∪ C, (isPreconnected_range hf).union (f 1) ⟨1, rfl⟩ (h2 ▸ h3) hC,
    Or.inl ⟨0, ?_⟩, ?_, hC1.imp fun _ h => ⟨Or.inr h.1, h.2⟩⟩
  · change k i (0, τ * √(p.2 ^ 2 + ‖(0 : ℂ)‖ ^ 2)) = k i p
    rw [norm_zero, sq (0 : ℝ), mul_zero, add_zero, hτp, ← hp0]
  · rintro x (⟨w, rfl⟩ | hx)
    exacts [hf0 w, hC0 x hx]

end Sutured.DiagramModel

end
