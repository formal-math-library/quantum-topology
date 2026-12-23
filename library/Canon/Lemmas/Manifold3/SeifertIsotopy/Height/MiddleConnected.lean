/-
The saddle surface is connected.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.Model.Sheet
import Mathlib.Analysis.Convex.PathConnected

/-!
# The saddle surface is connected

The two sheets over the strips `[0, 1/2] × ℝ` and `[1/2, 1] × ℝ` cover the saddle surface and
meet over `(1/2, 0)`.

## Main results

* `Manifold3.SeifertIsotopy.IsSaddleProfile.isPreconnected_saddleSurface`
-/

open Set Function Filter Topology Real

noncomputable section

namespace Manifold3.SeifertIsotopy.IsSaddleProfile

open Blowup

variable {g : ℂ → ℝ} (hg : IsSaddleProfile g)
include hg

/-- **The saddle surface is connected.** -/
theorem isPreconnected_saddleSurface : IsPreconnected (saddleSurface g) := by
  let F : ℝ → ℝ × ℝ → Circle × ℂ := fun σ q => (Circle.exp (2 * π * q.2), hg.sheet σ q)
  have hA : ∀ σ a b : ℝ, IsPreconnected (F σ '' (Icc a b ×ˢ univ)) := fun σ a b =>
    ((convex_Icc a b).prod convex_univ).isPreconnected.image _
      (((Circle.exp.continuous.comp (continuous_const.mul continuous_snd)).prodMk
        (hg.continuous_sheet σ)).continuousOn)
  have hpos : ∀ x ∈ Icc (0 : ℝ) (1 / 2), 0 ≤ sin (2 * π * x) := fun x hx =>
    sin_nonneg_of_nonneg_of_le_pi (mul_nonneg two_pi_pos.le hx.1) (by nlinarith [pi_pos, hx.2])
  have hneg : ∀ x ∈ Icc (1 / 2 : ℝ) 1, sin (2 * π * x) ≤ 0 := fun x hx => by
    rw [show 2 * π * x = 2 * π * (x - 1 / 2) + π by ring, sin_add_pi, neg_nonpos]
    exact hpos _ ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hU : saddleSurface g = F 1 '' (Icc 0 (1 / 2) ×ˢ univ) ∪ F (-1) '' (Icc (1 / 2) 1 ×ˢ univ) := by
    refine Subset.antisymm (fun p hp => ?_) (union_subset ?_ ?_)
    · obtain ⟨σ, q, hσ, hs, hx, -, hψ, he⟩ := hg.exists_sheet_eq hp
      rcases hσ with rfl | rfl
      · refine Or.inl ⟨q, ⟨⟨hx.1, le_of_not_gt fun h => ?_⟩, trivial⟩, Prod.ext hψ he⟩
        have h1 : 0 < sin (2 * π * (q.1 - 1 / 2)) := sin_pos_of_pos_of_lt_pi
          (mul_pos two_pi_pos (by linarith)) (by nlinarith [pi_pos, hx.2])
        rw [show 2 * π * q.1 = 2 * π * (q.1 - 1 / 2) + π by ring, sin_add_pi] at hs
        linarith
      · rcases eq_or_lt_of_le hx.1 with h0 | h0
        · refine Or.inr ⟨(q.1 + 1, q.2), ⟨⟨by linarith, by linarith⟩, trivial⟩, Prod.ext hψ ?_⟩
          have h2 := hg.sheet_add_half (-1) q 2 0
          norm_num at h2
          exact h2.trans he
        · refine Or.inr ⟨q, ⟨⟨le_of_not_gt fun h => ?_, hx.2.le⟩, trivial⟩, Prod.ext hψ he⟩
          have h1 : 0 < sin (2 * π * q.1) := sin_pos_of_pos_of_lt_pi
            (mul_pos two_pi_pos h0) (by nlinarith [pi_pos])
          linarith
    · rintro _ ⟨q, hq, rfl⟩
      exact hg.sheet_mem (Or.inl rfl) (by rw [one_mul]; exact hpos _ hq.1)
    · rintro _ ⟨q, hq, rfl⟩
      exact hg.sheet_mem (Or.inr rfl) (by linarith [hneg _ hq.1])
  rw [hU]
  refine IsPreconnected.union (F 1 (1 / 2, 0)) ⟨_, ⟨by norm_num, trivial⟩, rfl⟩
    ⟨(1 / 2, 0), ⟨by norm_num, trivial⟩, ?_⟩ (hA _ _ _) (hA _ _ _)
  have h0 : hg.rootRe ((1 / 2 : ℝ), (0 : ℝ)) = 0 :=
    hg.rootRe_eq_zero (by rw [show 2 * π * (1 / 2) = π by ring, sin_pi]) (by simp)
  refine Prod.ext rfl ?_
  simp only [F, sheet, h0, mul_zero]

end Manifold3.SeifertIsotopy.IsSaddleProfile

end
