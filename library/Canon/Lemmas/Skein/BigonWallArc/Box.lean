/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.BigonWallArc.Basic
import Canon.Lemmas.Skein.TangleBands

/-!
# A free box at the wall for the finger of a trivial arc

A tangle of the thickened strip which does not meet the half-ball of a chart at a wall leaves
free a whole box at the wall round the point `(ψ 0, f (1/2))` of the half-ball: the tangle is
closed.  If the half-ball lies in a gap of the ends on the wall, the box can be taken over a
rectangle of the wall which lies in a gap of the ends.

## Main statement

* `Skein.Bigon.exists_wallBox`
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Skein.Bigon

variable {n m : ℕ} {c : Fin n → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
  {a : Fin m → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ} {ψ : EuclideanHalfSpace 2 → Icc (0 : ℝ) 1 × ℝ}
  {f : ℝ → ℝ}

/-- **A free box at the wall.**  Let a tangle of the thickened strip not meet the image of the
standard half-ball under a chart `ψ` at a wall and a change of heights `f`, the half-ball lying
in a gap of the ends of the tangle on this wall.  Round the point `(ψ 0, f (1/2))` of the wall
there is a box at the wall, of depth `r < 1/6`, over a rectangle `[y₀, y₁] × [h₀, h₁]` of the
wall in a gap of the ends, which no core of the tangle meets. -/
theorem exists_wallBox
    (hc : IsTangleParam ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) c a) (hf : IsHeightChange f)
    (hdisj : Disjoint (Prod.map ψ f '' standardHalfBall) (bandSystemSet c a))
    (hgap : IsWallGap a ψ f) :
    ∃ r y₀ y₁ h₀ h₁ : ℝ, 0 < r ∧ r < 1 / 6 ∧ y₀ < (ψ 0).2 ∧ (ψ 0).2 < y₁ ∧ h₀ < f (1 / 2) ∧
      f (1 / 2) < h₁ ∧ IsGapRect a ((ψ 0).1 : ℝ) y₀ y₁ h₀ h₁ ∧
      (∀ i s, c i (s, 0) ∉ wallBox ((ψ 0).1 : ℝ) r (Icc y₀ y₁ ×ˢ Icc h₀ h₁)) ∧
      ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, a j (t, 0) ∉ wallBox ((ψ 0).1 : ℝ) r (Icc y₀ y₁ ×ˢ Icc h₀ h₁) := by
  have hm : StrictMono f := strictMono_of_deriv_pos hf.2
  -- the point of the wall lies in the half-ball, off the tangle, which is closed
  have h0 : (0 : EuclideanHalfSpace 2).1 0 = 0 ∧ |(0 : EuclideanHalfSpace 2).1 1| ≤ 3 := by
    refine ⟨rfl, ?_⟩
    change |(0 : ℝ)| ≤ 3
    norm_num
  have h0D : (0 : EuclideanHalfSpace 2) ∈ standardHalfDisc := by
    intro k
    change |(0 : ℝ)| ≤ 3
    norm_num
  have hP : ((ψ 0, f (1 / 2)) : (Icc (0 : ℝ) 1 × ℝ) × ℝ) ∈ Prod.map ψ f '' standardHalfBall :=
    ⟨(0, 1 / 2), ⟨h0D, by norm_num, by norm_num⟩, rfl⟩
  have hPc : (bandSystemSet c a)ᶜ ∈ 𝓝 ((ψ 0, f (1 / 2)) : (Icc (0 : ℝ) 1 × ℝ) × ℝ) :=
    hc.1.isCompact.isClosed.isOpen_compl.mem_nhds (disjoint_left.1 hdisj hP)
  obtain ⟨ε₀, hε₀, hball⟩ := Metric.mem_nhds_iff.1 hPc
  -- the second coordinates of the ends on the wall stay away from that of the point
  have hK : ({y | ∃ (j : Fin m) (b : Bool), ((a j (endParam b, 0)).1.1 : ℝ) = ((ψ 0).1 : ℝ) ∧
      y = (a j (endParam b, 0)).1.2} : Set ℝ).Finite := by
    refine (finite_range fun e : Fin m × Bool => (a e.1 (endParam e.2, 0)).1.2).subset ?_
    rintro y ⟨j, b, -, rfl⟩
    exact ⟨(j, b), rfl⟩
  have hKc : ({y | ∃ (j : Fin m) (b : Bool), ((a j (endParam b, 0)).1.1 : ℝ) = ((ψ 0).1 : ℝ) ∧
      y = (a j (endParam b, 0)).1.2} : Set ℝ)ᶜ ∈ 𝓝 (ψ 0).2 := by
    refine hK.isClosed.isOpen_compl.mem_nhds ?_
    rintro ⟨j, b, hjb, hy⟩
    rcases hgap j b hjb with h | h
    · exact (h.2 0 h0.1 h0.2).ne' hy
    · exact (h.2 0 h0.1 h0.2).ne hy
  obtain ⟨ε₁, hε₁, hball₁⟩ := Metric.mem_nhds_iff.1 hKc
  have hf1 : 0 < f (1 / 2) - f (-3) := sub_pos.2 (hm (by norm_num))
  have hf2 : 0 < f 3 - f (1 / 2) := sub_pos.2 (hm (by norm_num))
  obtain ⟨ε, hε, hεlt⟩ : ∃ ε : ℝ, 0 < ε ∧ ε < min (min ε₀ ε₁)
      (min (1 / 6) (min (f (1 / 2) - f (-3)) (f 3 - f (1 / 2)))) :=
    exists_between (lt_min (lt_min hε₀ hε₁) (lt_min (by norm_num) (lt_min hf1 hf2)))
  simp only [lt_min_iff] at hεlt
  obtain ⟨⟨hε0, hε1⟩, hε6, hεf1, hεf2⟩ := hεlt
  -- no point of the tangle lies in the box
  have hfree : ∀ p ∈ bandSystemSet c a, p ∉ wallBox ((ψ 0).1 : ℝ) ε
      (Icc ((ψ 0).2 - ε) ((ψ 0).2 + ε) ×ˢ Icc (f (1 / 2) - ε) (f (1 / 2) + ε)) := by
    rintro p hp ⟨h1, h2, h3⟩
    refine hball (Metric.mem_ball.2 ?_) hp
    rw [Prod.dist_eq, Prod.dist_eq, max_lt_iff, max_lt_iff, Subtype.dist_eq, Real.dist_eq,
      Real.dist_eq, Real.dist_eq]
    refine ⟨⟨lt_of_le_of_lt h1 hε0, ?_⟩, ?_⟩
    · rw [abs_lt]
      exact ⟨by linarith [h2.1], by linarith [h2.2]⟩
    · rw [abs_lt]
      exact ⟨by linarith [h3.1], by linarith [h3.2]⟩
  refine ⟨ε, (ψ 0).2 - ε, (ψ 0).2 + ε, f (1 / 2) - ε, f (1 / 2) + ε, hε, hε6, by linarith,
    by linarith, by linarith, by linarith, fun j b hjb => ?_, fun i s => ?_, fun j t ht => ?_⟩
  · have hfar : ε₁ ≤ |(a j (endParam b, 0)).1.2 - (ψ 0).2| := by
      by_contra hlt
      exact hball₁ (Metric.mem_ball.2 (by rw [Real.dist_eq]; exact not_le.1 hlt)) ⟨j, b, hjb, rfl⟩
    rcases hgap j b hjb with h | h
    · have h1 := h.2 0 h0.1 h0.2
      rw [abs_of_neg (sub_neg.2 h1)] at hfar
      exact Or.inl ⟨by linarith, by linarith [h.1]⟩
    · have h1 := h.2 0 h0.1 h0.2
      rw [abs_of_pos (sub_pos.2 h1)] at hfar
      exact Or.inr ⟨by linarith, by linarith [h.1]⟩
  · exact hfree _ (Or.inl ⟨i, s, 0, by norm_num, rfl⟩)
  · exact hfree _ (Or.inr (mem_iUnion.2 ⟨j, (t, 0), ⟨ht, by norm_num, by norm_num⟩, rfl⟩))

end Skein.Bigon
