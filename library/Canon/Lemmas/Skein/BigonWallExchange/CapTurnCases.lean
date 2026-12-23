/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.BigonWallExchange.LevelCut
import Canon.Lemmas.Analysis.SmoothTransition

/-!
# The bands of the window of a cap moved to a turn of the strip

After the cap of the third germ of an exchange of states at a wall of the strip has been moved to
a turn of the strip, the bands of its window are of three kinds: bands of the turn, straight
bands over the end of a strand, and bands of a straightened squeezed strand.  This file proves
it from the description of the window: the legs outside the part which was moved last, the
ruled form with the levels `X'` inside it.  It is real analysis on the levels: the intermediate
value theorem on the level of a straightened strand.

## Main statements

* `Skein.Bigon.capTurn_band_cases`: every band of the window is of one of the three kinds.
-/

open scoped Manifold ContDiff
open Set Skein Skein.KRel

noncomputable section

namespace Skein.Bigon

variable {ψ : EuclideanHalfSpace 2 → Icc (0 : ℝ) 1 × ℝ} {f : ℝ → ℝ}

/-- A straight band over the end of the strand `bb`, at a level between the level `lg` and the
feet of the turn, is a straight band at a level of the wall side, or a band of the straightened
squeezed strand, whose levels run from the squeezed wall to `lg`. -/
private theorem straight_band_cases {r : Bool} {θ : ℝ → ℝ} {b : ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
    {σ lg ξ mm v₀ : ℝ} {d : Bool → ℝ} {lev : Bool → ℝ → ℝ} (bb : Bool)
    (hd : d bb ∈ Icc (0 : ℝ) (231 / 100))
    (hb : ∀ s, |s| ≤ σ → b s = stripPt v₀ (pictureEnd ψ f bb).1 (pictureEndHeight f bb s))
    (hfeet : cond r (v₀ < ξ + mm) (ξ + mm < v₀)) (hlow : cond r (lg ≤ v₀) (v₀ ≤ lg))
    (hlev : ContinuousOn (lev bb) (Icc 0 (d bb))) (hlev₀ : lev bb 0 = cond r (2 / 3) (1 / 3))
    (hlevd : lev bb (d bb) = lg)
    (hstr : ∀ e ∈ Icc 0 (d bb), ∀ s, straightStrand θ ψ f bb (e, s) =
      stripPt (lev bb e) (pictureEnd ψ f bb).1 (pictureEndHeight f bb s)) :
    (∃ (bb : Bool) (v : ℝ), cond r (2 / 3 ≤ v ∧ v < ξ + mm) (ξ + mm < v ∧ v ≤ 1 / 3) ∧
        ∀ s, |s| ≤ σ → b s = stripPt v (pictureEnd ψ f bb).1 (pictureEndHeight f bb s)) ∨
      ∃ (bb : Bool), ∃ e ∈ Icc (0 : ℝ) (231 / 100), ∀ s, |s| ≤ σ →
        b s = straightStrand θ ψ f bb (e, s) := by
  cases r
  · -- the left wall
    simp only [cond_false] at hfeet hlow hlev₀ ⊢
    rcases le_or_gt v₀ (1 / 3) with h3 | h3
    · exact Or.inl ⟨bb, v₀, ⟨hfeet, h3⟩, hb⟩
    · obtain ⟨e, he, hev⟩ := intermediate_value_Icc hd.1 hlev
        (show v₀ ∈ Icc (lev bb 0) (lev bb (d bb)) by
          rw [hlev₀, hlevd]
          exact ⟨h3.le, hlow⟩)
      refine Or.inr ⟨bb, e, ⟨he.1, he.2.trans hd.2⟩, fun s hs => ?_⟩
      rw [hb s hs, hstr e he s, hev]
  · -- the right wall
    simp only [cond_true] at hfeet hlow hlev₀ ⊢
    rcases le_or_gt (2 / 3) v₀ with h3 | h3
    · exact Or.inl ⟨bb, v₀, ⟨h3, hfeet⟩, hb⟩
    · obtain ⟨e, he, hev⟩ := intermediate_value_Icc' hd.1 hlev
        (show v₀ ∈ Icc (lev bb (d bb)) (lev bb 0) by
          rw [hlev₀, hlevd]
          exact ⟨hlow, h3.le⟩)
      refine Or.inr ⟨bb, e, ⟨he.1, he.2.trans hd.2⟩, fun s hs => ?_⟩
      rw [hb s hs, hstr e he s, hev]

/-- **The bands of the window of a cap moved to a turn.**  Let the bands `B x` of a window
`[t₀, t₁]` be, for the transversal parameters `|s| ≤ σ`: on `[t₀, x₁]` and on `[x₂, t₁]` the
bands of the straightened squeezed strands `o` and `!o` at the depths `D x`; on `[x₁, x₂]` the
bands ruled between the straight legs over the ends of the strands `o` and `!o`, with the
levels `X'` and the weight of a turn of centre `xc` and half-width `w`, where `X'` is the
parabola of the turn for `|x - xc| ≤ w`, lies before its feet elsewhere and not before a
level `lg`.  Let the level `lev bb` of the straightened strand `bb` run from the squeezed wall
to `lg` on the depths `[0, d bb]`, where the strand is straight, `d o` and `d (!o)` being the
depths at `x₁` and `x₂`.  Then every band
of the window is a band of the turn at a parameter of `[-1, 1]`, or a straight band over the
end of a strand at a level of the wall side before the feet of the turn, or a band of a
straightened squeezed strand at a depth of `[0, 231/100]`. -/
theorem capTurn_band_cases {r o : Bool} {θ : ℝ → ℝ} {B : ℝ → ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
    {t₀ t₁ x₁ x₂ xc w σ lg ξ mm : ℝ} {X' D : ℝ → ℝ} {d : Bool → ℝ} {lev : Bool → ℝ → ℝ}
    (hx : t₀ ≤ x₁ ∧ x₁ < xc - w ∧ 0 < w ∧ xc + w < x₂ ∧ x₂ ≤ t₁)
    (hDx₁ : D x₁ = d o) (hDx₂ : D x₂ = d (!o))
    (hDmem : ∀ x ∈ Icc t₀ t₁, D x ∈ Icc (0 : ℝ) (231 / 100))
    (hout₀ : ∀ x ∈ Icc t₀ x₁, ∀ s, |s| ≤ σ → B x s = straightStrand θ ψ f o (D x, s))
    (hout₁ : ∀ x ∈ Icc x₂ t₁, ∀ s, |s| ≤ σ → B x s = straightStrand θ ψ f (!o) (D x, s))
    (hin : ∀ x ∈ Icc x₁ x₂, ∀ s, |s| ≤ σ → B x s = stripPt (X' x)
      ((pictureEnd ψ f o).1 + Real.smoothTransition (((x - xc) / w + 1) / 2) *
        ((pictureEnd ψ f (!o)).1 - (pictureEnd ψ f o).1))
      ((1 - Real.smoothTransition (((x - xc) / w + 1) / 2)) * pictureEndHeight f o s +
        Real.smoothTransition (((x - xc) / w + 1) / 2) * pictureEndHeight f (!o) s))
    (hpar : ∀ x, |x - xc| ≤ w → X' x = ξ + mm * ((x - xc) / w) ^ 2)
    (hfeet : ∀ x ∈ Icc x₁ x₂, w < |x - xc| → cond r (X' x < ξ + mm) (ξ + mm < X' x))
    (hlow : ∀ x ∈ Icc x₁ x₂, cond r (lg ≤ X' x) (X' x ≤ lg))
    (hlev : ∀ bb, ContinuousOn (lev bb) (Icc 0 (d bb)))
    (hlev₀ : ∀ bb, lev bb 0 = cond r (2 / 3) (1 / 3))
    (hlevd : ∀ bb, lev bb (d bb) = lg)
    (hstr : ∀ bb, ∀ e ∈ Icc 0 (d bb), ∀ s, straightStrand θ ψ f bb (e, s) =
      stripPt (lev bb e) (pictureEnd ψ f bb).1 (pictureEndHeight f bb s)) :
    (∀ x ∈ Icc t₀ t₁,
      (∃ τ ∈ Icc (-1 : ℝ) 1, ∀ s, |s| ≤ σ → B x s =
        ((stripTurnPt (pictureEnd ψ f false) (pictureEnd ψ f true) ξ mm τ).1,
          (1 - Real.smoothTransition ((τ + 1) / 2)) * pictureEndHeight f false s +
            Real.smoothTransition ((τ + 1) / 2) * pictureEndHeight f true s)) ∨
      (∃ (bb : Bool) (v : ℝ), cond r (2 / 3 ≤ v ∧ v < ξ + mm) (ξ + mm < v ∧ v ≤ 1 / 3) ∧
        ∀ s, |s| ≤ σ → B x s = stripPt v (pictureEnd ψ f bb).1 (pictureEndHeight f bb s)) ∨
      ∃ (bb : Bool), ∃ e ∈ Icc (0 : ℝ) (231 / 100), ∀ s, |s| ≤ σ →
        B x s = straightStrand θ ψ f bb (e, s)) := by
  obtain ⟨h01, h1c, hw, hc2, h2t⟩ := hx
  -- the depths of the two cuts
  have hdo : d o ∈ Icc (0 : ℝ) (231 / 100) := by
    rw [← hDx₁]
    exact hDmem x₁ ⟨h01, by linarith⟩
  have hdn : d (!o) ∈ Icc (0 : ℝ) (231 / 100) := by
    rw [← hDx₂]
    exact hDmem x₂ ⟨by linarith, h2t⟩
  intro x hxt
  rcases le_or_gt x x₁ with hx1 | hx1
  · exact Or.inr (Or.inr ⟨o, D x, hDmem x hxt, hout₀ x ⟨hxt.1, hx1⟩⟩)
  rcases le_or_gt x₂ x with hx2 | hx2
  · exact Or.inr (Or.inr ⟨!o, D x, hDmem x hxt, hout₁ x ⟨hx2, hxt.2⟩⟩)
  have hxin : x ∈ Icc x₁ x₂ := ⟨hx1.le, hx2.le⟩
  rcases le_or_gt |x - xc| w with hturn | hleg
  · -- a band of the turn
    left
    have hu : (x - xc) / w ∈ Icc (-1 : ℝ) 1 := by
      obtain ⟨h1, h2⟩ := abs_le.1 hturn
      exact ⟨by rw [le_div_iff₀ hw]; linarith, by rw [div_le_iff₀ hw]; linarith⟩
    cases o
    · refine ⟨(x - xc) / w, hu, fun s hs => ?_⟩
      rw [hin x hxin s hs, hpar x hturn]
      simp [stripTurnPt, segPt, stripPt]
    · refine ⟨-((x - xc) / w), ⟨by linarith [hu.2], by linarith [hu.1]⟩, fun s hs => ?_⟩
      have h1 : Real.smoothTransition ((-((x - xc) / w) + 1) / 2) =
          1 - Real.smoothTransition (((x - xc) / w + 1) / 2) := by
        rw [← Real.smoothTransition_one_sub]
        congr 1
        ring
      rw [hin x hxin s hs, hpar x hturn]
      simp only [stripTurnPt, segPt, stripPt, Bool.not_true, neg_sq, Prod.fst_add, Prod.smul_fst,
        Prod.fst_sub, smul_eq_mul]
      rw [h1]
      refine Prod.ext (Prod.ext rfl ?_) ?_
      · simp only
        ring
      · simp only
        ring
  · -- a band of a leg
    right
    have hfx := hfeet x hxin hleg
    have hlx := hlow x hxin
    rcases lt_abs.1 hleg with h1 | h1
    · -- the second leg
      have hs1 : Real.smoothTransition (((x - xc) / w + 1) / 2) = 1 := by
        apply Real.smoothTransition.one_of_one_le
        have : 1 < (x - xc) / w := by rw [lt_div_iff₀ hw]; linarith
        linarith
      exact straight_band_cases (!o) hdn
        (fun s hs => by rw [hin x hxin s hs, hs1]; simp) hfx hlx (hlev (!o)) (hlev₀ (!o))
        (hlevd (!o)) (hstr (!o))
    · -- the first leg
      have hs0 : Real.smoothTransition (((x - xc) / w + 1) / 2) = 0 := by
        apply Real.smoothTransition.zero_of_nonpos
        have : (x - xc) / w < -1 := by rw [div_lt_iff₀ hw]; linarith
        linarith
      exact straight_band_cases o hdo
        (fun s hs => by rw [hin x hxin s hs, hs0]; simp) hfx hlx (hlev o) (hlev₀ o)
        (hlevd o) (hstr o)

end Skein.Bigon
