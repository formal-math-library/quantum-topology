/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.BigonWallExchange.LevelCut
import Canon.Lemmas.Analysis.SmoothTransition

/-!
# The bands which occur in the window of a cap moved to a turn of the strip

After the cap of the third germ of an exchange of states at a wall of the strip has been moved to
a turn of the strip, every band of the turn, every straight band over the end of a strand at a
level of the wall side before the feet of the turn, and every band of a straightened squeezed
strand occurs in its window.  This file proves it from the description of the window, by the
intermediate value theorem on the levels and on the depths.

## Main statements

* `Skein.Bigon.capTurn_band_exists`: all the bands of the three kinds occur in the window.
-/

open scoped Manifold ContDiff
open Set Skein Skein.KRel

noncomputable section

namespace Skein.Bigon

variable {ψ : EuclideanHalfSpace 2 → Icc (0 : ℝ) 1 × ℝ} {f : ℝ → ℝ}

/-- A straight band over the end of a strand, at a level between the level of the ends of the
inner window and the feet of the turn, occurs on the leg of this strand in the inner window. -/
private theorem exists_straight_band {r o : Bool} {B : ℝ → ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
    {x₁ x₂ xc w σ lg ξ mm : ℝ} {X' : ℝ → ℝ}
    (hx : x₁ < xc - w ∧ 0 < w ∧ xc + w < x₂)
    (hin : ∀ x ∈ Icc x₁ x₂, ∀ s, |s| ≤ σ → B x s = stripPt (X' x)
      ((pictureEnd ψ f o).1 + Real.smoothTransition (((x - xc) / w + 1) / 2) *
        ((pictureEnd ψ f (!o)).1 - (pictureEnd ψ f o).1))
      ((1 - Real.smoothTransition (((x - xc) / w + 1) / 2)) * pictureEndHeight f o s +
        Real.smoothTransition (((x - xc) / w + 1) / 2) * pictureEndHeight f (!o) s))
    (hX' : ContinuousOn X' (Icc x₁ x₂)) (hX'₁ : X' x₁ = lg) (hX'₂ : X' x₂ = lg)
    (hpar : ∀ x, |x - xc| ≤ w → X' x = ξ + mm * ((x - xc) / w) ^ 2) (bb : Bool) {v : ℝ}
    (hv : cond r (lg ≤ v ∧ v ≤ ξ + mm) (ξ + mm ≤ v ∧ v ≤ lg)) :
    ∃ x ∈ Icc x₁ x₂, ∀ s, |s| ≤ σ →
      B x s = stripPt v (pictureEnd ψ f bb).1 (pictureEndHeight f bb s) := by
  obtain ⟨h1c, hw, hc2⟩ := hx
  -- the levels of the feet of the turn
  have hfoot₀ : X' (xc - w) = ξ + mm := by
    rw [hpar (xc - w) (by rw [sub_sub_cancel_left, abs_neg, abs_of_pos hw]), sub_sub_cancel_left,
      neg_div, div_self hw.ne']
    ring
  have hfoot₁ : X' (xc + w) = ξ + mm := by
    rw [hpar (xc + w) (by rw [add_sub_cancel_left, abs_of_pos hw]), add_sub_cancel_left,
      div_self hw.ne']
    ring
  have hc₀ : ContinuousOn X' (Icc x₁ (xc - w)) :=
    hX'.mono (Icc_subset_Icc le_rfl (by linarith))
  have hc₁ : ContinuousOn X' (Icc (xc + w) x₂) :=
    hX'.mono (Icc_subset_Icc (by linarith) le_rfl)
  obtain rfl | rfl : bb = o ∨ bb = !o := by cases bb <;> cases o <;> simp
  · -- the first leg
    obtain ⟨x, hxm, hxv⟩ : ∃ x ∈ Icc x₁ (xc - w), X' x = v := by
      cases r
      · exact intermediate_value_Icc' h1c.le hc₀ (by rw [hfoot₀, hX'₁]; exact hv)
      · exact intermediate_value_Icc h1c.le hc₀ (by rw [hfoot₀, hX'₁]; exact hv)
    have hs0 : Real.smoothTransition (((x - xc) / w + 1) / 2) = 0 := by
      apply Real.smoothTransition.zero_of_nonpos
      have : (x - xc) / w ≤ -1 := by rw [div_le_iff₀ hw]; linarith [hxm.2]
      linarith
    refine ⟨x, ⟨hxm.1, by linarith [hxm.2]⟩, fun s hs => ?_⟩
    rw [hin x ⟨hxm.1, by linarith [hxm.2]⟩ s hs, hs0, hxv]
    simp
  · -- the second leg
    obtain ⟨x, hxm, hxv⟩ : ∃ x ∈ Icc (xc + w) x₂, X' x = v := by
      cases r
      · exact intermediate_value_Icc hc2.le hc₁ (by rw [hfoot₁, hX'₂]; exact hv)
      · exact intermediate_value_Icc' hc2.le hc₁ (by rw [hfoot₁, hX'₂]; exact hv)
    have hs1 : Real.smoothTransition (((x - xc) / w + 1) / 2) = 1 := by
      apply Real.smoothTransition.one_of_one_le
      have : 1 ≤ (x - xc) / w := by rw [le_div_iff₀ hw]; linarith [hxm.1]
      linarith
    refine ⟨x, ⟨by linarith [hxm.1], hxm.2⟩, fun s hs => ?_⟩
    rw [hin x ⟨by linarith [hxm.1], hxm.2⟩ s hs, hs1, hxv]
    simp

/-- **The bands which occur in the window of a cap moved to a turn.**  Let the bands `B x` of a
window `[t₀, t₁]` be, for the transversal parameters `|s| ≤ σ`: on `[t₀, x₁]` and on `[x₂, t₁]`
the bands of the straightened squeezed strands `o` and `!o` at the depths `D x`, which go from
`231/100` at `t₀`, `t₁` to `d o`, `d (!o)` at `x₁`, `x₂`; on `[x₁, x₂]` the bands ruled between
the straight legs over the ends of the strands `o` and `!o`, with the levels `X'` and the weight
of a turn of centre `xc` and half-width `w`, where `X'` is the parabola of the turn for
`|x - xc| ≤ w` and is the level `lg` at `x₁`, `x₂`.  Let the level `lev bb` of the straightened
strand `bb` lie between `lg` and the squeezed wall on the depths `[0, d bb]`, where the strand
is straight.  Then every band of the turn at a parameter of `[-1, 1]`, every straight band over
the end of a strand at a level of the wall side before the feet of the turn, and every band of
a straightened squeezed strand at a depth of `[0, 231/100]` is a band of the window. -/
theorem capTurn_band_exists {r o : Bool} {θ : ℝ → ℝ} {B : ℝ → ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
    {t₀ t₁ x₁ x₂ xc w σ lg ξ mm : ℝ} {X' D : ℝ → ℝ} {d : Bool → ℝ} {lev : Bool → ℝ → ℝ}
    (hx : t₀ ≤ x₁ ∧ x₁ < xc - w ∧ 0 < w ∧ xc + w < x₂ ∧ x₂ ≤ t₁)
    (hD : ContinuousOn D (Icc t₀ t₁)) (hD₀ : D t₀ = 231 / 100) (hD₁ : D t₁ = 231 / 100)
    (hDx₁ : D x₁ = d o) (hDx₂ : D x₂ = d (!o))
    (hDmem : ∀ x ∈ Icc t₀ t₁, D x ∈ Icc (0 : ℝ) (231 / 100))
    (hout₀ : ∀ x ∈ Icc t₀ x₁, ∀ s, |s| ≤ σ → B x s = straightStrand θ ψ f o (D x, s))
    (hout₁ : ∀ x ∈ Icc x₂ t₁, ∀ s, |s| ≤ σ → B x s = straightStrand θ ψ f (!o) (D x, s))
    (hin : ∀ x ∈ Icc x₁ x₂, ∀ s, |s| ≤ σ → B x s = stripPt (X' x)
      ((pictureEnd ψ f o).1 + Real.smoothTransition (((x - xc) / w + 1) / 2) *
        ((pictureEnd ψ f (!o)).1 - (pictureEnd ψ f o).1))
      ((1 - Real.smoothTransition (((x - xc) / w + 1) / 2)) * pictureEndHeight f o s +
        Real.smoothTransition (((x - xc) / w + 1) / 2) * pictureEndHeight f (!o) s))
    (hX' : ContinuousOn X' (Icc x₁ x₂)) (hX'₁ : X' x₁ = lg) (hX'₂ : X' x₂ = lg)
    (hpar : ∀ x, |x - xc| ≤ w → X' x = ξ + mm * ((x - xc) / w) ^ 2)
    (hlevm : ∀ bb, ∀ e ∈ Icc 0 (d bb),
      cond r (lg ≤ lev bb e ∧ lev bb e ≤ 2 / 3) (1 / 3 ≤ lev bb e ∧ lev bb e ≤ lg))
    (hstr : ∀ bb, ∀ e ∈ Icc 0 (d bb), ∀ s, straightStrand θ ψ f bb (e, s) =
      stripPt (lev bb e) (pictureEnd ψ f bb).1 (pictureEndHeight f bb s))
    (hξ : cond r (mm < 0 ∧ 5 / 6 < ξ + mm ∧ ξ < 1) (0 < mm ∧ ξ + mm < 1 / 6 ∧ 0 < ξ)) :
    (∀ τ ∈ Icc (-1 : ℝ) 1, ∃ x ∈ Icc t₀ t₁, ∀ s, |s| ≤ σ → B x s =
      ((stripTurnPt (pictureEnd ψ f false) (pictureEnd ψ f true) ξ mm τ).1,
        (1 - Real.smoothTransition ((τ + 1) / 2)) * pictureEndHeight f false s +
          Real.smoothTransition ((τ + 1) / 2) * pictureEndHeight f true s)) ∧
    (∀ (bb : Bool) (v : ℝ), cond r (2 / 3 ≤ v ∧ v < ξ + mm) (ξ + mm < v ∧ v ≤ 1 / 3) →
      ∃ x ∈ Icc t₀ t₁, ∀ s, |s| ≤ σ → B x s =
        stripPt v (pictureEnd ψ f bb).1 (pictureEndHeight f bb s)) ∧
    ∀ (bb : Bool), ∀ e ∈ Icc (0 : ℝ) (231 / 100), ∃ x ∈ Icc t₀ t₁, ∀ s, |s| ≤ σ →
      B x s = straightStrand θ ψ f bb (e, s) := by
  obtain ⟨h01, h1c, hw, hc2, h2t⟩ := hx
  have hsub : Icc x₁ x₂ ⊆ Icc t₀ t₁ := Icc_subset_Icc h01 h2t
  -- the depths of the two cuts
  have hdo : d o ∈ Icc (0 : ℝ) (231 / 100) := by
    rw [← hDx₁]
    exact hDmem x₁ ⟨h01, by linarith⟩
  have hdn : d (!o) ∈ Icc (0 : ℝ) (231 / 100) := by
    rw [← hDx₂]
    exact hDmem x₂ ⟨by linarith, h2t⟩
  have hd : ∀ bb, d bb ∈ Icc (0 : ℝ) (231 / 100) := by
    intro bb
    obtain rfl | rfl : bb = o ∨ bb = !o := by cases bb <;> cases o <;> simp
    · exact hdo
    · exact hdn
  -- the level of the ends of the inner window, against the squeezed wall
  have hlg : cond r (lg ≤ 2 / 3) (1 / 3 ≤ lg) := by
    have h := hlevm o 0 ⟨le_rfl, hdo.1⟩
    cases r
    · exact h.1.trans h.2
    · exact h.1.trans h.2
  have hstraight := fun (bb : Bool) (v : ℝ)
      (hv : cond r (lg ≤ v ∧ v ≤ ξ + mm) (ξ + mm ≤ v ∧ v ≤ lg)) =>
    exists_straight_band (ψ := ψ) (f := f) (B := B) ⟨h1c, hw, hc2⟩ hin hX' hX'₁ hX'₂ hpar bb hv
  refine ⟨fun τ hτ => ?_, fun bb v hv => ?_, fun bb e he => ?_⟩
  · -- the bands of the turn
    have hmem : ∀ u ∈ Icc (-1 : ℝ) 1, xc + w * u ∈ Icc x₁ x₂ ∧ |xc + w * u - xc| ≤ w ∧
        (xc + w * u - xc) / w = u := by
      intro u hu
      have h1 : w * u ≤ w := by nlinarith [hu.2]
      have h2 : -w ≤ w * u := by nlinarith [hu.1]
      refine ⟨⟨by linarith, by linarith⟩, ?_, ?_⟩
      · rw [add_sub_cancel_left, abs_le]
        exact ⟨h2, h1⟩
      · rw [add_sub_cancel_left, mul_div_cancel_left₀ u hw.ne']
    cases o
    · obtain ⟨hm, habs, hdiv⟩ := hmem τ hτ
      refine ⟨xc + w * τ, hsub hm, fun s hs => ?_⟩
      rw [hin _ hm s hs, hpar _ habs, hdiv]
      simp [stripTurnPt, segPt, stripPt]
    · obtain ⟨hm, habs, hdiv⟩ := hmem (-τ) ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
      refine ⟨xc + w * -τ, hsub hm, fun s hs => ?_⟩
      have h1 : Real.smoothTransition ((-τ + 1) / 2) =
          1 - Real.smoothTransition ((τ + 1) / 2) := by
        rw [← Real.smoothTransition_one_sub]
        congr 1
        ring
      rw [hin _ hm s hs, hpar _ habs, hdiv, h1]
      simp only [stripTurnPt, segPt, stripPt, Bool.not_true, neg_sq, Prod.fst_add, Prod.smul_fst,
        Prod.fst_sub, smul_eq_mul]
      refine Prod.ext (Prod.ext rfl ?_) ?_
      · simp only
        ring
      · simp only
        ring
  · -- the straight bands of the wall side
    obtain ⟨x, hxm, hxb⟩ := hstraight bb v (by
      cases r
      · exact ⟨hv.1.le, hv.2.trans hlg⟩
      · exact ⟨hlg.trans hv.1, hv.2.le⟩)
    exact ⟨x, hsub hxm, hxb⟩
  · -- the bands of the straightened squeezed strands
    rcases le_total e (d bb) with hed | hed
    · -- up to the depth of the cut the strand is straight
      have hem : e ∈ Icc 0 (d bb) := ⟨he.1, hed⟩
      have hl := hlevm bb e hem
      obtain ⟨x, hxm, hxb⟩ := hstraight bb (lev bb e) (by
        cases r
        · exact ⟨by linarith [hξ.2.1, hl.1], hl.2⟩
        · exact ⟨hl.1, by linarith [hξ.2.1, hl.2]⟩)
      exact ⟨x, hsub hxm, fun s hs => by rw [hxb s hs, hstr bb e hem s]⟩
    · -- beyond it the band is a band of a leg outside the inner window
      obtain rfl | rfl : bb = o ∨ bb = !o := by cases bb <;> cases o <;> simp
      · obtain ⟨x, hxm, hxe⟩ := intermediate_value_Icc' h01
          (hD.mono (Icc_subset_Icc le_rfl (by linarith)))
          (show e ∈ Icc (D x₁) (D t₀) by rw [hDx₁, hD₀]; exact ⟨hed, he.2⟩)
        refine ⟨x, ⟨hxm.1, by linarith [hxm.2]⟩, fun s hs => ?_⟩
        rw [hout₀ x hxm s hs, hxe]
      · obtain ⟨x, hxm, hxe⟩ := intermediate_value_Icc h2t
          (hD.mono (Icc_subset_Icc (by linarith) le_rfl))
          (show e ∈ Icc (D x₂) (D t₁) by rw [hDx₂, hD₁]; exact ⟨hed, he.2⟩)
        refine ⟨x, ⟨by linarith [hxm.1], hxm.2⟩, fun s hs => ?_⟩
        rw [hout₁ x hxm s hs, hxe]

end Skein.Bigon
