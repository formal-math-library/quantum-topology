/-
The field of a guide in the neck and at the end.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GuideFrame

/-!
# The end of a guide

At the end the curve of a guide is a fixed line, and the field follows the lines. In the neck before
it the component of the field along the lines changes slowly with the time.
-/

open Set Topology
open scoped ContDiff

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {σ K κ ℓ η w δ k d μ D : ℝ} {ν : ℂ × ℝ → ℂ} {r h : ℝ → ℝ} {ξ : ℝ × ℝ → ℂ}
  {V : ℝ × ℂ × ℝ → ℂ × ℝ} {q : ℝ × ℝ}

namespace IsSqueezedGuide

variable (G : IsSqueezedGuide σ K κ ℓ η k d μ D ν r h ξ V)

include G

theorem fderiv_eq_zero (hq : q.2 ∈ Ioo (D - μ) D) : ξ q = 0 ∧ fderiv ℝ ξ q = 0 := by
  have h1 : ξ =ᶠ[𝓝 q] fun _ => 0 := by
    filter_upwards [(isOpen_Ioo.preimage continuous_snd).mem_nhds hq] with x hx
      using G.isGuide.curve_eq_zero x.1 x.2 ⟨hx.1.le, hx.2⟩
  exact ⟨h1.eq_of_nhds, by rw [h1.fderiv_eq]; simp⟩

/-- In the end the field follows the lines. -/
theorem guideField_eq_end (H : IsSqueezedStrip w δ k d ν r) (hq : q.2 ∈ Ioo (D - μ) D) :
    guideField ξ V q = (0, 1) := by
  obtain ⟨h1, h2⟩ := G.fderiv_eq_zero hq
  have h3 : q.2 ∈ Ioo 0 D := ⟨by linarith [G.length_pos H, hq.1], hq.2⟩
  obtain ⟨c, h4, h5⟩ := G.isGuide.exists_smul_eq q.1 q.2 h3
  have h6 := G.isGuide.turnSq_eq_one q.1 q.2 h3
  have h7 : c • guideField ξ V q = (0, 1) := by
    refine h5.trans ?_
    simp [h2, quarterTurn]
  have h8 : guideField ξ V q = (0, c⁻¹) := by
    rw [← inv_smul_smul₀ h4.ne' (guideField ξ V q), h7]
    simp
  have h9 : c⁻¹ ^ 2 = 1 := by
    have h10 : turnSq (stripTurn μ ν h (ξ q, q.2)) (guideField ξ V q) = 1 := h6
    rw [h8] at h10
    simpa [turnSq, quarterTurn] using h10
  have h10 : c⁻¹ = 1 := (pow_eq_one_iff_of_nonneg (inv_pos.2 h4).le two_ne_zero).1 h9
  rw [h8, h10]

theorem contDiffAt_guideField (H : IsSqueezedStrip w δ k d ν r) (hℓ : 0 < ℓ) (hq : q.2 ∈ Ioo 0 D) :
    ContDiffAt ℝ ∞ (guideField ξ V) q := by
  have h1 : ContDiffAt ℝ ∞ ξ q := G.isGuide.contDiffOn_curve.contDiffAt
    ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨trivial, by linarith [hq.1], hq.2⟩)
  exact ContDiffAt.comp (g := V) (f := fun q : ℝ × ℝ => (q.1, ξ q, q.2)) q (G.contDiffAt_field H hq)
    (contDiffAt_fst.prodMk (h1.prodMk contDiffAt_snd))

theorem fderiv_guideField (H : IsSqueezedStrip w δ k d ν r) (hℓ : 0 < ℓ) (hq : q.2 ∈ Ioo 0 D)
    (a : ℝ × ℝ) : fderiv ℝ (fun q => (guideField ξ V q).2) q a =
      (fderiv ℝ V (q.1, ξ q, q.2) (a.1, fderiv ℝ ξ q a, a.2)).2 :=
  congrArg (· a) (hasFDerivAt_guideField (G.isGuide.hasFDerivAt_curve
    ⟨by linarith [hq.1], hq.2⟩).differentiableAt (G.differentiableAt_field H hq)).snd.fderiv

/-- In the neck the second component of the field changes slowly with the time. -/
theorem abs_fderiv_guideField_le (H : IsSqueezedStrip w δ k d ν r) (hℓ : 0 < ℓ) (hK : 0 ≤ K)
    (hq : q.2 ∈ Ico (D - μ * (d + 1)) D) :
    |fderiv ℝ (fun q => (guideField ξ V q).2) q (1, 0)| ≤ K * (d + 1) * Real.exp (-κ * |q.1|) := by
  set v : ℝ × ℝ → ℝ := fun q => (guideField ξ V q).2 with hv
  have hμ := G.isStripHeight.pos
  have hμ1 := G.isStripHeight.le_one
  have hd := H.one_le
  have h1 (t : ℝ) (ht : t ∈ Ioo (D - μ) D) : fderiv ℝ v (q.1, t) = 0 := by
    have : v =ᶠ[𝓝 (q.1, t)] fun _ => 1 := by
      filter_upwards [(isOpen_Ioo.preimage continuous_snd).mem_nhds (show (q.1, t).2 ∈ _ from ht)]
        with x hx
      simp only [hv, G.guideField_eq_end H hx]
    rw [this.fderiv_eq]
    simp
  have h2 (t : ℝ) (ht : t ∈ Ioo μ D) : HasDerivAt (fun t => fderiv ℝ v (q.1, t) (1, 0))
      (fderiv ℝ (fun x => fderiv ℝ v x (0, 1)) (q.1, t) (1, 0)) t := by
    have e1 : ContDiffAt ℝ ∞ v (q.1, t) := (G.contDiffAt_guideField H hℓ ⟨hμ.trans ht.1, ht.2⟩).snd
    have e2 : HasFDerivAt (fderiv ℝ v) (fderiv ℝ (fderiv ℝ v) (q.1, t)) (q.1, t) :=
      ((e1.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
    have e3 (b : ℝ × ℝ) : HasFDerivAt (fun x => fderiv ℝ v x b)
        ((fderiv ℝ (fderiv ℝ v) (q.1, t)).flip b) (q.1, t) := by
      simpa using e2.clm_apply (hasFDerivAt_const b (q.1, t))
    have e4 := (contDiffAt_infty.1 e1 2).isSymmSndFDerivAt (by simp) (0, 1) (1, 0)
    rw [(e3 (0, 1)).fderiv, ContinuousLinearMap.flip_apply, ← e4]
    exact (e3 (1, 0)).comp_hasDerivAt t ((hasDerivAt_const t q.1).prodMk (hasDerivAt_id t))
  obtain ht | ht := le_or_gt (D - μ / 2) q.2
  · have := h1 q.2 ⟨by linarith, hq.2⟩
    rw [Prod.mk.eta] at this
    rw [this]
    simp
    positivity
  · have h3 (t : ℝ) (ht : t ∈ Icc q.2 (D - μ / 2)) : t ∈ Ioo μ D :=
      ⟨by linarith [ht.1, hq.1, G.isStripHeight.lt], by linarith [ht.2]⟩
    have h4 := norm_image_sub_le_of_norm_deriv_le_segment'
      (f := fun t => fderiv ℝ v (q.1, t) (1, 0)) (C := K / μ * Real.exp (-κ * |q.1|))
      (fun t ht' => (h2 t (h3 t ht')).hasDerivWithinAt)
      (fun t ht' => (G.isGuide.abs_fderiv_le q.1 t (h3 t (Ico_subset_Icc_self ht'))).trans (by
        gcongr
        split_ifs
        · exact le_div_self hK hμ hμ1
        · rfl)) (D - μ / 2) ⟨ht.le, le_rfl⟩
    simp only [h1 (D - μ / 2) ⟨by linarith, by linarith⟩, zero_apply, zero_sub,
      norm_neg, Prod.mk.eta] at h4
    refine h4.trans ?_
    calc _ ≤ K / μ * Real.exp (-κ * |q.1|) * (μ * (d + 1)) := by
          gcongr
          linarith [hq.1]
      _ = _ := by field_simp

end IsSqueezedGuide

end SeibergWitten.HeegaardPlug
