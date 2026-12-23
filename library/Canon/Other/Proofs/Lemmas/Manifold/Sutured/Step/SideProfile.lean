import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Step.ShiftProfile

/-!
# A shift profile on either side of the sutures

The shift profile climbs on the positive side of zero; its mirror image climbs on the negative
side and turns into the same cut angle above the scale. A side `o` between zero and one mixes the
two, and on the edge the result is the mixture of two monotone steps, one in `[0, w]` and one in
`[-w, 0]`.

## Main definitions

* `Canon.Sutured.sideProfile`
-/

noncomputable section

open Real Set Filter
open scoped ContDiff Topology Real

namespace Canon.Sutured

/-- The shift profile mixed with its mirror image by the weight `o`. -/
def sideProfile (o w σ h : ℝ) : ℝ :=
  (1 - o) * shiftProfile w σ h + o * (1 - shiftProfile w (-σ) h)

variable {o w σ h : ℝ}

theorem sideProfile_mem_Icc (ho : o ∈ Icc (0 : ℝ) 1) (w σ h : ℝ) :
    sideProfile o w σ h ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨ho0, ho1⟩ := ho
  obtain ⟨h1, h2⟩ := shiftProfile_mem_Icc w σ h
  obtain ⟨h3, h4⟩ := shiftProfile_mem_Icc w (-σ) h
  unfold sideProfile
  constructor <;> nlinarith

theorem sideProfile_of_ge (hw : 0 < w) (hh : w ≤ h) (o σ : ℝ) :
    sideProfile o w σ h = cutAngle σ h := by
  rw [sideProfile, shiftProfile_of_ge hw hh, shiftProfile_of_ge hw hh, cutAngle_neg]
  ring

theorem sideProfile_of_le (hw : 0 < w) (hh : h ≤ w / 2) (o σ : ℝ) :
    sideProfile o w σ h =
      (1 - o) * smoothTransition (σ / w) + o * (1 - smoothTransition (-σ / w)) := by
  rw [sideProfile, shiftProfile_of_le hw hh, shiftProfile_of_le hw hh]

/-- At the sutures and low height the mixture is the side. -/
theorem sideProfile_zero (hw : 0 < w) (hh : h ≤ w / 2) (o : ℝ) : sideProfile o w 0 h = o := by
  rw [sideProfile_of_le hw hh, neg_zero, zero_div, smoothTransition.zero]
  ring

theorem contDiff_sideProfile (hw : 0 < w) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => sideProfile p.1 w p.2.1 p.2.2 :=
  ((contDiff_const.sub contDiff_fst).mul ((contDiff_shiftProfile hw).comp contDiff_snd)).add
    (contDiff_fst.mul (contDiff_const.sub ((contDiff_shiftProfile hw).comp
      ((contDiff_fst.comp contDiff_snd).neg.prodMk (contDiff_snd.comp contDiff_snd)))))

theorem hasDerivAt_sideProfile (hw : 0 < w) (o σ h : ℝ) :
    HasDerivAt (fun s => sideProfile o w s h)
      ((1 - o) * deriv (fun s => shiftProfile w s h) σ +
        o * deriv (fun s => shiftProfile w s h) (-σ)) σ := by
  have hd : ∀ t, HasDerivAt (fun s => shiftProfile w s h)
      (deriv (fun s => shiftProfile w s h) t) t := fun t =>
    (hasDerivAt_shiftProfile hw t h).differentiableAt.hasDerivAt
  have hn := ((hd (-σ)).comp σ (hasDerivAt_id' σ).neg).const_sub 1
  exact (((hd σ).const_mul (1 - o)).add (hn.const_mul o)).congr_deriv (by ring)

variable {σ₀ : ℝ}

/-- Far from zero the mixture is near a whole number, the same for all sides. -/
theorem sideProfile_near_whole (hσ₀ : 0 < σ₀) (hw : 0 < w) (hwσ : w ≤ σ₀) (hh : 0 ≤ h)
    (hσ : σ₀ ≤ |σ|) (ho : o ∈ Icc (0 : ℝ) 1) :
    sideProfile o w σ h ≤ h / σ₀ ∨ 1 - sideProfile o w σ h ≤ h / σ₀ := by
  obtain ⟨ho0, ho1⟩ := ho
  obtain ⟨h1, h2⟩ := shiftProfile_near_whole (σ := σ) hσ₀ hw hwσ hh
  obtain ⟨h3, h4⟩ := shiftProfile_near_whole (σ := -σ) hσ₀ hw hwσ hh
  unfold sideProfile
  rcases le_abs'.1 hσ with hs | hs
  · have hp := h1 hs
    have hq := h4 (le_neg.1 hs)
    left
    nlinarith
  · have hp := h2 hs
    have hq := h3 (neg_le_neg hs)
    right
    nlinarith

/-- Far from zero the two profiles differ little. -/
theorem abs_one_sub_shiftProfile_sub_le (hσ₀ : 0 < σ₀) (hw : 0 < w) (hwσ : w ≤ σ₀) (hh : 0 ≤ h)
    (hσ : σ₀ ≤ |σ|) :
    |1 - shiftProfile w (-σ) h - shiftProfile w σ h| ≤ h / σ₀ := by
  obtain ⟨h1, h2⟩ := shiftProfile_near_whole (σ := σ) hσ₀ hw hwσ hh
  obtain ⟨h3, h4⟩ := shiftProfile_near_whole (σ := -σ) hσ₀ hw hwσ hh
  obtain ⟨h5, h6⟩ := shiftProfile_mem_Icc w σ h
  obtain ⟨h7, h8⟩ := shiftProfile_mem_Icc w (-σ) h
  rw [abs_le]
  rcases le_abs'.1 hσ with hs | hs
  · have hp := h1 hs
    have hq := h4 (le_neg.1 hs)
    constructor <;> linarith
  · have hp := h2 hs
    have hq := h3 (neg_le_neg hs)
    constructor <;> linarith

/-- Far from zero the mixture is flat across the sutures. -/
theorem abs_deriv_sideProfile_le (hσ₀ : 0 < σ₀) (hw : 0 < w) (hwσ : w ≤ σ₀) (hh : 0 ≤ h)
    (hσ : σ₀ ≤ |σ|) (ho : o ∈ Icc (0 : ℝ) 1) :
    |deriv (fun s => sideProfile o w s h) σ| ≤ h / σ₀ ^ 2 := by
  obtain ⟨ho0, ho1⟩ := ho
  have h1 := abs_le.1 (abs_deriv_shiftProfile_le hσ₀ hw hwσ hh hσ)
  have h2 := abs_le.1 (abs_deriv_shiftProfile_le (σ := -σ) hσ₀ hw hwσ hh (by rwa [abs_neg]))
  rw [(hasDerivAt_sideProfile hw o σ h).deriv, abs_le]
  constructor <;> nlinarith

/-- On either side, where the mixture is not near a whole number it is steep across the sutures,
the more the smaller the scale. -/
theorem exists_le_deriv_sideProfile {c : ℝ} (hc : 0 < c) (M : ℝ) :
    ∃ η > 0, ∀ o : ℝ, o = 0 ∨ o = 1 → ∀ w ∈ Ioc 0 η, ∀ h ∈ Icc 0 η, ∀ σ,
      sideProfile o w σ h ∈ Icc c (1 - c) → M ≤ deriv (fun s => sideProfile o w s h) σ := by
  obtain ⟨η, hη, hsteep⟩ := exists_le_deriv_shiftProfile hc M
  refine ⟨η, hη, fun o ho w hw h hh σ hB => ?_⟩
  rw [(hasDerivAt_sideProfile hw.1 o σ h).deriv]
  simp only [sideProfile] at hB
  rcases ho with rfl | rfl
  · simp only [sub_zero, one_mul, zero_mul, add_zero] at hB ⊢
    exact hsteep w hw h hh σ hB
  · simp only [sub_self, zero_mul, one_mul, zero_add] at hB ⊢
    exact hsteep w hw h hh (-σ) ⟨by linarith [hB.2], by linarith [hB.1]⟩

end Canon.Sutured

end
