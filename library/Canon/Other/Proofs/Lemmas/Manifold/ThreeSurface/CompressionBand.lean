import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.CompressionProfile
import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# The band of a compression and the two discs

In the model of a compression the band of radius one, cut at height zero, is carried onto the
compressed surface without the two centres of the discs. Heights are pushed away from zero as far
as the centres, and those above `3/4` in absolute value stay.

## Main results

* `Canon.bandToDisc`, `Canon.discToBand` and that each inverts the other.
* `Canon.tendsto_bandToDisc`: the two sides of the cut run into the two centres.
-/

noncomputable section

open Set Filter Topology

namespace Canon

/-- Pushes the heights of absolute value below `3/4` away from zero, by `a` next to zero. -/
def compressionShift (a t : ℝ) : ℝ := t + a * (t / |t|) * max (1 - 4 * |t| / 3) 0

namespace compressionShift

/-- The shift at positive heights. -/
theorem apply_of_pos (a : ℝ) {t : ℝ} (ht : 0 < t) :
    compressionShift a t = t + a * max (1 - 4 * t / 3) 0 := by
  simp [compressionShift, abs_of_pos ht, ht.ne']

/-- The shift is odd. -/
theorem apply_neg (a t : ℝ) : compressionShift a (-t) = -compressionShift a t := by
  simp only [compressionShift, abs_neg, neg_div]
  ring

/-- The shift fixes heights of modulus at least three quarters. -/
theorem apply_of_le (a : ℝ) {t : ℝ} (ht : 3 / 4 ≤ |t|) : compressionShift a t = t := by
  simp [compressionShift, max_eq_right (show 1 - 4 * |t| / 3 ≤ 0 by linarith)]

/-- The shift is continuous away from height zero. -/
theorem continuousAt (a : ℝ) {t : ℝ} (ht : t ≠ 0) : ContinuousAt (compressionShift a) t :=
  continuousAt_id.add
    (((continuousAt_id.div continuous_abs.continuousAt (abs_ne_zero.2 ht)).const_mul
    a).mul (by fun_prop))

end compressionShift

/-- The height of the centres of the two discs. -/
def centreHeight : ℝ := compressionHeight 0

/-- The amount by which `compressionShift` undoes the shift to the height of the centres. -/
def centreShift : ℝ := -(3 * centreHeight / (3 - 4 * centreHeight))

namespace centreHeight

/-- The centre height is positive. -/
theorem pos : 0 < centreHeight := compressionHeight.pos (by simp)

/-- The centre height is below three quarters. -/
theorem lt : centreHeight < 3 / 4 := compressionHeight.lt_of_lt_one (by simp) one_pos

/-- The profile vanishes at the centre height. -/
theorem compressionProfile_eq : compressionProfile centreHeight = 0 :=
  (compressionHeight.spec (by simp)).2

/-- The profile is positive exactly above the centres. -/
theorem compressionProfile_pos_iff {t : ℝ} :
    0 < compressionProfile t ↔ centreHeight < |t| := by
  rw [← compressionProfile.apply_abs t]
  have hmem : centreHeight ∈ Icc (0 : ℝ) (3 / 4) := ⟨pos.le, lt.le⟩
  rcases le_or_gt |t| (3 / 4) with h | h
  · rw [← compressionProfile_eq]
    exact compressionProfile.strictMonoOn.lt_iff_lt hmem ⟨abs_nonneg t, h⟩
  · rw [compressionProfile.eq_one (by rw [abs_abs]; exact h.le)]
    exact iff_of_true one_pos (lt.trans h)

end centreHeight

open compressionShift in
/-- The shift sends the positive heights below one to those between the centre and one. -/
theorem compressionShift_mem {t : ℝ} (h₀ : 0 < t) (h₁ : t < 1) :
    compressionShift centreHeight t ∈ Ioo centreHeight 1 := by
  have := centreHeight.pos
  have := centreHeight.lt
  rw [apply_of_pos _ h₀]
  rcases le_or_gt (3 / 4) t with h | h
  · rw [max_eq_right (by linarith)]
    constructor <;> linarith
  · rw [max_eq_left (by linarith)]
    constructor <;> nlinarith

open compressionShift in
/-- Undoing the shift sends the heights between the centre and one to those between zero and
one. -/
theorem compressionShift_centreShift_mem {T : ℝ} (h₀ : centreHeight < T) (h₁ : T < 1) :
    compressionShift centreShift T ∈ Ioo 0 1 := by
  have := centreHeight.pos
  have := centreHeight.lt
  have hc : 0 < 1 - 4 * centreHeight / 3 := by linarith
  rw [apply_of_pos _ (by linarith)]
  rcases le_or_gt (3 / 4) T with h | h
  · rw [max_eq_right (by linarith)]
    constructor <;> linarith
  · rw [max_eq_left (by linarith)]
    have : T + centreShift * (1 - 4 * T / 3) = (T - centreHeight) / (1 - 4 * centreHeight / 3) := by
      rw [centreShift]
      have hc3 : 3 - centreHeight * 4 ≠ 0 := by linarith
      field_simp
      ring
    rw [this, mem_Ioo, lt_div_iff₀ hc, div_lt_iff₀ hc]
    constructor <;> linarith

open compressionShift in
/-- Undoing the shift after the shift. -/
theorem compressionShift_centreShift_compressionShift {t : ℝ} (ht : t ≠ 0) (ht₁ : |t| < 1) :
    compressionShift centreShift (compressionShift centreHeight t) = t := by
  wlog h₀ : 0 < t generalizing t
  · have h' := this (neg_ne_zero.2 ht) (by rwa [abs_neg]) (by
      have := lt_of_le_of_ne (not_lt.1 h₀) ht
      linarith)
    rw [apply_neg, apply_neg, neg_inj] at h'
    exact h'
  have hm := compressionShift_mem h₀ ((abs_of_pos h₀).symm.trans_lt ht₁)
  have := centreHeight.pos
  have := centreHeight.lt
  rw [apply_of_pos _ (centreHeight.pos.trans hm.1), apply_of_pos _ h₀]
  rcases le_or_gt (3 / 4) t with h | h
  · simp [max_eq_right (show 1 - 4 * t / 3 ≤ 0 by linarith)]
  · rw [max_eq_left (show 0 ≤ 1 - 4 * t / 3 by linarith), max_eq_left (by nlinarith)]
    have hc : (1 - 4 * centreHeight / 3) ≠ 0 := by linarith
    have hc3 : 3 - centreHeight * 4 ≠ 0 := by linarith
    rw [centreShift]
    field_simp
    ring

open compressionShift in
/-- The shift after undoing it. -/
theorem compressionShift_compressionShift_centreShift {T : ℝ} (hT : centreHeight < |T|)
    (hT₁ : |T| < 1) : compressionShift centreHeight (compressionShift centreShift T) = T := by
  wlog h₀ : 0 < T generalizing T
  · have hne : T ≠ 0 := fun e => by
      rw [e, abs_zero] at hT
      exact absurd hT (not_lt.2 centreHeight.pos.le)
    have h' := this (T := -T) (by rwa [abs_neg]) (by rwa [abs_neg]) (by
      have := lt_of_le_of_ne (not_lt.1 h₀) hne
      linarith)
    rw [apply_neg, apply_neg, neg_inj] at h'
    exact h'
  rw [abs_of_pos h₀] at hT hT₁
  have hm := compressionShift_centreShift_mem hT hT₁
  have := centreHeight.pos
  have := centreHeight.lt
  rw [apply_of_pos _ hm.1, apply_of_pos _ h₀]
  rcases le_or_gt (3 / 4) T with h | h
  · simp [max_eq_right (show 1 - 4 * T / 3 ≤ 0 by linarith)]
  · have hc : 0 < 1 - 4 * centreHeight / 3 := by linarith
    have hc3 : 3 - centreHeight * 4 ≠ 0 := by linarith
    have hval : T + centreShift * (1 - 4 * T / 3) =
        (T - centreHeight) / (1 - 4 * centreHeight / 3) := by
      rw [centreShift]
      field_simp
      ring
    have hlt : (T - centreHeight) / (1 - 4 * centreHeight / 3) < 3 / 4 := by
      rw [div_lt_iff₀ hc]
      linarith
    rw [max_eq_left (show 0 ≤ 1 - 4 * T / 3 by linarith), hval, max_eq_left (by linarith)]
    field_simp
    ring

/-- The shift keeps the sign and leaves the range of the heights below the centres. -/
theorem abs_compressionShift_mem {t : ℝ} (ht : t ≠ 0) (ht₁ : |t| < 1) :
    |compressionShift centreHeight t| ∈ Ioo centreHeight 1 := by
  rcases ht.lt_or_gt with h | h
  · have hm := compressionShift_mem (neg_pos.2 h) (by linarith [abs_of_neg h])
    rw [compressionShift.apply_neg] at hm
    rwa [abs_of_neg (by linarith [hm.1, centreHeight.pos])]
  · have hm := compressionShift_mem h (by linarith [abs_of_pos h])
    rwa [abs_of_pos (centreHeight.pos.trans hm.1)]

/-- Undoing the shift keeps the sign. -/
theorem abs_compressionShift_centreShift_mem {T : ℝ} (hT : centreHeight < |T|) (hT₁ : |T| < 1) :
    |compressionShift centreShift T| ∈ Ioo 0 1 := by
  rcases lt_or_ge T 0 with h | h
  · rw [abs_of_neg h] at hT hT₁
    have hm := compressionShift_centreShift_mem hT hT₁
    rw [compressionShift.apply_neg] at hm
    rwa [abs_of_neg (by linarith [hm.1])]
  · rw [abs_of_nonneg h] at hT hT₁
    have hm := compressionShift_centreShift_mem hT hT₁
    rwa [abs_of_pos hm.1]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A point of the band moves to the compressed surface at the shifted height. -/
def bandToDisc (p : E × ℝ) : E × ℝ :=
  (√(compressionProfile (compressionShift centreHeight p.2)) • p.1,
    compressionShift centreHeight p.2)

/-- A point of the compressed surface off the axis moves to the band. -/
def discToBand (p : E × ℝ) : E × ℝ := (‖p.1‖⁻¹ • p.1, compressionShift centreShift p.2)

/-- The image of a point of the band lies on the compressed surface, off the axis. -/
theorem bandToDisc_mem {p : E × ℝ} (h : ‖p.1‖ = 1) (ht : p.2 ≠ 0) (ht₁ : |p.2| < 1) :
    ‖(bandToDisc p).1‖ ^ 2 = compressionProfile (bandToDisc p).2 ∧ (bandToDisc p).1 ≠ 0 ∧
      ‖(bandToDisc p).1‖ ≤ 1 ∧ |(bandToDisc p).2| < 1 := by
  have hm := abs_compressionShift_mem ht ht₁
  have hpos := centreHeight.compressionProfile_pos_iff.2 hm.1
  have hn : ‖(bandToDisc p).1‖ = √(compressionProfile (bandToDisc p).2) := by
    simp [bandToDisc, norm_smul, h, abs_of_nonneg (Real.sqrt_nonneg _)]
  refine ⟨by rw [hn]; exact Real.sq_sqrt hpos.le, ?_, ?_, hm.2⟩
  · rw [← norm_ne_zero_iff, hn]
    exact (Real.sqrt_pos.2 hpos).ne'
  · rw [hn]
    exact Real.sqrt_le_one.2 (compressionProfile.le_one _)

omit [NormedSpace ℝ E] in
/-- A point of the compressed surface off the axis is above the centres. -/
theorem centreHeight_lt_of_ne_zero {p : E × ℝ} (h : ‖p.1‖ ^ 2 = compressionProfile p.2)
    (h0 : p.1 ≠ 0) : centreHeight < |p.2| :=
  centreHeight.compressionProfile_pos_iff.1 (h ▸ by positivity)

/-- The image of a point off the axis of the compressed surface lies on the band, cut at height
zero. -/
theorem discToBand_mem {p : E × ℝ} (h : ‖p.1‖ ^ 2 = compressionProfile p.2) (h0 : p.1 ≠ 0)
    (ht₁ : |p.2| < 1) :
    ‖(discToBand p).1‖ = 1 ∧ (discToBand p).2 ≠ 0 ∧ |(discToBand p).2| < 1 := by
  have hm := abs_compressionShift_centreShift_mem (centreHeight_lt_of_ne_zero h h0) ht₁
  refine ⟨by simp [discToBand, norm_smul, h0], abs_pos.1 hm.1, hm.2⟩

/-- Going to the compressed surface and back. -/
theorem discToBand_bandToDisc {p : E × ℝ} (h : ‖p.1‖ = 1) (ht : p.2 ≠ 0) (ht₁ : |p.2| < 1) :
    discToBand (bandToDisc p) = p := by
  have hpos : 0 < √(compressionProfile (compressionShift centreHeight p.2)) :=
    Real.sqrt_pos.2 (centreHeight.compressionProfile_pos_iff.2 (abs_compressionShift_mem ht ht₁).1)
  refine Prod.ext ?_ (compressionShift_centreShift_compressionShift ht ht₁)
  simp [discToBand, bandToDisc, norm_smul, h, abs_of_pos hpos, smul_smul, hpos.ne']

/-- Going to the band and back. -/
theorem bandToDisc_discToBand {p : E × ℝ} (h : ‖p.1‖ ^ 2 = compressionProfile p.2) (h0 : p.1 ≠ 0)
    (ht₁ : |p.2| < 1) : bandToDisc (discToBand p) = p := by
  have hT := compressionShift_compressionShift_centreShift (centreHeight_lt_of_ne_zero h h0) ht₁
  refine Prod.ext ?_ hT
  simp only [bandToDisc, discToBand, hT, ← h, Real.sqrt_sq (norm_nonneg _), smul_smul]
  rw [mul_inv_cancel₀ (norm_ne_zero_iff.2 h0), one_smul]

/-- High on the band nothing moves. -/
theorem bandToDisc_of_le {p : E × ℝ} (ht : 3 / 4 ≤ |p.2|) : bandToDisc p = p := by
  simp [bandToDisc, compressionShift.apply_of_le _ ht, compressionProfile.eq_one ht]

/-- High on the compressed surface nothing moves. -/
theorem discToBand_of_le {p : E × ℝ} (h : ‖p.1‖ ^ 2 = compressionProfile p.2)
    (ht : 3 / 4 ≤ |p.2|) : discToBand p = p := by
  rw [compressionProfile.eq_one ht] at h
  have h1 : ‖p.1‖ = 1 := by nlinarith [norm_nonneg p.1]
  simp [discToBand, compressionShift.apply_of_le _ ht, h1]

/-- The map to the compressed surface is continuous off height zero. -/
theorem continuousAt_bandToDisc {p : E × ℝ} (ht : p.2 ≠ 0) :
    ContinuousAt (bandToDisc (E := E)) p := by
  have hs : ContinuousAt (fun q : E × ℝ => compressionShift centreHeight q.2) p :=
    (compressionShift.continuousAt _ ht).comp continuousAt_snd
  exact (((Real.continuous_sqrt.comp compressionProfile.contDiff.continuous).continuousAt.comp
    hs).smul continuousAt_fst).prodMk hs

/-- The map to the band is continuous off the axis and height zero. -/
theorem continuousAt_discToBand {p : E × ℝ} (h0 : p.1 ≠ 0) (ht : p.2 ≠ 0) :
    ContinuousAt (discToBand (E := E)) p :=
  (((continuous_norm.continuousAt.comp continuousAt_fst).inv₀ (norm_ne_zero_iff.2 h0)).smul
    continuousAt_fst).prodMk ((compressionShift.continuousAt _ ht).comp continuousAt_snd)

/-- Next to height zero the band runs into the centres. -/
theorem tendsto_bandToDisc {α : Type*} {l : Filter α} {v : α → E} {t : α → ℝ}
    (hv : ∀ᶠ a in l, ‖v a‖ = 1) (ht : Tendsto t l (𝓝 0)) :
    ((∀ᶠ a in l, 0 < t a) →
      Tendsto (fun a => bandToDisc (v a, t a)) l (𝓝 (0, centreHeight))) ∧
    ((∀ᶠ a in l, t a < 0) →
      Tendsto (fun a => bandToDisc (v a, t a)) l (𝓝 (0, -centreHeight))) := by
  have key : ∀ {c : ℝ}, Tendsto (fun a => compressionShift centreHeight (t a)) l (𝓝 c) →
      compressionProfile c = 0 → Tendsto (fun a => bandToDisc (v a, t a)) l (𝓝 ((0 : E), c)) := by
    intro c hc h0
    refine Tendsto.prodMk_nhds (tendsto_zero_iff_norm_tendsto_zero.2 ?_) hc
    have :
        Tendsto (fun a => √(compressionProfile (compressionShift centreHeight (t a)))) l (𝓝 0) := by
      have := ((Real.continuous_sqrt.comp compressionProfile.contDiff.continuous).tendsto c).comp hc
      simpa [Function.comp_def, h0] using this
    refine this.congr' ?_
    filter_upwards [hv] with a ha
    simp [norm_smul, ha, abs_of_nonneg (Real.sqrt_nonneg _)]
  have hpos : ∀ {s : α → ℝ}, Tendsto s l (𝓝 0) → (∀ᶠ a in l, 0 < s a) →
      Tendsto (fun a => compressionShift centreHeight (s a)) l (𝓝 centreHeight) := by
    intro s hs h
    have hc : Tendsto (fun x : ℝ => x + centreHeight * max (1 - 4 * x / 3) 0) (𝓝 0)
        (𝓝 centreHeight) := by
      refine Continuous.tendsto' (by fun_prop) 0 centreHeight ?_
      simp
    refine (hc.comp hs).congr' ?_
    filter_upwards [h] with a ha
    exact (compressionShift.apply_of_pos _ ha).symm
  refine ⟨fun h => key (hpos ht h) centreHeight.compressionProfile_eq, fun h => key ?_ ?_⟩
  · have := (hpos (s := fun a => -t a) (by simpa using ht.neg)
      (h.mono fun a ha => neg_pos.2 ha)).neg
    simpa [compressionShift.apply_neg] using this
  · rw [compressionProfile.apply_neg, centreHeight.compressionProfile_eq]

end Canon
