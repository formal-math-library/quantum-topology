import Canon.Lemmas.QuantisationTheory.FiveTwoPartition.Rate
import Canon.Lemmas.QuantisationTheory.FiveTwoPartition.Translation
import Mathlib.MeasureTheory.Group.Integral

/-!
# The plane integral behind the complement of `5₂`

The integral over the real parts of `z` and `ξ` of the kernel times `exp (-2πhλξ)` does not change
when the heights of `z` and `ξ` move along a segment at both ends of which it converges.

## Main results

* `QuantisationTheory.FiveTwo.integral_planeIntegrand_eq`
-/

noncomputable section

open MeasureTheory Complex StateIntegral Filter
open scoped Real

namespace QuantisationTheory.FiveTwo

variable {b : ℂ} {Y κ lam σ δ σ' δ' : ℝ}

/-- The kernel times `exp (-2πhλξ)` at `ξ = x + ihδ` and `z = t + ihσ`, the pair being `(x, t)`. -/
def planeIntegrand (b : ℂ) (lam σ δ : ℝ) (p : ℝ × ℝ) : ℂ :=
  waveKernel (faddeevPhiC b) ((p.1 : ℂ) + halfWidth b * δ * I)
      ((p.2 : ℂ) + halfWidth b * σ * I) *
    exp (-(2 * π * halfWidth b * lam * ((p.1 : ℂ) + halfWidth b * δ * I)))

/-- The heights are in a closed substrip and the exponent is negative off the origin. -/
structure IsWaveHeight (Y κ lam σ δ : ℝ) : Prop where
  /-- The height of `z + ξ`. -/
  add_le : |σ + δ| ≤ Y
  /-- The height of `z - ξ`. -/
  sub_le : |σ - δ| ≤ Y
  /-- The height of `z`. -/
  mid_le : |σ| ≤ Y
  /-- The rate. -/
  rate_le : ∀ t x : ℝ, waveRate σ δ lam t x ≤ -(κ * (|t| + |x|))

/-- The kernel is continuous along continuous paths in the strips. -/
theorem continuousAt_waveKernel {T : Type*} [TopologicalSpace T] (hb : IsParameter b) {f g : T → ℂ}
    {p : T} (hf : ContinuousAt f p) (hg : ContinuousAt g p)
    (h1 : |(g p + f p).im| < halfWidth b) (h2 : |(g p - f p).im| < halfWidth b)
    (h3 : |(g p).im| < halfWidth b) :
    ContinuousAt (fun q => waveKernel (faddeevPhiC b) (f q) (g q)) p := by
  have hΦ : ∀ {w : T → ℂ}, ContinuousAt w p → |(w p).im| < halfWidth b →
      ContinuousAt (fun q => faddeevPhiC b (w q)) p := fun hw h =>
    ContinuousAt.comp (g := faddeevPhiC b) (hb.differentiableAt_faddeevPhiC h).continuousAt hw
  unfold waveKernel
  exact (by fun_prop : ContinuousAt (fun q => exp (π * I * (g q ^ 2 - f q ^ 2))) p).div
    (((hΦ (hg.add hf) h1).mul (hΦ (hg.sub hf) h2)).mul (hΦ hg h3))
    (mul_ne_zero (mul_ne_zero (hb.faddeevPhiC_ne_zero h1) (hb.faddeevPhiC_ne_zero h2))
      (hb.faddeevPhiC_ne_zero h3))

/-- The kernel is holomorphic along holomorphic paths in the strips. -/
theorem differentiableAt_waveKernel (hb : IsParameter b) {f g : ℂ → ℂ} {p : ℂ}
    (hf : DifferentiableAt ℂ f p) (hg : DifferentiableAt ℂ g p)
    (h1 : |(g p + f p).im| < halfWidth b) (h2 : |(g p - f p).im| < halfWidth b)
    (h3 : |(g p).im| < halfWidth b) :
    DifferentiableAt ℂ (fun q => waveKernel (faddeevPhiC b) (f q) (g q)) p := by
  have hΦ : ∀ {w : ℂ → ℂ}, DifferentiableAt ℂ w p → |(w p).im| < halfWidth b →
      DifferentiableAt ℂ (fun q => faddeevPhiC b (w q)) p := fun hw h =>
    DifferentiableAt.comp (g := faddeevPhiC b) p (hb.differentiableAt_faddeevPhiC h) hw
  unfold waveKernel
  exact (by fun_prop : DifferentiableAt ℂ (fun q => exp (π * I * (g q ^ 2 - f q ^ 2))) p).div
    (((hΦ (hg.add hf) h1).mul (hΦ (hg.sub hf) h2)).mul (hΦ hg h3))
    (mul_ne_zero (mul_ne_zero (hb.faddeevPhiC_ne_zero h1) (hb.faddeevPhiC_ne_zero h2))
      (hb.faddeevPhiC_ne_zero h3))

/-- The integrand is continuous at admissible heights. -/
theorem continuous_planeIntegrand (hb : IsParameter b) (h1 : |σ + δ| < 1) (h2 : |σ - δ| < 1)
    (h3 : |σ| < 1) : Continuous (planeIntegrand b lam σ δ) := by
  refine continuous_iff_continuousAt.2 fun p => ContinuousAt.mul
    (continuousAt_waveKernel hb (by fun_prop) (by fun_prop) ?_ ?_ (hb.abs_im_lt h3 (r := _)))
    (by fun_prop)
  · convert hb.abs_im_lt h1 (r := (p.2) + p.1) using 3
    push_cast; ring
  · convert hb.abs_im_lt h2 (r := (p.2) - p.1) using 3
    push_cast; ring

/-- The integrand is integrable at admissible heights. -/
theorem integrable_planeIntegrand (hb : IsParameter b) (hY : Y < 1) (hκ : 0 < κ)
    (h : IsWaveHeight Y κ lam σ δ) :
    Integrable (planeIntegrand b lam σ δ) (volume.prod volume) := by
  obtain ⟨K, hK0, hK⟩ := exists_norm_waveKernel_le hb hY
  have h0 := hb.halfWidth_pos
  refine ((integrable_exp_neg_abs_add_abs (κ := 2 * π * halfWidth b * κ) (by positivity)).const_mul
    K).mono' (continuous_planeIntegrand hb (h.add_le.trans_lt hY) (h.sub_le.trans_lt hY)
      (h.mid_le.trans_lt hY)).aestronglyMeasurable (Eventually.of_forall fun p => ?_)
  refine (hK lam σ δ p.2 p.1 h.add_le h.sub_le h.mid_le).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hK0.le)
  nlinarith [mul_le_mul_of_nonneg_left (h.rate_le p.2 p.1) (by positivity :
    (0 : ℝ) ≤ 2 * π * halfWidth b)]

/-- Slightly beyond a segment of admissible heights the heights are admissible for half the
constant. -/
theorem isWaveHeight_segment (hY1 : Y < 1) (h : IsWaveHeight Y κ lam σ δ)
    (h' : IsWaveHeight Y κ lam σ' δ') {η s : ℝ} (hη : 0 ≤ η) (hη1 : η ≤ (1 - Y) / 8)
    (hη2 : η ≤ κ / 32) (hs : -η ≤ s) (hs' : s ≤ 1 + η) :
    IsWaveHeight ((1 + Y) / 2) (κ / 2) lam (σ + s * (σ' - σ)) (δ + s * (δ' - δ)) := by
  obtain ⟨r, r0, r1, hr⟩ : ∃ r, 0 ≤ r ∧ r ≤ 1 ∧ |s - r| ≤ η := by
    rcases le_total s 0 with h | h
    · exact ⟨0, le_rfl, zero_le_one, by rw [abs_le]; constructor <;> linarith⟩
    rcases le_total s 1 with h1 | h1
    · exact ⟨s, h, h1, by simpa using hη⟩
    · exact ⟨1, zero_le_one, le_rfl, by rw [abs_le]; constructor <;> linarith⟩
  have hseg : ∀ u u' : ℝ, |u| ≤ Y → |u'| ≤ Y →
      |u + r * (u' - u)| ≤ Y ∧ |(s - r) * (u' - u)| ≤ 2 * η := fun u u' hu hu' => by
    rw [abs_le] at hu hu'
    refine ⟨abs_le.2 ⟨?_, ?_⟩, ?_⟩
    · nlinarith
    · nlinarith
    · rw [abs_mul, mul_comm 2 η]
      exact mul_le_mul hr (by rw [abs_le]; constructor <;> linarith) (abs_nonneg _) hη
  have hδ : |δ| ≤ Y := by
    have h1 := abs_le.1 h.add_le
    have h2 := abs_le.1 h.sub_le
    rw [abs_le]; constructor <;> linarith
  have hδ' : |δ'| ≤ Y := by
    have h1 := abs_le.1 h'.add_le
    have h2 := abs_le.1 h'.sub_le
    rw [abs_le]; constructor <;> linarith
  obtain ⟨a1, b1⟩ := hseg _ _ h.mid_le h'.mid_le
  obtain ⟨a2, b2⟩ := hseg _ _ h.add_le h'.add_le
  obtain ⟨a3, b3⟩ := hseg _ _ h.sub_le h'.sub_le
  obtain ⟨-, b4⟩ := hseg _ _ hδ hδ'
  refine ⟨?_, ?_, ?_, fun t x => ?_⟩
  · rw [show σ + s * (σ' - σ) + (δ + s * (δ' - δ)) = (σ + δ + r * ((σ' + δ') - (σ + δ))) +
      (s - r) * ((σ' + δ') - (σ + δ)) by ring]
    exact (abs_add_le _ _).trans (by linarith)
  · rw [show σ + s * (σ' - σ) - (δ + s * (δ' - δ)) = (σ - δ + r * ((σ' - δ') - (σ - δ))) +
      (s - r) * ((σ' - δ') - (σ - δ)) by ring]
    exact (abs_add_le _ _).trans (by linarith)
  · rw [show σ + s * (σ' - σ) = (σ + r * (σ' - σ)) + (s - r) * (σ' - σ) by ring]
    exact (abs_add_le _ _).trans (by linarith)
  · have hr' := waveRate_segment_le (h.rate_le t x) (h'.rate_le t x) r0 r1
    have hd := waveRate_sub_le (σ + r * (σ' - σ)) (δ + r * (δ' - δ)) (σ + s * (σ' - σ))
      (δ + s * (δ' - δ)) lam t x
    rw [show σ + s * (σ' - σ) - (σ + r * (σ' - σ)) = (s - r) * (σ' - σ) by ring,
      show δ + s * (δ' - δ) - (δ + r * (δ' - δ)) = (s - r) * (δ' - δ) by ring] at hd
    nlinarith [add_nonneg (abs_nonneg t) (abs_nonneg x)]

/-- **Moving the heights along a segment** does not change the plane integral. -/
theorem integral_planeIntegrand_eq (hb : IsParameter b) (hY : Y < 1) (hκ : 0 < κ)
    (h : IsWaveHeight Y κ lam σ δ) (h' : IsWaveHeight Y κ lam σ' δ') :
    ∫ p, planeIntegrand b lam σ δ p ∂(volume.prod volume) =
      ∫ p, planeIntegrand b lam σ' δ' p ∂(volume.prod volume) := by
  set H := halfWidth b with hH
  have h0 : 0 < H := hb.halfWidth_pos
  set η := min ((1 - Y) / 8) (κ / 32) with hηdef
  have hη : 0 < η := lt_min (by linarith) (by linarith)
  obtain ⟨K, hK0, hK⟩ := exists_norm_waveKernel_le hb (Y := (1 + Y) / 2) (by linarith)
  let g : ℂ → ℝ × ℝ → ℂ := fun τ p =>
    waveKernel (faddeevPhiC b) ((p.1 : ℂ) + H * δ * I + τ * (H * (δ' - δ) : ℝ))
        ((p.2 : ℂ) + H * σ * I + τ * (H * (σ' - σ) : ℝ)) *
      exp (-(2 * π * H * lam * ((p.1 : ℂ) + H * δ * I + τ * (H * (δ' - δ) : ℝ))))
  have hg : ∀ (τ : ℂ) (p : ℝ × ℝ), g τ p = planeIntegrand b lam (σ + τ.im * (σ' - σ))
      (δ + τ.im * (δ' - δ)) (p + (H * (δ' - δ) * τ.re, H * (σ' - σ) * τ.re)) := fun τ p => by
    have e : ∀ q u v : ℝ, (q : ℂ) + H * u * I + τ * (H * v : ℝ) =
        ((q + H * v * τ.re : ℝ) : ℂ) + H * (u + τ.im * v : ℝ) * I := fun q u v => by
      conv_lhs => rw [← re_add_im τ]
      push_cast; ring
    simp only [g, planeIntegrand, e, Prod.fst_add, Prod.snd_add, ← hH]
  have hgood : ∀ τ ∈ segmentBand η, IsWaveHeight ((1 + Y) / 2) (κ / 2) lam
      (σ + τ.im * (σ' - σ)) (δ + τ.im * (δ' - δ)) := fun τ hτ =>
    isWaveHeight_segment hY h h' hη.le (min_le_left _ _) (min_le_right _ _) hτ.2.1.le hτ.2.2.le
  have hσδ : |δ' - δ| ≤ 4 ∧ |σ' - σ| ≤ 4 := by
    have := abs_le.1 h.add_le
    have := abs_le.1 h.sub_le
    have := abs_le.1 h'.add_le
    have := abs_le.1 h'.sub_le
    constructor <;> rw [abs_le] <;> constructor <;> linarith
  have key := integral_eq_of_translation (g := g) (μ := (volume : Measure ℝ).prod volume) hη
    (fun τ hτ => ?_)
    (bound := fun p => K * Real.exp (2 * π * H * (κ / 2) * (8 * H * η)) *
      Real.exp (-(2 * π * H * (κ / 2)) * (|p.1| + |p.2|)))
    ((integrable_exp_neg_abs_add_abs (by positivity)).const_mul _)
    (fun p τ hτ => ⟨?_, ?_⟩) (fun τ hτ => ?_)
  · have e0 : g 0 = planeIntegrand b lam σ δ := funext fun p => by
      rw [hg]; simp [← Prod.zero_eq_mk]
    have e1 : g I = planeIntegrand b lam σ' δ' := funext fun p => by
      rw [hg]; simp [← Prod.zero_eq_mk]
    rwa [e0, e1] at key
  · have hc := hgood τ hτ
    rw [show g τ = _ from funext (hg τ)]
    exact ((continuous_planeIntegrand hb (hc.add_le.trans_lt (by linarith))
      (hc.sub_le.trans_lt (by linarith)) (hc.mid_le.trans_lt (by linarith))).comp
      (continuous_id.add continuous_const)).aestronglyMeasurable
  · have hc := hgood τ hτ
    refine DifferentiableAt.mul
      (differentiableAt_waveKernel hb (by fun_prop) (by fun_prop) ?_ ?_ ?_)
      (by fun_prop)
    · convert hb.abs_im_lt (hc.add_le.trans_lt (by linarith)) (r := 0) using 2
      simp [← hH]; ring
    · convert hb.abs_im_lt (hc.sub_le.trans_lt (by linarith)) (r := 0) using 2
      simp [← hH]; ring
    · convert hb.abs_im_lt (hc.mid_le.trans_lt (by linarith)) (r := 0) using 2
      simp [← hH]; ring
  · have hc := hgood τ hτ
    rw [hg, mul_assoc K, ← Real.exp_add]
    refine (hK lam _ _ _ _ hc.add_le hc.sub_le hc.mid_le).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hK0.le)
    simp only [Prod.fst_add, Prod.snd_add, ← hH]
    set x := p.1 + H * (δ' - δ) * τ.re with hx
    set t := p.2 + H * (σ' - σ) * τ.re with ht
    have hr := mul_le_mul_of_nonneg_left (hc.rate_le t x) (by positivity : (0 : ℝ) ≤ 2 * π * H)
    have hsh : ∀ q d : ℝ, |d| ≤ 4 → |q| - 4 * H * η ≤ |q + H * d * τ.re| := fun q d hd => by
      have h1 : |H * d * τ.re| ≤ 4 * H * η := by
        rw [abs_mul, abs_mul, abs_of_pos h0]
        nlinarith [mul_le_mul hd hτ.1.le (abs_nonneg τ.re) (by norm_num)]
      have h2 := abs_sub_abs_le_abs_sub q (-(H * d * τ.re))
      rw [abs_neg, sub_neg_eq_add] at h2
      linarith
    have := hsh p.1 _ hσδ.1
    have := hsh p.2 _ hσδ.2
    nlinarith [mul_le_mul_of_nonneg_left (show |p.1| + |p.2| - 8 * H * η ≤ |t| + |x| by linarith)
      (by positivity : (0 : ℝ) ≤ 2 * π * H * (κ / 2))]
  · simp only [hg, mul_I_re, mul_I_im, ofReal_re, ofReal_im, neg_zero, mul_zero, ← Prod.zero_eq_mk,
      add_zero]
    exact integral_add_right_eq_self (planeIntegrand b lam (σ + τ.im * (σ' - σ))
      (δ + τ.im * (δ' - δ))) _

end QuantisationTheory.FiveTwo

end
