import Canon.Lemmas.AndersenKashaev.VolumeLimit
import Canon.Lemmas.QuantisationTheory.FiveTwoPartition.Fourier
import Canon.Lemmas.QuantisationTheory.FiveTwoPartition.Plane
import Canon.StateIntegral.Basic

/-!
# The profile of the partition functions of `5₂`

The integral of `exp (πiz² + 2πhe₃z) / (Φ(z + x + ihe₁) Φ(z - x + ihe₂) Φ(z))` over a horizontal
line does not depend on its height while it converges and is continuous at `e = 0`.  At `e = 0` it
is the profile of the partition functions of `5₂`, whose value at `x = 0` has the modulus of the
state integral `I_{1,3}`.

## Main results

* `QuantisationTheory.FiveTwo.lineIntegral_eq`: independence of the height.
* `QuantisationTheory.FiveTwo.tendsto_lineIntegral`: continuity in the deformation.
* `QuantisationTheory.FiveTwo.norm_waveProfile_zero`: the relation with `I_{1,3}`.
-/

noncomputable section

open MeasureTheory Complex StateIntegral Filter
open scoped Real Topology

namespace QuantisationTheory.FiveTwo

variable {b : ℂ} {Y κ σ σ' x e₁ e₂ e₃ : ℝ}

/-- The deformed kernel on a line. -/
def lineKernel (b : ℂ) (x e₁ e₂ e₃ : ℝ) (z : ℂ) : ℂ :=
  exp (π * I * z ^ 2 + 2 * π * halfWidth b * e₃ * z) /
    (faddeevPhiC b (z + ((x : ℂ) + halfWidth b * e₁ * I)) *
      faddeevPhiC b (z + (((-x : ℝ) : ℂ) + halfWidth b * e₂ * I)) * faddeevPhiC b z)

/-- The integral of the deformed kernel over the line at the height `σ`. -/
def lineIntegral (b : ℂ) (σ x e₁ e₂ e₃ : ℝ) : ℂ :=
  ∫ t : ℝ, lineKernel b x e₁ e₂ e₃ ((t : ℂ) + halfWidth b * σ * I)

/-- The profile of the partition functions of `5₂`. -/
def waveProfile (b : ℂ) (x : ℝ) : ℂ :=
  exp (-(π * I / 3)) * exp (-(π * I * x ^ 2)) * lineIntegral b (-(1 / 2)) x 0 0 0

/-- The heights are in a closed substrip and the deformed kernel decays at both ends. -/
structure IsLineHeight (Y κ σ e₁ e₂ e₃ : ℝ) : Prop where
  /-- The height of the first argument. -/
  fst_le : |σ + e₁| ≤ Y
  /-- The height of the second argument. -/
  snd_le : |σ + e₂| ≤ Y
  /-- The height of the third argument. -/
  mid_le : |σ| ≤ Y
  /-- The decay on the left. -/
  left_le : κ ≤ e₃ - σ
  /-- The decay on the right. -/
  right_le : κ ≤ -(e₃ + e₁ + e₂ + 2 * σ)

/-- The deformed kernel is holomorphic where the three arguments are in the strip. -/
theorem differentiableAt_lineKernel (hb : IsParameter b) {z : ℂ}
    (h1 : |z.im + halfWidth b * e₁| < halfWidth b)
    (h2 : |z.im + halfWidth b * e₂| < halfWidth b) (h3 : |z.im| < halfWidth b) :
    DifferentiableAt ℂ (lineKernel b x e₁ e₂ e₃) z := by
  have hΦ : ∀ {w : ℂ → ℂ}, DifferentiableAt ℂ w z → |(w z).im| < halfWidth b →
      DifferentiableAt ℂ (fun q => faddeevPhiC b (w q)) z ∧ faddeevPhiC b (w z) ≠ 0 :=
    fun hw h =>
    ⟨DifferentiableAt.comp (g := faddeevPhiC b) z (hb.differentiableAt_faddeevPhiC h) hw,
      hb.faddeevPhiC_ne_zero h⟩
  obtain ⟨d1, n1⟩ := hΦ (w := fun q => q + ((x : ℂ) + halfWidth b * e₁ * I)) (by fun_prop)
    (by simpa using h1)
  obtain ⟨d2, n2⟩ := hΦ (w := fun q => q + (((-x : ℝ) : ℂ) + halfWidth b * e₂ * I))
    (by fun_prop) (by simpa using h2)
  obtain ⟨d3, n3⟩ := hΦ (w := fun q => q) (by fun_prop) h3
  unfold lineKernel
  exact (by fun_prop : DifferentiableAt ℂ
    (fun q => exp (π * I * q ^ 2 + 2 * π * halfWidth b * e₃ * q)) z).div
      ((d1.mul d2).mul d3) (mul_ne_zero (mul_ne_zero n1 n2) n3)

/-- The deformed kernel is continuous along a line in the strip. -/
theorem continuous_lineKernel (hb : IsParameter b) (hY : Y < 1) (h : IsLineHeight Y κ σ e₁ e₂ e₃) :
    Continuous fun t : ℝ => lineKernel b x e₁ e₂ e₃ ((t : ℂ) + halfWidth b * σ * I) := by
  refine continuous_iff_continuousAt.2 fun t => ContinuousAt.comp
    (g := lineKernel b x e₁ e₂ e₃) (differentiableAt_lineKernel hb ?_ ?_
      (hb.abs_im_lt (h.mid_le.trans_lt hY) (r := t))).continuousAt (by fun_prop)
  · convert hb.abs_im_lt (h.fst_le.trans_lt hY) (r := t) using 2
    simp; ring
  · convert hb.abs_im_lt (h.snd_le.trans_lt hY) (r := t) using 2
    simp; ring

/-- The deformed kernel is bounded by an exponential on closed substrips. -/
theorem exists_norm_lineKernel_le (hb : IsParameter b) (hY : Y < 1) (x : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (κ σ e₁ e₂ e₃ : ℝ), IsLineHeight Y κ σ e₁ e₂ e₃ → ∀ t : ℝ,
      ‖lineKernel b x e₁ e₂ e₃ ((t : ℂ) + halfWidth b * σ * I)‖ ≤
        K * Real.exp (-(2 * π * halfWidth b * κ) * |t|) := by
  set h := halfWidth b with hh
  have h0 : 0 < h := hb.halfWidth_pos
  obtain ⟨K, hK0, hK⟩ := hb.exists_bound_faddeevPhiC (Y := Y * h) (by nlinarith)
  refine ⟨K * K * K * Real.exp (4 * π * h * |x|), by positivity,
    fun κ σ e₁ e₂ e₃ hc t => ?_⟩
  have him : ∀ a : ℝ, |a| ≤ Y → ∀ r : ℝ, |((r : ℂ) + h * a * I).im| ≤ Y * h := fun a ha r => by
    simp only [add_im, ofReal_im, mul_im, mul_re, ofReal_re, I_re, I_im, mul_one, mul_zero,
      zero_mul, add_zero, sub_zero, zero_add]
    rw [abs_mul, abs_of_pos h0, mul_comm]
    exact mul_le_mul_of_nonneg_right ha h0.le
  have b1 := (hK _ (him _ hc.fst_le (t + x))).2
  have b2 := (hK _ (him _ hc.snd_le (t + -x))).2
  have b3 := (hK _ (him _ hc.mid_le t)).2
  simp only [add_re, ofReal_re, add_im, ofReal_im, mul_im, mul_re, I_re, I_im, mul_one, mul_zero,
    zero_mul, add_zero, sub_zero, zero_add] at b1 b2 b3
  rw [lineKernel, ← hh]
  rw [show (t : ℂ) + h * σ * I + ((x : ℂ) + h * e₁ * I) =
      ((t + x : ℝ) : ℂ) + h * (σ + e₁ : ℝ) * I by push_cast; ring,
    show (t : ℂ) + h * σ * I + (((-x : ℝ) : ℂ) + h * e₂ * I) =
      ((t + -x : ℝ) : ℂ) + h * (σ + e₂ : ℝ) * I by push_cast; ring,
    div_eq_mul_inv, mul_inv, mul_inv, norm_mul, norm_mul, norm_mul, norm_exp]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul b1 b2
    (norm_nonneg _) (by positivity)) b3 (norm_nonneg _) (by positivity))
    (Real.exp_pos _).le).trans ?_
  rw [show ∀ a p q r k : ℝ, a * (k * p * (k * q) * (k * r)) = k * k * k * (a * p * q * r)
    from fun a p q r k => by ring, mul_assoc (K * K * K)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  simp only [← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have hY0 : 0 ≤ Y := (abs_nonneg σ).trans hc.mid_le
  have hm : ∀ d q : ℝ, |q| ≤ Y → |d| = |x| →
      max (t + d) 0 * q ≤ max t 0 * q + |x| := fun d q hq hd => by
    have h1 := abs_max_add_zero_sub_le t d
    have h2 := mul_le_mul h1 hq (abs_nonneg _) (abs_nonneg _)
    rw [← abs_mul, hd] at h2
    nlinarith [le_abs_self ((max (t + d) 0 - max t 0) * q), abs_nonneg x]
  have m1 := hm x _ hc.fst_le rfl
  have m2 := hm (-x) _ hc.snd_le (abs_neg x)
  have hL : (e₃ - σ) * t + (3 * σ + e₁ + e₂) * max t 0 ≤ -(κ * |t|) := by
    rcases le_total t 0 with ht | ht
    · rw [max_eq_right ht, abs_of_nonpos ht]
      nlinarith [mul_le_mul_of_nonpos_right hc.left_le ht]
    · rw [max_eq_left ht, abs_of_nonneg ht]
      nlinarith [mul_le_mul_of_nonneg_right hc.right_le ht]
  simp [pow_two, mul_re, mul_im]
  nlinarith [mul_le_mul_of_nonneg_left m1 (by positivity : (0 : ℝ) ≤ 2 * π * h),
    mul_le_mul_of_nonneg_left m2 (by positivity : (0 : ℝ) ≤ 2 * π * h),
    mul_le_mul_of_nonneg_left hL (by positivity : (0 : ℝ) ≤ 2 * π * h)]

/-- Slightly beyond a segment of admissible heights the heights are admissible for half the
constant. -/
theorem isLineHeight_segment (hY1 : Y < 1) (h : IsLineHeight Y κ σ e₁ e₂ e₃)
    (h' : IsLineHeight Y κ σ' e₁ e₂ e₃) {η s : ℝ} (hη : 0 ≤ η) (hη1 : η ≤ (1 - Y) / 8)
    (hη2 : η ≤ κ / 8) (hs : -η ≤ s) (hs' : s ≤ 1 + η) :
    IsLineHeight ((1 + Y) / 2) (κ / 2) (σ + s * (σ' - σ)) e₁ e₂ e₃ := by
  have a := abs_le.1 h.mid_le
  have a' := abs_le.1 h'.mid_le
  have b1 := abs_le.1 h.fst_le
  have b1' := abs_le.1 h'.fst_le
  have b2 := abs_le.1 h.snd_le
  have b2' := abs_le.1 h'.snd_le
  have hd : |σ' - σ| ≤ 2 := by rw [abs_le]; constructor <;> linarith
  have key : ∀ c d u : ℝ, c * σ + d ≤ u → c * σ' + d ≤ u →
      c * (σ + s * (σ' - σ)) + d ≤ u + 2 * |c| * η := fun c d u hu hu' => by
    have hcd := mul_le_mul_of_nonneg_left hd (abs_nonneg c)
    rw [← abs_mul, abs_le] at hcd
    rcases le_total s 0 with hs0 | hs0
    · nlinarith [abs_nonneg c]
    rcases le_total s 1 with hs1 | hs1
    · nlinarith [mul_nonneg hη (abs_nonneg c)]
    · nlinarith [abs_nonneg c]
  have k1 : |(1 : ℝ)| = 1 := abs_one
  have k2 : |(-1 : ℝ)| = 1 := by norm_num
  have k3 : |(2 : ℝ)| = 2 := abs_two
  refine ⟨abs_le.2 ⟨?_, ?_⟩, abs_le.2 ⟨?_, ?_⟩, abs_le.2 ⟨?_, ?_⟩, ?_, ?_⟩
  · linarith [key (-1) (-e₁) Y (by linarith) (by linarith), congrArg (· * η) k2]
  · linarith [key 1 e₁ Y (by linarith) (by linarith), congrArg (· * η) k1]
  · linarith [key (-1) (-e₂) Y (by linarith) (by linarith), congrArg (· * η) k2]
  · linarith [key 1 e₂ Y (by linarith) (by linarith), congrArg (· * η) k1]
  · linarith [key (-1) 0 Y (by linarith) (by linarith), congrArg (· * η) k2]
  · linarith [key 1 0 Y (by linarith) (by linarith), congrArg (· * η) k1]
  · linarith [key 1 (-e₃) (-κ) (by linarith [h.left_le]) (by linarith [h'.left_le]),
      congrArg (· * η) k1]
  · linarith [key 2 (e₃ + e₁ + e₂) (-κ) (by linarith [h.right_le]) (by linarith [h'.right_le]),
      congrArg (· * η) k3]

/-- **The integral does not depend on the height.** -/
theorem lineIntegral_eq (hb : IsParameter b) (hY : Y < 1) (hκ : 0 < κ)
    (h : IsLineHeight Y κ σ e₁ e₂ e₃) (h' : IsLineHeight Y κ σ' e₁ e₂ e₃) :
    lineIntegral b σ x e₁ e₂ e₃ = lineIntegral b σ' x e₁ e₂ e₃ := by
  set H := halfWidth b with hH
  have h0 : 0 < H := hb.halfWidth_pos
  set η := min ((1 - Y) / 8) (κ / 8) with hηdef
  have hη : 0 < η := lt_min (by linarith) (by linarith)
  obtain ⟨K, hK0, hK⟩ := exists_norm_lineKernel_le hb (Y := (1 + Y) / 2) (by linarith) x
  have hd : |σ' - σ| ≤ 2 := by
    have := abs_le.1 h.mid_le
    have := abs_le.1 h'.mid_le
    rw [abs_le]; constructor <;> linarith
  let g : ℂ → ℝ → ℂ := fun τ t =>
    lineKernel b x e₁ e₂ e₃ ((t : ℂ) + H * σ * I + τ * (H * (σ' - σ) : ℝ))
  have hg : ∀ (τ : ℂ) (t : ℝ), g τ t = lineKernel b x e₁ e₂ e₃
      (((t + H * (σ' - σ) * τ.re : ℝ) : ℂ) + H * (σ + τ.im * (σ' - σ) : ℝ) * I) := fun τ t => by
    simp only [g]
    congr 1
    conv_lhs => rw [← re_add_im τ]
    push_cast; ring
  have hgood : ∀ τ ∈ segmentBand η, IsLineHeight ((1 + Y) / 2) (κ / 2)
      (σ + τ.im * (σ' - σ)) e₁ e₂ e₃ := fun τ hτ =>
    isLineHeight_segment hY h h' hη.le (min_le_left _ _) (min_le_right _ _) hτ.2.1.le hτ.2.2.le
  have key := integral_eq_of_translation (g := g) (μ := (volume : Measure ℝ)) hη
    (fun τ hτ => ?_)
    (bound := fun t => K * Real.exp (2 * π * H * (κ / 2) * (2 * H * η)) *
      Real.exp (-(2 * π * H * (κ / 2)) * |t|))
    ((integrable_exp_neg_mul_abs (by positivity)).const_mul _)
    (fun t τ hτ => ⟨?_, ?_⟩) (fun τ hτ => ?_)
  · have e0 : g 0 = fun t : ℝ => lineKernel b x e₁ e₂ e₃ ((t : ℂ) + H * σ * I) := funext fun t => by
      rw [hg]; simp
    have e1 : g I = fun t : ℝ => lineKernel b x e₁ e₂ e₃ ((t : ℂ) + H * σ' * I) :=
      funext fun t => by rw [hg]; simp
    rwa [e0, e1] at key
  · rw [show g τ = _ from funext (hg τ)]
    exact ((continuous_lineKernel hb (by linarith) (hgood τ hτ)).comp
      (continuous_id.add continuous_const)).aestronglyMeasurable
  · have hc := hgood τ hτ
    refine DifferentiableAt.comp (g := lineKernel b x e₁ e₂ e₃) τ
      (differentiableAt_lineKernel hb ?_ ?_ ?_) (by fun_prop)
    · convert hb.abs_im_lt (hc.fst_le.trans_lt (by linarith)) (r := 0) using 2
      simp [← hH]; ring
    · convert hb.abs_im_lt (hc.snd_le.trans_lt (by linarith)) (r := 0) using 2
      simp [← hH]; ring
    · convert hb.abs_im_lt (hc.mid_le.trans_lt (by linarith)) (r := 0) using 2
      simp [← hH]; ring
  · rw [hg, mul_assoc K, ← Real.exp_add]
    refine (hK _ _ _ _ _ (hgood τ hτ) _).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hK0.le)
    rw [← hH]
    have h1 : |H * (σ' - σ) * τ.re| ≤ 2 * H * η := by
      rw [abs_mul, abs_mul, abs_of_pos h0]
      nlinarith [mul_le_mul hd hτ.1.le (abs_nonneg τ.re) (by norm_num)]
    have h2 := abs_sub_abs_le_abs_sub t (-(H * (σ' - σ) * τ.re))
    rw [abs_neg, sub_neg_eq_add] at h2
    nlinarith [mul_le_mul_of_nonneg_left
      (show |t| - 2 * H * η ≤ |t + H * (σ' - σ) * τ.re| by linarith)
      (by positivity : (0 : ℝ) ≤ 2 * π * H * (κ / 2))]
  · simp only [hg, mul_I_re, mul_I_im, ofReal_re, ofReal_im, neg_zero, mul_zero, add_zero]
    exact integral_add_right_eq_self
      (fun t : ℝ => lineKernel b x e₁ e₂ e₃ ((t : ℂ) + H * (σ + τ.im * (σ' - σ) : ℝ) * I)) _

/-- Small deformations are admissible at the height `-1/2`. -/
theorem isLineHeight_neg_half (h1 : |e₁| ≤ 1 / 12) (h2 : |e₂| ≤ 1 / 12) (h3 : |e₃| ≤ 1 / 12) :
    IsLineHeight (7 / 12) (5 / 12) (-(1 / 2)) e₁ e₂ e₃ := by
  rw [abs_le] at h1 h2 h3
  constructor <;> (try rw [abs_le]) <;> (try constructor) <;> linarith

/-- At the height `-1/2` the integral is continuous in small deformations. -/
theorem tendsto_lineIntegral (hb : IsParameter b) (x : ℝ) {T : Type*} {L : Filter T}
    [L.IsCountablyGenerated] {f₁ f₂ f₃ : T → ℝ} (h₁ : Tendsto f₁ L (𝓝 0))
    (h₂ : Tendsto f₂ L (𝓝 0)) (h₃ : Tendsto f₃ L (𝓝 0)) :
    Tendsto (fun a => lineIntegral b (-(1 / 2)) x (f₁ a) (f₂ a) (f₃ a)) L
      (𝓝 (lineIntegral b (-(1 / 2)) x 0 0 0)) := by
  obtain ⟨K, hK0, hK⟩ := exists_norm_lineKernel_le hb (Y := 7 / 12) (by norm_num) x
  have hev : ∀ᶠ a in L, IsLineHeight (7 / 12) (5 / 12) (-(1 / 2)) (f₁ a) (f₂ a) (f₃ a) := by
    have hn : ∀ f : T → ℝ, Tendsto f L (𝓝 0) → ∀ᶠ a in L, |f a| ≤ 1 / 12 := fun f hf =>
      (hf.abs.eventually (eventually_le_nhds (by norm_num)))
    filter_upwards [hn _ h₁, hn _ h₂, hn _ h₃] with a k1 k2 k3
    exact isLineHeight_neg_half k1 k2 k3
  have hH := hb.halfWidth_pos
  refine tendsto_integral_filter_of_dominated_convergence
    (fun t : ℝ => K * Real.exp (-(2 * π * halfWidth b * (5 / 12)) * |t|))
    (hev.mono fun a ha => (continuous_lineKernel hb (by norm_num) ha).aestronglyMeasurable)
    (hev.mono fun a ha => Eventually.of_forall fun t => hK _ _ _ _ _ ha t)
    ((integrable_exp_neg_mul_abs (by positivity)).const_mul K)
    (Eventually.of_forall fun t => ?_)
  set z : ℂ := (t : ℂ) + halfWidth b * (-(1 / 2) : ℝ) * I with hz
  have hzim : |z.im| < halfWidth b := hb.abs_im_lt (by norm_num) (r := t)
  have hΦ : ∀ {f : T → ℝ}, Tendsto f L (𝓝 0) → ∀ r : ℝ, Tendsto
      (fun a => faddeevPhiC b (z + ((r : ℂ) + halfWidth b * f a * I))) L
      (𝓝 (faddeevPhiC b (z + ((r : ℂ) + halfWidth b * (0 : ℝ) * I)))) := fun {f} hf r =>
    Tendsto.comp (g := faddeevPhiC b)
      (hb.differentiableAt_faddeevPhiC (by simpa using hzim)).continuousAt
      (((by fun_prop : Continuous fun e : ℝ =>
        z + ((r : ℂ) + halfWidth b * e * I)).tendsto 0).comp hf)
  unfold lineKernel
  refine (Tendsto.comp ((by fun_prop : Continuous fun e : ℝ =>
      exp (π * I * z ^ 2 + 2 * π * halfWidth b * e * z)).tendsto 0) h₃).div
    (((hΦ h₁ x).mul (hΦ h₂ (-x))).mul tendsto_const_nhds) ?_
  refine mul_ne_zero (mul_ne_zero ?_ ?_) (hb.faddeevPhiC_ne_zero hzim) <;>
    exact hb.faddeevPhiC_ne_zero (by simpa using hzim)

/-- **The profile at the origin** is, up to a phase, the conjugate of `I_{1,3}`. -/
theorem waveProfile_zero {b : ℝ} (hb : 0 < b) :
    waveProfile (b : ℂ) 0 =
      exp (-(π * I / 3)) * starRingEnd ℂ (value 1 3 b (phiHalfWidth b / 2)) := by
  rw [waveProfile, value, ← integral_conj]
  simp only [halfWidth_ofReal, ofReal_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    mul_zero,
    neg_zero, exp_zero, mul_one, lineIntegral]
  congr 2
  funext t
  have him : |((t : ℂ) + ((phiHalfWidth b / 2 : ℝ) : ℂ) * I).im| < (b + b⁻¹) / 2 := by
    have := phiHalfWidth_pos hb
    rw [phiHalfWidth] at this
    simp only [add_im, ofReal_im, mul_im, ofReal_re, I_re, I_im, mul_one, add_zero,
      mul_zero, zero_add, phiHalfWidth]
    rw [abs_of_pos (by linarith)]
    linarith
  have hz : starRingEnd ℂ ((t : ℂ) + ((phiHalfWidth b / 2 : ℝ) : ℂ) * I) =
      (t : ℂ) + phiHalfWidth b * (-(1 / 2) : ℝ) * I := by
    simp only [map_add, map_mul, conj_ofReal, conj_I]
    push_cast; ring
  rw [integrand, map_mul, map_pow, AndersenKashaev.conj_faddeevPhi hb him, hz, ← exp_conj,
    lineKernel, halfWidth_ofReal, inv_pow, inv_mul_eq_div]
  simp only [map_mul, map_neg, map_natCast, conj_ofReal, conj_I, map_pow, hz]
  congr 1
  · congr 1
    push_cast; ring
  · simp only [AndersenKashaev.faddeevPhiC_ofReal hb, ofReal_zero, neg_zero, mul_zero, zero_mul,
      add_zero]
    ring

/-- The profile at the origin has the modulus of `I_{1,3}`. -/
theorem norm_waveProfile_zero {b : ℝ} (hb : 0 < b) :
    ‖waveProfile (b : ℂ) 0‖ = ‖value 1 3 b (phiHalfWidth b / 2)‖ := by
  rw [waveProfile_zero hb, norm_mul, norm_exp, RCLike.norm_conj]
  simp

end QuantisationTheory.FiveTwo

end
