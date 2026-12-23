/-
A smooth ramp and a smooth plateau on the unit interval, and the plane curve that moves from
one abscissa to another along the ramp, in front of or behind the plane `y = 0`.
-/
import Canon.Lemmas.Tangle.CollaredCurves

/-!
# The ramp and the plateau

For `0 < δ ≤ 1/2` the function `TangleB.Curve.ramp δ` is `0` near `0`, `1` near `1` and the
identity on `[δ, 1 - δ]`, and on `[0, 1]` it takes a value of `[δ, 1 - δ]` only at that value;
`TangleB.Curve.shelf δ` is `0` near `0` and near `1`, and `1` on `[δ, 1 - δ]`.

`TangleB.Curve.rampPath p e σ δ H` is the plane curve over the heights `z` from `0` to `H` that
stands at the abscissa `p` near the height `0` and at the abscissa `e` near the height `H`,
moves from `p` to `e` at constant speed in between, and lies at the depth `σ` while it moves.
-/

open Set
open scoped ContDiff

namespace TangleB

namespace Curve

/-- A smooth plateau on the unit interval: `0` for `t ≤ δ/3` and for `t ≥ 1 - δ/3`, and `1`
from `2δ/3` to `1 - 2δ/3`. -/
noncomputable def shelf (δ t : ℝ) : ℝ :=
  smoothStep (t / δ) * (1 - smoothStep ((t - 1) / δ + 1))

/-- A smooth ramp on the unit interval: `0` for `t ≤ δ/3`, `1` for `t ≥ 1 - δ/3`, and the
identity from `2δ/3` to `1 - 2δ/3`. -/
noncomputable def ramp (δ t : ℝ) : ℝ :=
  shelf δ t * t + smoothStep ((t - 1) / δ + 1)

theorem shelf_contDiff (δ : ℝ) : ContDiff ℝ ∞ (shelf δ) := by
  have h1 : ContDiff ℝ ∞ fun t : ℝ => smoothStep (t / δ) :=
    smoothStep_contDiff.comp (contDiff_id.div_const δ)
  have h2 : ContDiff ℝ ∞ fun t : ℝ => smoothStep ((t - 1) / δ + 1) :=
    smoothStep_contDiff.comp (((contDiff_id.sub contDiff_const).div_const δ).add contDiff_const)
  exact h1.mul (contDiff_const.sub h2)

theorem ramp_contDiff (δ : ℝ) : ContDiff ℝ ∞ (ramp δ) := by
  have h2 : ContDiff ℝ ∞ fun t : ℝ => smoothStep ((t - 1) / δ + 1) :=
    smoothStep_contDiff.comp (((contDiff_id.sub contDiff_const).div_const δ).add contDiff_const)
  exact ((shelf_contDiff δ).mul contDiff_id).add h2

section

variable {δ t : ℝ}

theorem smoothStep_div_of_le (hδ : 0 < δ) (h : t ≤ δ / 3) : smoothStep (t / δ) = 0 :=
  smoothStep_of_le (by rw [div_le_iff₀ hδ]; linarith)

theorem smoothStep_div_of_ge (hδ : 0 < δ) (h : 2 * δ / 3 ≤ t) : smoothStep (t / δ) = 1 :=
  smoothStep_of_ge (by rw [le_div_iff₀ hδ]; linarith)

theorem smoothStep_sub_of_le (hδ : 0 < δ) (h : t ≤ 1 - 2 * δ / 3) :
    smoothStep ((t - 1) / δ + 1) = 0 := by
  refine smoothStep_of_le ?_
  have : (t - 1) / δ ≤ -(2 / 3) := by rw [div_le_iff₀ hδ]; linarith
  linarith

theorem smoothStep_sub_of_ge (hδ : 0 < δ) (h : 1 - δ / 3 ≤ t) :
    smoothStep ((t - 1) / δ + 1) = 1 := by
  refine smoothStep_of_ge ?_
  have : -(1 / 3) ≤ (t - 1) / δ := by rw [le_div_iff₀ hδ]; linarith
  linarith

theorem shelf_of_le (hδ : 0 < δ) (h : t ≤ δ / 3) : shelf δ t = 0 := by
  rw [shelf, smoothStep_div_of_le hδ h, zero_mul]

theorem shelf_of_ge (hδ : 0 < δ) (h : 1 - δ / 3 ≤ t) : shelf δ t = 0 := by
  rw [shelf, smoothStep_sub_of_ge hδ h, sub_self, mul_zero]

theorem shelf_of_mem (hδ : 0 < δ) (h : t ∈ Icc (2 * δ / 3) (1 - 2 * δ / 3)) :
    shelf δ t = 1 := by
  rw [shelf, smoothStep_div_of_ge hδ h.1, smoothStep_sub_of_le hδ h.2]
  ring

theorem shelf_nonneg (δ t : ℝ) : 0 ≤ shelf δ t :=
  mul_nonneg (smoothStep_nonneg _) (sub_nonneg.2 (smoothStep_le_one _))

theorem shelf_le_one (δ t : ℝ) : shelf δ t ≤ 1 := by
  have h1 := smoothStep_nonneg (t / δ)
  have h2 := smoothStep_le_one (t / δ)
  have h3 := smoothStep_nonneg ((t - 1) / δ + 1)
  have h4 := smoothStep_le_one ((t - 1) / δ + 1)
  unfold shelf
  nlinarith

theorem ramp_of_le (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2) (h : t ≤ δ / 3) : ramp δ t = 0 := by
  rw [ramp, shelf_of_le hδ h, smoothStep_sub_of_le hδ (by linarith)]
  ring

theorem ramp_of_ge (hδ : 0 < δ) (h : 1 - δ / 3 ≤ t) : ramp δ t = 1 := by
  rw [ramp, shelf_of_ge hδ h, smoothStep_sub_of_ge hδ h]
  ring

theorem ramp_of_mem (hδ : 0 < δ) (h : t ∈ Icc (2 * δ / 3) (1 - 2 * δ / 3)) : ramp δ t = t := by
  rw [ramp, shelf_of_mem hδ h, smoothStep_sub_of_le hδ h.2]
  ring

/-- The ramp maps the unit interval to itself. -/
theorem ramp_mem (δ : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ramp δ t ∈ Icc (0 : ℝ) 1 := by
  have h1 := smoothStep_nonneg (t / δ)
  have h2 := smoothStep_le_one (t / δ)
  have h3 := smoothStep_nonneg ((t - 1) / δ + 1)
  have h4 := smoothStep_le_one ((t - 1) / δ + 1)
  have h5 := mul_nonneg h1 (sub_nonneg.2 h4)
  unfold ramp shelf
  constructor
  · have := mul_nonneg h5 ht.1
    linarith
  · have h6 : smoothStep (t / δ) * (1 - smoothStep ((t - 1) / δ + 1)) * t ≤
        1 * (1 - smoothStep ((t - 1) / δ + 1)) * 1 :=
      mul_le_mul (mul_le_mul_of_nonneg_right h2 (sub_nonneg.2 h4)) ht.2 ht.1
        (by linarith)
    linarith

/-- On the unit interval the ramp takes a value between `δ` and `1 - δ` only at that value. -/
theorem ramp_eq_iff (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2) (ht : t ∈ Icc (0 : ℝ) 1) {τ : ℝ}
    (hτ : τ ∈ Icc δ (1 - δ)) : ramp δ t = τ ↔ t = τ := by
  constructor
  · intro h
    rcases lt_or_ge t (2 * δ / 3) with h1 | h1
    · exfalso
      have hb : smoothStep ((t - 1) / δ + 1) = 0 := smoothStep_sub_of_le hδ (by linarith)
      have ha0 := smoothStep_nonneg (t / δ)
      have ha1 := smoothStep_le_one (t / δ)
      rw [ramp, shelf, hb] at h
      have : smoothStep (t / δ) * t ≤ 1 * t := mul_le_mul_of_nonneg_right ha1 ht.1
      linarith [hτ.1]
    · rcases le_or_gt t (1 - 2 * δ / 3) with h2 | h2
      · rw [ramp_of_mem hδ ⟨h1, h2⟩] at h
        exact h
      · exfalso
        have ha : smoothStep (t / δ) = 1 := smoothStep_div_of_ge hδ h1
        have hb0 := smoothStep_nonneg ((t - 1) / δ + 1)
        rw [ramp, shelf, ha] at h
        have : 0 ≤ smoothStep ((t - 1) / δ + 1) * (1 - t) := mul_nonneg hb0 (by linarith [ht.2])
        linarith [hτ.2]
  · rintro rfl
    exact ramp_of_mem hδ ⟨by linarith [hτ.1], by linarith [hτ.2]⟩

/-- Between `δ` and `1 - δ` the ramp has slope `1`. -/
theorem ramp_hasDerivAt (hδ : 0 < δ) {τ : ℝ} (hτ : τ ∈ Icc δ (1 - δ)) :
    HasDerivAt (ramp δ) 1 τ := by
  have hev : ramp δ =ᶠ[nhds τ] id := by
    have hmem : Ioo (2 * δ / 3) (1 - 2 * δ / 3) ∈ nhds τ :=
      Ioo_mem_nhds (by linarith [hτ.1]) (by linarith [hτ.2])
    filter_upwards [hmem] with y hy using ramp_of_mem hδ ⟨hy.1.le, hy.2.le⟩
  exact (hasDerivAt_id τ).congr_of_eventuallyEq hev

end

/-- The plane curve over the heights from `0` to `H` that stands at the abscissa `p` near the
height `0` and at the abscissa `e` near the height `H`, moves from `p` to `e` at constant speed
in between, and lies at the depth `σ` while it moves. -/
noncomputable def rampPath (p e σ δ H : ℝ) (z : ℝ) : ℝ × ℝ :=
  (p + (e - p) * ramp δ (z / H), σ * shelf δ (z / H))

theorem rampPath_contDiff (p e σ δ H : ℝ) : ContDiff ℝ ∞ (rampPath p e σ δ H) :=
  (contDiff_const.add (contDiff_const.mul ((ramp_contDiff δ).comp (contDiff_id.div_const H)))).prodMk
    (contDiff_const.mul ((shelf_contDiff δ).comp (contDiff_id.div_const H)))

section

variable {p e σ δ H z : ℝ}

theorem rampPath_of_le (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2) (hH : 0 < H) (h : z ≤ H * (δ / 3)) :
    rampPath p e σ δ H z = (p, 0) := by
  have h1 : z / H ≤ δ / 3 := by rw [div_le_iff₀ hH]; linarith
  rw [rampPath, ramp_of_le hδ hδ' h1, shelf_of_le hδ h1]
  simp

theorem rampPath_of_ge (hδ : 0 < δ) (hH : 0 < H) (h : H * (1 - δ / 3) ≤ z) :
    rampPath p e σ δ H z = (e, 0) := by
  have h1 : 1 - δ / 3 ≤ z / H := by rw [le_div_iff₀ hH]; linarith
  rw [rampPath, ramp_of_ge hδ h1, shelf_of_ge hδ h1]
  simp

/-- The abscissa of the curve stays between its two end abscissas. -/
theorem rampPath_fst_mem (hH : 0 < H) (hz : z ∈ Icc (0 : ℝ) H) :
    ∃ r ∈ Icc (0 : ℝ) 1, (rampPath p e σ δ H z).1 = (1 - r) * p + r * e := by
  have hz1 : z / H ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg hz.1 hH.le, (div_le_one hH).2 hz.2⟩
  exact ⟨ramp δ (z / H), ramp_mem δ hz1, by simp only [rampPath]; ring⟩

/-- The depth of the curve is at most `|σ|`. -/
theorem abs_rampPath_snd_le (p e σ δ H z : ℝ) : |(rampPath p e σ δ H z).2| ≤ |σ| := by
  have h0 := shelf_nonneg δ (z / H)
  have h1 := shelf_le_one δ (z / H)
  show |σ * shelf δ (z / H)| ≤ |σ|
  rw [abs_mul, abs_of_nonneg h0]
  exact mul_le_of_le_one_right (abs_nonneg σ) h1

/-- The curve stands over the abscissa `p + (e - p) * τ`, for `τ` between `δ` and `1 - δ`, only
at the height `H * τ`. -/
theorem rampPath_fst_eq_iff (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2) (hH : 0 < H) (hpe : e ≠ p)
    (hz : z ∈ Icc (0 : ℝ) H) {τ : ℝ} (hτ : τ ∈ Icc δ (1 - δ)) :
    (rampPath p e σ δ H z).1 = p + (e - p) * τ ↔ z = H * τ := by
  have hz1 : z / H ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg hz.1 hH.le, (div_le_one hH).2 hz.2⟩
  have h1 : (rampPath p e σ δ H z).1 = p + (e - p) * τ ↔ ramp δ (z / H) = τ := by
    show p + (e - p) * ramp δ (z / H) = p + (e - p) * τ ↔ _
    constructor
    · intro h
      have h2 : (e - p) * ramp δ (z / H) = (e - p) * τ := by linarith
      exact mul_left_cancel₀ (sub_ne_zero.2 hpe) h2
    · intro h
      rw [h]
  rw [h1, ramp_eq_iff hδ hδ' hz1 hτ, div_eq_iff hH.ne']
  exact ⟨fun h => by rw [h]; ring, fun h => by rw [h]; ring⟩

/-- The curve at the height `H * τ`, for `τ` between `δ` and `1 - δ`. -/
theorem rampPath_mul (hδ : 0 < δ) (hH : 0 < H) {τ : ℝ} (hτ : τ ∈ Icc δ (1 - δ)) :
    rampPath p e σ δ H (H * τ) = (p + (e - p) * τ, σ) := by
  have h1 : H * τ / H = τ := by field_simp
  have h2 : τ ∈ Icc (2 * δ / 3) (1 - 2 * δ / 3) := ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  rw [rampPath, h1, ramp_of_mem hδ h2, shelf_of_mem hδ h2, mul_one]

/-- The horizontal velocity of the curve at the height `H * τ`, for `τ` between `δ` and
`1 - δ`. -/
theorem deriv_rampPath_mul_fst (hδ : 0 < δ) (hH : 0 < H) {τ : ℝ} (hτ : τ ∈ Icc δ (1 - δ)) :
    (deriv (rampPath p e σ δ H) (H * τ)).1 = (e - p) / H := by
  have h1 : H * τ / H = τ := by field_simp
  have hd : HasDerivAt (fun z : ℝ => z / H) (1 / H) (H * τ) := by
    simpa using (hasDerivAt_id (H * τ)).div_const H
  have hr : HasDerivAt (fun z : ℝ => ramp δ (z / H)) (1 * (1 / H)) (H * τ) := by
    have := ramp_hasDerivAt hδ hτ
    rw [← h1] at this
    exact this.comp (H * τ) hd
  have hx : HasDerivAt (fun z : ℝ => p + (e - p) * ramp δ (z / H)) ((e - p) * (1 * (1 / H)))
      (H * τ) := (hr.const_mul (e - p)).const_add p
  have hdiff : DifferentiableAt ℝ (rampPath p e σ δ H) (H * τ) :=
    ((rampPath_contDiff p e σ δ H).differentiable (by simp)) _
  have hfst : HasDerivAt (fun z : ℝ => (rampPath p e σ δ H z).1)
      (deriv (rampPath p e σ δ H) (H * τ)).1 (H * τ) := hdiff.hasDerivAt.fst
  rw [← hfst.deriv]
  show deriv (fun z : ℝ => p + (e - p) * ramp δ (z / H)) (H * τ) = _
  rw [hx.deriv]
  ring

end

end Curve

end TangleB
