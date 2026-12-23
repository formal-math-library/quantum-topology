import Canon.Models.PantsTrace.Header
import Canon.Models.PantsTrace.Cylinder.Angle
import Canon.Models.PantsTrace.Cylinder.Radius
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod

open Set Function Real Filter
open scoped ContDiff Topology

noncomputable section

namespace PantsTrace

/-- The derivative of `smax` along a curve is `l f' + (1 - l) g' + μ ε'` with `l ∈ [0, 1]` and
`|μ| ≤ 1`. -/
theorem hasDerivAt_smax_weights {ε f g : ℝ → ℝ} {ε' f' g' x : ℝ} (hε : HasDerivAt ε ε' x)
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) (h : f x ≠ g x ∨ ε x ≠ 0) :
    ∃ l μ : ℝ, 0 ≤ l ∧ l ≤ 1 ∧ |μ| ≤ 1 ∧
      HasDerivAt (fun y => smax (ε y) (f y) (g y)) (l * f' + (1 - l) * g' + μ * ε') x :=
  ⟨_, _, (smax_weight_mem _ _ _ h).1, (smax_weight_mem _ _ _ h).2, smax_weight_eps _ _ _ h,
    (hasDerivAt_smax hε hf hg h).congr_deriv (by ring)⟩

/-- A convex combination of two positive slopes plus a term of size `≤ |e| ≤ s`
exceeds `-s`. -/
theorem slope_bound {l μ f' g' e s : ℝ} (hl0 : 0 ≤ l) (hl1 : l ≤ 1) (hμ : |μ| ≤ 1)
    (hf : 0 < f') (hg : 0 < g') (he : |e| ≤ s) : -s < l * f' + (1 - l) * g' + μ * e := by
  have h1 : -|e| ≤ μ * e := by
    have h2 : |μ * e| ≤ |e| := by
      rw [abs_mul]; nlinarith [abs_nonneg e, abs_nonneg μ]
    linarith [neg_abs_le (μ * e)]
  have h3 : 0 < l * f' + (1 - l) * g' := by
    rcases le_total f' g' with h | h
    · nlinarith [mul_le_mul_of_nonneg_left h (by linarith : (0 : ℝ) ≤ 1 - l)]
    · nlinarith [mul_le_mul_of_nonneg_left h hl0]
  linarith

/-- The bump `β x = smoothTransition (1 - (40 x)²)`: `1` at `0`, `0` for `|x| ≥ 1/40`. -/
def phiBump (x : ℝ) : ℝ := smoothTransition (1 - (40 * x) ^ 2)

/-- The bump is smooth. -/
theorem contDiff_phiBump : ContDiff ℝ ∞ phiBump :=
  smoothTransition.contDiff.comp (by fun_prop)

/-- The bump vanishes for `|x| ≥ 1/40`. -/
theorem phiBump_eq_zero {x : ℝ} (h : 1 / 40 ≤ |x|) : phiBump x = 0 := by
  apply smoothTransition.zero_of_nonpos
  have := sq_abs x
  nlinarith [abs_nonneg x]

/-- The bump is `1` at `0`. -/
theorem phiBump_zero : phiBump 0 = 1 :=
  smoothTransition.one_of_one_le (by norm_num)

/-- The derivative of the bump is bounded. -/
theorem exists_bound_deriv_phiBump : ∃ M, ∀ x, ‖deriv phiBump x‖ ≤ M := by
  have hc : HasCompactSupport phiBump := by
    refine HasCompactSupport.intro (isCompact_Icc (a := -(1 / 40)) (b := 1 / 40)) fun x hx => ?_
    apply phiBump_eq_zero
    rw [mem_Icc, not_and_or, not_le, not_le] at hx
    rcases hx with h | h
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith
  exact (contDiff_phiBump.continuous_deriv (by norm_num)).bounded_above_of_compact_support hc.deriv

/-- A bound for `|β'|`, chosen (`Classical.choose`) from the proved
`exists_bound_deriv_phiBump`: the one chosen constant of the cylinder. -/
def bumpBound : ℝ := Classical.choose exists_bound_deriv_phiBump

/-- The scale `κ = 1 / (1 + |M|)` of the smoothing, `M` a bound for `|β'|`. -/
def phiScale : ℝ := 1 / (1 + |bumpBound|)

/-- `κ > 0`. -/
theorem phiScale_pos : 0 < phiScale := by
  unfold phiScale; positivity

/-- `κ |β'| ≤ 1`. -/
theorem phiScale_mul_le (x : ℝ) : phiScale * |deriv phiBump x| ≤ 1 := by
  have h := Classical.choose_spec exists_bound_deriv_phiBump x
  rw [Real.norm_eq_abs] at h
  have h1 : |deriv phiBump x| ≤ |bumpBound| := h.trans (le_abs_self _)
  rw [phiScale, div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]
  linarith

/-- The width `κ (1 - t) β x` of the smoothing at offset `x` from a corner. -/
def phiEps (x t : ℝ) : ℝ := phiScale * (1 - t) * phiBump x

/-- No smoothing at `t = 1`. -/
theorem phiEps_one (x : ℝ) : phiEps x 1 = 0 := by
  rw [phiEps, sub_self, mul_zero, zero_mul]

/-- No smoothing at offset `|x| ≥ 1/40`. -/
theorem phiEps_far {x : ℝ} (h : 1 / 40 ≤ |x|) (t : ℝ) : phiEps x t = 0 := by
  rw [phiEps, phiBump_eq_zero h, mul_zero]

/-- The width is smooth in `(x, t)`. -/
theorem contDiff_phiEps : ContDiff ℝ ∞ fun p : ℝ × ℝ => phiEps p.1 p.2 := by
  have h := contDiff_phiBump
  unfold phiEps
  fun_prop

/-- The derivative of the width along `x`, for fixed `t`. -/
theorem hasDerivAt_phiEps (x t : ℝ) :
    HasDerivAt (fun y => phiEps y t) (phiScale * (1 - t) * deriv phiBump x) x :=
  ((contDiff_phiBump.differentiable (by norm_num) x).hasDerivAt).const_mul _

/-- The derivative of the width along `x` has size at most `1 - t`, for `t ≤ 1`. -/
theorem abs_deriv_phiEps_le {t : ℝ} (ht : t ≤ 1) (x : ℝ) :
    |phiScale * (1 - t) * deriv phiBump x| ≤ 1 - t := by
  rw [abs_mul, abs_mul, abs_of_pos phiScale_pos, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - t)]
  have := phiScale_mul_le x
  nlinarith

/-- The gap `smax ε f g - max f g`: `0` at `ε = 0`. -/
def smaxGap (ε f g : ℝ) : ℝ := smax ε f g - max f g

/-- The gap vanishes at `ε = 0`. -/
theorem smaxGap_zero (f g : ℝ) : smaxGap 0 f g = 0 := by
  rw [smaxGap, smax_zero, sub_self]

/-- The correction of `ψK` near the corners `u = -1/2` (a `max`) and `u = 1/2` (a `min`). -/
def phiCorr (u t : ℝ) : ℝ :=
  smaxGap (phiEps (u + 1 / 2) t) (ψHole u - π) (ψBand u) -
    smaxGap (phiEps (u - 1 / 2) t) (-ψBand u) (-ψHole u)

/-- The smoothed angle on the base period `u ∈ [-π/2, π/2)`. -/
def cylΨ₀ (u t : ℝ) : ℝ := ψK u + phiCorr u t

/-- The reduction of `θ` into the base period `[-π/2, π/2)`. -/
def phiRed (θ : ℝ) : ℝ := toIcoMod pi_pos (-(π / 2)) θ

/-- The smoothed angle: `ψK θ` plus the correction read on the base period. -/
def cylΨ (θ t : ℝ) : ℝ := ψK θ + phiCorr (phiRed θ) t

/-- The angle of the cylinder at `(θ, t)`. -/
def cylΦ (θ t : ℝ) : ℝ := (1 - t) * (θ - π / 2) + t * cylΨ θ t

/-- No correction at `t = 1`. -/
theorem phiCorr_one (u : ℝ) : phiCorr u 1 = 0 := by
  rw [phiCorr, phiEps_one, phiEps_one, smaxGap_zero, smaxGap_zero, sub_self]

/-- No correction away from the corners. -/
theorem phiCorr_far {u : ℝ} (h1 : 1 / 40 ≤ |u + 1 / 2|) (h2 : 1 / 40 ≤ |u - 1 / 2|) (t : ℝ) :
    phiCorr u t = 0 := by
  rw [phiCorr, phiEps_far h1, phiEps_far h2, smaxGap_zero, smaxGap_zero, sub_self]

/-- No correction for `|u| ≥ 1`. -/
theorem phiCorr_of_one_le {u : ℝ} (h : 1 ≤ |u|) (t : ℝ) : phiCorr u t = 0 := by
  refine phiCorr_far ?_ ?_ t
  · rcases le_abs.1 h with h' | h'
    · exact le_abs.2 (Or.inl (by linarith))
    · exact le_abs.2 (Or.inr (by linarith))
  · rcases le_abs.1 h with h' | h'
    · exact le_abs.2 (Or.inl (by linarith))
    · exact le_abs.2 (Or.inr (by linarith))

/-- At `t = 0` the angle is `θ - π/2`. -/
theorem cylΦ_zero (θ : ℝ) : cylΦ θ 0 = θ - π / 2 := by
  rw [cylΦ, sub_zero, one_mul, zero_mul, add_zero]

/-- At `t = 1` the angle is `ψK θ`. -/
theorem cylΦ_one (θ : ℝ) : cylΦ θ 1 = ψK θ := by
  rw [cylΦ, cylΨ, phiCorr_one, sub_self, zero_mul, zero_add, one_mul, add_zero]

/-- `ψK (θ + 2π) = ψK θ + 2π`. -/
theorem ψK_add_two_pi (θ : ℝ) : ψK (θ + 2 * π) = ψK θ + 2 * π := by
  rw [show θ + 2 * π = θ + π + π by ring, ψK_add_pi, ψK_add_pi]; ring

/-- The reduction is `2π`-periodic. -/
theorem phiRed_add_two_pi (θ : ℝ) : phiRed (θ + 2 * π) = phiRed θ := by
  rw [phiRed, phiRed, show θ + 2 * π = θ + π + π by ring, toIcoMod_add_right,
    toIcoMod_add_right]

/-- `Φ (θ + 2π) t = Φ θ t + 2π`. -/
theorem cylΦ_periodic (θ t : ℝ) : cylΦ (θ + 2 * π) t = cylΦ θ t + 2 * π := by
  rw [cylΦ, cylΦ, cylΨ, cylΨ, phiRed_add_two_pi, ψK_add_two_pi]; ring

/-- `ψHole` is `π`-periodic. -/
theorem ψHole_add_pi (x : ℝ) : ψHole (x + π) = ψHole x := by
  unfold ψHole
  rw [show 2 * (x + π) = 2 * x + 2 * π by ring, sin_add_two_pi, cos_add_two_pi]

/-- `cos (9/10) < 5/6`. -/
theorem cos_nine_tenths_lt : cos (9 / 10) < 5 / 6 := by
  have h := cos_bound (x := 9 / 10) (by rw [abs_of_pos (by norm_num)]; norm_num)
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 9 / 10)] at h
  have := (abs_le.1 h).2
  norm_num at this ⊢
  linarith

/-- The hole branch turns forward for `9/20 ≤ |x| ≤ π/2`. -/
theorem hole_slope_pos {x : ℝ} (h1 : 9 / 20 ≤ |x|) (h2 : |x| ≤ π / 2) :
    0 < 2 * (1 - a * cos (2 * x)) / ((a - cos (2 * x)) ^ 2 + sin (2 * x) ^ 2) := by
  have hc : cos (2 * x) = cos (2 * |x|) := by
    rw [← cos_abs (2 * x), abs_mul, abs_two]
  have hle : cos (2 * |x|) ≤ cos (9 / 10) :=
    cos_le_cos_of_nonneg_of_le_pi (by norm_num) (by linarith) (by linarith)
  have hD := hole_den_pos x
  have ha : a = 6 / 5 := rfl
  have hcos := cos_nine_tenths_lt
  apply div_pos _ (by positivity)
  rw [hc, ha]
  linarith

/-- The band branch always turns forward. -/
theorem band_slope_pos (x : ℝ) :
    0 < 2 * (a - cos 1) * sin 1 / (sin 1 ^ 2 + (2 * x * (a - cos 1)) ^ 2) :=
  have hs : 0 < sin 1 := sin_pos_of_pos_of_lt_pi one_pos (by linarith [pi_gt_three])
  div_pos (mul_pos (mul_pos two_pos band_pos) hs)
    (add_pos_of_pos_of_nonneg (pow_pos hs 2) (sq_nonneg _))

/-- `ψBand - ψHole` is strictly increasing on `[-11/20, 11/20]`. -/
theorem strictMonoOn_band_sub_hole :
    StrictMonoOn (fun x => ψBand x - ψHole x) (Icc (-(11 / 20)) (11 / 20)) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) ((contDiff_ψBand.continuous.sub
      contDiff_ψHole.continuous).continuousOn) fun x hx => ?_
  rw [interior_Icc] at hx
  have hd : HasDerivAt (fun x => ψBand x - ψHole x) _ x :=
    (hasDerivAt_ψBand x).sub (hasDerivAt_ψHole x)
  rw [hd.deriv, sub_pos]
  exact deriv_gap (abs_le.2 ⟨hx.1.le, hx.2.le⟩)

/-- The branches meet at `1/2`. -/
theorem band_eq_hole_half : ψBand (1 / 2) = ψHole (1 / 2) := by
  have hpi := pi_gt_three
  rw [← ψK_band ⟨by norm_num, le_refl _⟩, ← ψK_hole ⟨le_refl _, by linarith⟩]

/-- The branches meet at `-1/2`, up to `π`. -/
theorem band_eq_hole_neg_half : ψBand (-(1 / 2)) = ψHole (-(1 / 2)) - π := by
  have hpi := pi_gt_three
  have h1 := ψK_add_pi (-(1 / 2))
  rw [ψK_band ⟨le_refl _, by norm_num⟩, show -(1 / 2) + π = π - 1 / 2 by ring,
    ψK_hole ⟨by linarith, le_refl _⟩] at h1
  have h2 := ψHole_add_pi (-(1 / 2))
  rw [show -(1 / 2) + π = π - 1 / 2 by ring] at h2
  linarith

/-- Near `1/2` the branches meet only at `1/2`. -/
theorem band_ne_hole {u : ℝ} (h : u ∈ Icc (-(11 / 20)) (11 / 20)) (hu : u ≠ 1 / 2) :
    ψBand u ≠ ψHole u := by
  intro he
  apply hu
  refine strictMonoOn_band_sub_hole.injOn h ⟨by norm_num, by norm_num⟩ ?_
  show ψBand u - ψHole u = ψBand (1 / 2) - ψHole (1 / 2)
  rw [he, band_eq_hole_half, sub_self, sub_self]

/-- Near `-1/2` the branches meet only at `-1/2`. -/
theorem hole_ne_band {u : ℝ} (h : u ∈ Icc (-(11 / 20)) (11 / 20)) (hu : u ≠ -(1 / 2)) :
    ψHole u - π ≠ ψBand u := by
  intro he
  apply hu
  refine strictMonoOn_band_sub_hole.injOn h ⟨by norm_num, by norm_num⟩ ?_
  show ψBand u - ψHole u = ψBand (-(1 / 2)) - ψHole (-(1 / 2))
  rw [← he, band_eq_hole_neg_half]
  ring

/-- Near `-1/2`, `ψK` is the `max` of the shifted hole branch and the band branch. -/
theorem ψK_eq_max_neg {u : ℝ} (h : u ∈ Icc (-(11 / 20)) (-(9 / 20))) :
    ψK u = max (ψHole u - π) (ψBand u) := by
  have hpi := pi_gt_three
  have h1 := ψK_eq_max (θ := u + π) ⟨by linarith [h.1], by linarith [h.2]⟩
  rw [ψK_add_pi, ψHole_add_pi, add_sub_cancel_right] at h1
  rcases le_total (ψHole u) (ψBand u + π) with hh | hh
  · rw [max_eq_right hh] at h1
    rw [max_eq_right (by linarith)]
    linarith
  · rw [max_eq_left hh] at h1
    rw [max_eq_left (by linarith)]
    linarith

/-- Near `u = 1/2` the smoothed angle is a smoothed `min`. -/
theorem cylΨ₀_min {u : ℝ} (h : u ∈ Icc (9 / 20) (11 / 20)) (t : ℝ) :
    cylΨ₀ u t = -smax (phiEps (u - 1 / 2) t) (-ψBand u) (-ψHole u) := by
  have h1 : 1 / 40 ≤ |u + 1 / 2| := by
    rw [abs_of_pos (by linarith [h.1])]; linarith [h.1]
  rw [cylΨ₀, phiCorr, phiEps_far h1, smaxGap_zero, smaxGap, ψK_eq_min h]
  rcases le_total (ψBand u) (ψHole u) with hh | hh
  · rw [min_eq_left hh, max_eq_left (neg_le_neg hh)]; ring
  · rw [min_eq_right hh, max_eq_right (neg_le_neg hh)]; ring

/-- Near `u = -1/2` the smoothed angle is a smoothed `max`. -/
theorem cylΨ₀_max {u : ℝ} (h : u ∈ Icc (-(11 / 20)) (-(9 / 20))) (t : ℝ) :
    cylΨ₀ u t = smax (phiEps (u + 1 / 2) t) (ψHole u - π) (ψBand u) := by
  have h1 : 1 / 40 ≤ |u - 1 / 2| := by
    rw [abs_of_neg (by linarith [h.2])]; linarith [h.2]
  rw [cylΨ₀, phiCorr, phiEps_far h1, smaxGap_zero, smaxGap, ψK_eq_max_neg h]
  ring

/-- Off the corner windows of the base period, `ψK` is locally one smooth branch, turning
forward. -/
theorem ψK_branch {u : ℝ} (hu : u ∈ Icc (-(π / 2)) (π / 2)) (h3 : 1 / 20 ≤ |u - 1 / 2|)
    (h4 : 1 / 20 ≤ |u + 1 / 2|) :
    ∃ F : ℝ → ℝ, ContDiff ℝ ∞ F ∧ ψK =ᶠ[𝓝 u] F ∧ ∃ d, 0 < d ∧ HasDerivAt F d u := by
  have hpi := pi_gt_three
  rcases lt_or_ge u (-(1 / 2)) with hl | hl
  · refine ⟨fun x => ψHole x - π, contDiff_ψHole.sub contDiff_const, ?_, _,
      hole_slope_pos (x := u) ?_ ?_, (hasDerivAt_ψHole u).sub_const π⟩
    · have hev := ψK_eventuallyEq_hole (θ := u + π) ⟨by linarith [hu.1], by linarith⟩
      have h5 := ((continuous_add_const π).tendsto u).eventually hev
      filter_upwards [h5] with x hx
      have h6 := ψK_add_pi x
      rw [ψHole_add_pi] at hx
      linarith
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_neg (by linarith)]; linarith [hu.1]
  rcases lt_or_ge u (1 / 2) with hm | hm
  · have h7 : -(1 / 2) < u := by
      rcases le_abs.1 h4 with h | h <;> linarith
    exact ⟨ψBand, contDiff_ψBand, ψK_eventuallyEq_band ⟨h7, hm⟩, _, band_slope_pos u,
      hasDerivAt_ψBand u⟩
  · have h7 : 1 / 2 < u := by
      rcases le_abs.1 h3 with h | h <;> linarith
    exact ⟨ψHole, contDiff_ψHole, ψK_eventuallyEq_hole ⟨h7, by linarith [hu.2]⟩, _,
      hole_slope_pos (x := u) (by rw [abs_of_pos (by linarith)]; linarith)
        (by rw [abs_of_pos (by linarith)]; exact hu.2), hasDerivAt_ψHole u⟩

/-- The smoothed angle on the base period is jointly continuous. -/
theorem continuous_cylΨ₀ : Continuous fun p : ℝ × ℝ => cylΨ₀ p.1 p.2 := by
  have hK := continuous_ψK
  have hB := contDiff_ψBand.continuous
  have hH := contDiff_ψHole.continuous
  have hβ := contDiff_phiBump.continuous
  unfold cylΨ₀ phiCorr smaxGap smax phiEps
  fun_prop

/-- Off the open window `(9/20, 11/20)`, `|u - 1/2| ≥ 1/20`. -/
theorem abs_sub_half_of_not_mem {u : ℝ} (h : u ∉ Ioo (9 / 20) (11 / 20)) :
    1 / 20 ≤ |u - 1 / 2| := by
  rw [mem_Ioo, not_and_or, not_lt, not_lt] at h
  rcases h with h | h
  · exact le_abs.2 (Or.inr (by linarith))
  · exact le_abs.2 (Or.inl (by linarith))

/-- Off the open window `(-11/20, -9/20)`, `|u + 1/2| ≥ 1/20`. -/
theorem abs_add_half_of_not_mem {u : ℝ} (h : u ∉ Ioo (-(11 / 20)) (-(9 / 20))) :
    1 / 20 ≤ |u + 1 / 2| := by
  rw [mem_Ioo, not_and_or, not_lt, not_lt] at h
  rcases h with h | h
  · exact le_abs.2 (Or.inr (by linarith))
  · exact le_abs.2 (Or.inl (by linarith))

/-- Off the corner windows, the smoothed angle is `ψK` near `u`, for every `t`. -/
theorem cylΨ₀_eventuallyEq {u : ℝ} (h3 : 1 / 20 ≤ |u - 1 / 2|) (h4 : 1 / 20 ≤ |u + 1 / 2|) :
    ∀ᶠ v in 𝓝 u, ∀ t, cylΨ₀ v t = ψK v := by
  have ho : IsOpen ({x : ℝ | 1 / 40 < |x - 1 / 2|} ∩ {x : ℝ | 1 / 40 < |x + 1 / 2|}) :=
    (isOpen_lt continuous_const (by fun_prop : Continuous fun x : ℝ => |x - 1 / 2|)).inter
      (isOpen_lt continuous_const (by fun_prop : Continuous fun x : ℝ => |x + 1 / 2|))
  filter_upwards [ho.mem_nhds ⟨show 1 / 40 < |u - 1 / 2| by linarith,
    show 1 / 40 < |u + 1 / 2| by linarith⟩] with v hv t
  rw [cylΨ₀, phiCorr_far hv.2.le hv.1.le, add_zero]

/-- The width at the corner `1/2` is nonzero for `t ≠ 1`; elsewhere in the window the branches
differ. -/
theorem min_ne {u t : ℝ} (hA : u ∈ Ioo (9 / 20) (11 / 20))
    (h : t ≠ 1 ∨ (u ≠ 1 / 2 ∧ u ≠ -(1 / 2))) :
    -ψBand u ≠ -ψHole u ∨ phiEps (u - 1 / 2) t ≠ 0 := by
  by_cases hu2 : u = 1 / 2
  · right
    have ht : t ≠ 1 := by
      rcases h with h | h
      · exact h
      · exact absurd hu2 h.1
    rw [hu2, sub_self, phiEps, phiBump_zero, mul_one]
    exact mul_ne_zero phiScale_pos.ne' (sub_ne_zero.2 (Ne.symm ht))
  · left
    exact fun he => band_ne_hole ⟨by linarith [hA.1], by linarith [hA.2]⟩ hu2 (neg_inj.1 he)

/-- The width at the corner `-1/2` is nonzero for `t ≠ 1`; elsewhere in the window the branches
differ. -/
theorem max_ne {u t : ℝ} (hB : u ∈ Ioo (-(11 / 20)) (-(9 / 20)))
    (h : t ≠ 1 ∨ (u ≠ 1 / 2 ∧ u ≠ -(1 / 2))) :
    ψHole u - π ≠ ψBand u ∨ phiEps (u + 1 / 2) t ≠ 0 := by
  by_cases hu2 : u = -(1 / 2)
  · right
    have ht : t ≠ 1 := by
      rcases h with h | h
      · exact h
      · exact absurd hu2 h.2
    rw [hu2, neg_add_cancel, phiEps, phiBump_zero, mul_one]
    exact mul_ne_zero phiScale_pos.ne' (sub_ne_zero.2 (Ne.symm ht))
  · left
    exact hole_ne_band ⟨by linarith [hB.1], by linarith [hB.2]⟩ hu2

/-- The smoothed angle is jointly smooth on the base period, except at `t = 1` at `u = ±1/2`. -/
theorem contDiffAt_cylΨ₀ {u t : ℝ} (hu : u ∈ Icc (-(π / 2)) (π / 2))
    (h : t ≠ 1 ∨ (u ≠ 1 / 2 ∧ u ≠ -(1 / 2))) :
    ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => cylΨ₀ p.1 p.2) (u, t) := by
  have hB := contDiff_ψBand
  have hH := contDiff_ψHole
  have hE := contDiff_phiEps
  by_cases hA : u ∈ Ioo (9 / 20) (11 / 20)
  · have hev : (fun p : ℝ × ℝ => cylΨ₀ p.1 p.2) =ᶠ[𝓝 (u, t)]
        fun p => -smax (phiEps (p.1 - 1 / 2) p.2) (-ψBand p.1) (-ψHole p.1) :=
      ((continuous_fst.tendsto (u, t)).eventually (Ioo_mem_nhds hA.1 hA.2)).mono
        fun p hp => cylΨ₀_min (Ioo_subset_Icc_self hp) p.2
    have hε : ContDiff ℝ ∞ fun p : ℝ × ℝ => phiEps (p.1 - 1 / 2) p.2 :=
      hE.comp (by fun_prop : ContDiff ℝ ∞ fun p : ℝ × ℝ => (p.1 - 1 / 2, p.2))
    have hin : ContDiff ℝ ∞
        fun p : ℝ × ℝ => (phiEps (p.1 - 1 / 2) p.2, -ψBand p.1, -ψHole p.1) := by
      fun_prop
    have hg := (contDiffAt_smax (min_ne hA h)).of_le (m := ∞) le_top
    exact (ContDiffAt.comp (g := fun q : ℝ × ℝ × ℝ => smax q.1 q.2.1 q.2.2) (u, t) hg
      hin.contDiffAt).neg.congr_of_eventuallyEq hev
  by_cases hBw : u ∈ Ioo (-(11 / 20)) (-(9 / 20))
  · have hev : (fun p : ℝ × ℝ => cylΨ₀ p.1 p.2) =ᶠ[𝓝 (u, t)]
        fun p => smax (phiEps (p.1 + 1 / 2) p.2) (ψHole p.1 - π) (ψBand p.1) :=
      ((continuous_fst.tendsto (u, t)).eventually (Ioo_mem_nhds hBw.1 hBw.2)).mono
        fun p hp => cylΨ₀_max (Ioo_subset_Icc_self hp) p.2
    have hε : ContDiff ℝ ∞ fun p : ℝ × ℝ => phiEps (p.1 + 1 / 2) p.2 :=
      hE.comp (by fun_prop : ContDiff ℝ ∞ fun p : ℝ × ℝ => (p.1 + 1 / 2, p.2))
    have hin : ContDiff ℝ ∞
        fun p : ℝ × ℝ => (phiEps (p.1 + 1 / 2) p.2, ψHole p.1 - π, ψBand p.1) := by
      fun_prop
    have hg := (contDiffAt_smax (max_ne hBw h)).of_le (m := ∞) le_top
    exact (ContDiffAt.comp (g := fun q : ℝ × ℝ × ℝ => smax q.1 q.2.1 q.2.2) (u, t) hg
      hin.contDiffAt).congr_of_eventuallyEq hev
  have h3 := abs_sub_half_of_not_mem hA
  have h4 := abs_add_half_of_not_mem hBw
  obtain ⟨F, hF, hKF, -⟩ := ψK_branch hu h3 h4
  have hev : (fun p : ℝ × ℝ => cylΨ₀ p.1 p.2) =ᶠ[𝓝 (u, t)] fun p => F p.1 := by
    filter_upwards [(continuous_fst.tendsto (u, t)).eventually
      ((cylΨ₀_eventuallyEq h3 h4).and hKF)] with p hp
    rw [hp.1 p.2, hp.2]
  exact (hF.contDiffAt.comp (u, t) contDiffAt_fst).congr_of_eventuallyEq hev

/-- For `t ≤ 1`, the `u`-derivative of the smoothed angle on the base period exceeds
`-(1 - t)`, except at `t = 1` at `u = ±1/2`. -/
theorem hasDerivAt_cylΨ₀ {u t : ℝ} (hu : u ∈ Icc (-(π / 2)) (π / 2)) (ht : t ≤ 1)
    (h : t ≠ 1 ∨ (u ≠ 1 / 2 ∧ u ≠ -(1 / 2))) :
    ∃ d, -(1 - t) < d ∧ HasDerivAt (fun v => cylΨ₀ v t) d u := by
  by_cases hA : u ∈ Ioo (9 / 20) (11 / 20)
  · have hev : (fun v => cylΨ₀ v t) =ᶠ[𝓝 u]
        fun v => -smax (phiEps (v - 1 / 2) t) (-ψBand v) (-ψHole v) := by
      filter_upwards [Ioo_mem_nhds hA.1 hA.2] with v hv
      exact cylΨ₀_min (Ioo_subset_Icc_self hv) t
    obtain ⟨l, μ, hl0, hl1, hμ, hd⟩ := hasDerivAt_smax_weights
      ((hasDerivAt_phiEps (u - 1 / 2) t).comp_sub_const u (1 / 2))
      (hasDerivAt_ψBand u).neg (hasDerivAt_ψHole u).neg (min_ne hA h)
    have hb := slope_bound (μ := -μ) hl0 hl1 (by rwa [abs_neg]) (band_slope_pos u)
      (hole_slope_pos (x := u) (by rw [abs_of_pos (by linarith [hA.1])]; linarith [hA.1])
        (by rw [abs_of_pos (by linarith [hA.1])]; linarith [hA.2, pi_gt_three]))
      (abs_deriv_phiEps_le ht (u - 1 / 2))
    exact ⟨_, hb, (hd.neg.congr_deriv (by ring)).congr_of_eventuallyEq hev⟩
  by_cases hBw : u ∈ Ioo (-(11 / 20)) (-(9 / 20))
  · have hev : (fun v => cylΨ₀ v t) =ᶠ[𝓝 u]
        fun v => smax (phiEps (v + 1 / 2) t) (ψHole v - π) (ψBand v) := by
      filter_upwards [Ioo_mem_nhds hBw.1 hBw.2] with v hv
      exact cylΨ₀_max (Ioo_subset_Icc_self hv) t
    obtain ⟨l, μ, hl0, hl1, hμ, hd⟩ := hasDerivAt_smax_weights
      ((hasDerivAt_phiEps (u + 1 / 2) t).comp_add_const u (1 / 2))
      ((hasDerivAt_ψHole u).sub_const π) (hasDerivAt_ψBand u) (max_ne hBw h)
    have hb := slope_bound hl0 hl1 hμ
      (hole_slope_pos (x := u) (by rw [abs_of_neg (by linarith [hBw.2])]; linarith [hBw.2])
        (by rw [abs_of_neg (by linarith [hBw.2])]; linarith [hBw.1, pi_gt_three]))
      (band_slope_pos u) (abs_deriv_phiEps_le ht (u + 1 / 2))
    exact ⟨_, hb, hd.congr_of_eventuallyEq hev⟩
  have h3 := abs_sub_half_of_not_mem hA
  have h4 := abs_add_half_of_not_mem hBw
  obtain ⟨F, -, hKF, d, hd, hFd⟩ := ψK_branch hu h3 h4
  refine ⟨d, by linarith, hFd.congr_of_eventuallyEq ?_⟩
  filter_upwards [(cylΨ₀_eventuallyEq h3 h4).and hKF] with v hv
  rw [hv.1 t, hv.2]

/-- Near every `θ₀` the smoothed angle is read on the base period through one shift `kπ`. -/
theorem cylΨ_local (θ₀ : ℝ) : ∃ k : ℤ, θ₀ - k * π ∈ Ico (-(π / 2)) (π / 2) ∧
    ∀ᶠ θ in 𝓝 θ₀, ∀ t, cylΨ θ t = cylΨ₀ (θ - k * π) t + k * π := by
  have hpi := pi_gt_three
  set k := toIcoDiv pi_pos (-(π / 2)) θ₀ with hk
  have hmem : θ₀ - k * π ∈ Ico (-(π / 2)) (π / 2) := by
    have := toIcoMod_mem_Ico pi_pos (-(π / 2)) θ₀
    rw [← self_sub_toIcoDiv_zsmul, zsmul_eq_mul] at this
    rwa [show -(π / 2) + π = π / 2 by ring] at this
  have hψ : ∀ θ, ψK θ = ψK (θ - k * π) + k * π := fun θ => by
    have := ψK_add_int_mul (θ - k * π) k
    rw [sub_add_cancel] at this
    exact this
  have hdiv : ∀ θ (m : ℤ), θ - m * π ∈ Ico (-(π / 2)) (π / 2) → phiRed θ = θ - m * π := by
    intro θ m hm
    have hm' : θ - m • π ∈ Ico (-(π / 2)) (-(π / 2) + π) := by
      rw [zsmul_eq_mul, show -(π / 2) + π = π / 2 by ring]; exact hm
    rw [phiRed, ← self_sub_toIcoDiv_zsmul, toIcoDiv_eq_of_sub_zsmul_mem_Ico pi_pos hm',
      zsmul_eq_mul]
  refine ⟨k, hmem, ?_⟩
  rcases eq_or_lt_of_le hmem.1 with he | hlt
  · filter_upwards [Ioo_mem_nhds (show θ₀ - 1 / 2 < θ₀ by linarith)
      (show θ₀ < θ₀ + 1 / 2 by linarith)] with θ hθ t
    rcases le_or_gt θ₀ θ with hle | hlt'
    · rw [cylΨ, hdiv θ k ⟨by linarith, by linarith [hθ.2]⟩, hψ θ, cylΨ₀]
      ring
    · have h1 : phiRed θ = θ - ((k - 1 : ℤ) : ℝ) * π :=
        hdiv θ (k - 1) ⟨by push_cast; linarith [hθ.1], by push_cast; linarith⟩
      have h2 : 1 ≤ |θ - ((k - 1 : ℤ) : ℝ) * π| := by
        push_cast
        rw [abs_of_pos (by linarith [hθ.1])]; linarith [hθ.1]
      have h3 : 1 ≤ |θ - k * π| := by
        rw [abs_of_neg (by linarith)]; linarith
      rw [cylΨ, h1, hψ θ, cylΨ₀, phiCorr_of_one_le h2, phiCorr_of_one_le h3]
      ring
  · filter_upwards [Ioo_mem_nhds (show θ₀ - (θ₀ - k * π + π / 2) < θ₀ by linarith)
      (show θ₀ < θ₀ + (π / 2 - (θ₀ - k * π)) by linarith [hmem.2])] with θ hθ t
    rw [cylΨ, hdiv θ k ⟨by linarith [hθ.1], by linarith [hθ.2]⟩, hψ θ, cylΨ₀]
    ring

/-- Near every `θ₀`, `Φ` is the base-period formula through one shift `kπ`. -/
theorem cylΦ_local (θ₀ : ℝ) : ∃ k : ℤ, θ₀ - k * π ∈ Ico (-(π / 2)) (π / 2) ∧
    ∀ᶠ θ in 𝓝 θ₀, ∀ t,
      cylΦ θ t = (1 - t) * (θ - π / 2) + t * (cylΨ₀ (θ - k * π) t + k * π) := by
  obtain ⟨k, hk, hev⟩ := cylΨ_local θ₀
  exact ⟨k, hk, hev.mono fun θ hθ t => by rw [cylΦ, hθ t]⟩

/-- Off `cornerSet`, the base-period point is not `±1/2`. -/
theorem base_ne_of {θ t : ℝ} (k : ℤ) (h : t ≠ 1 ∨ θ ∉ cornerSet) :
    t ≠ 1 ∨ (θ - k * π ≠ 1 / 2 ∧ θ - k * π ≠ -(1 / 2)) := by
  rcases h with h | h
  · exact Or.inl h
  · exact Or.inr ⟨fun he => h ⟨k, Or.inl (by linarith)⟩, fun he => h ⟨k, Or.inr (by linarith)⟩⟩

/-- `Φ` is jointly continuous. -/
theorem continuous_cylΦ : Continuous fun p : ℝ × ℝ => cylΦ p.1 p.2 := by
  refine continuous_iff_continuousAt.2 fun p => ?_
  obtain ⟨k, -, hev⟩ := cylΦ_local p.1
  have hev' : (fun q : ℝ × ℝ => cylΦ q.1 q.2) =ᶠ[𝓝 p]
      fun q => (1 - q.2) * (q.1 - π / 2) + q.2 * (cylΨ₀ (q.1 - k * π) q.2 + k * π) :=
    ((continuous_fst.tendsto p).eventually hev).mono fun q hq => hq q.2
  have hc : Continuous fun q : ℝ × ℝ => cylΨ₀ (q.1 - k * π) q.2 :=
    continuous_cylΨ₀.comp (by fun_prop : Continuous fun q : ℝ × ℝ => (q.1 - k * π, q.2))
  have hr : Continuous fun q : ℝ × ℝ =>
      (1 - q.2) * (q.1 - π / 2) + q.2 * (cylΨ₀ (q.1 - k * π) q.2 + k * π) :=
    ((continuous_const.sub continuous_snd).mul (continuous_fst.sub continuous_const)).add
      (continuous_snd.mul (hc.add continuous_const))
  exact hr.continuousAt.congr hev'.symm

/-- For each `t`, `Φ (·, t)` is continuous. -/
theorem continuous_cylΦ_left (t : ℝ) : Continuous fun θ => cylΦ θ t :=
  continuous_cylΦ.comp (continuous_id.prodMk continuous_const)

/-- `Φ` is jointly smooth at `(θ, t)` unless `t = 1` and `θ` is a corner. -/
theorem contDiffAt_cylΦ {θ t : ℝ} (h : t ≠ 1 ∨ θ ∉ cornerSet) :
    ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => cylΦ p.1 p.2) (θ, t) := by
  obtain ⟨k, hk, hev⟩ := cylΦ_local θ
  have hev' : (fun q : ℝ × ℝ => cylΦ q.1 q.2) =ᶠ[𝓝 (θ, t)]
      fun q => (1 - q.2) * (q.1 - π / 2) + q.2 * (cylΨ₀ (q.1 - k * π) q.2 + k * π) :=
    ((continuous_fst.tendsto (θ, t)).eventually hev).mono fun q hq => hq q.2
  have hΨ := contDiffAt_cylΨ₀ (Ico_subset_Icc_self hk) (base_ne_of k h)
  have hc := ContDiffAt.comp (g := fun p : ℝ × ℝ => cylΨ₀ p.1 p.2)
    (f := fun q : ℝ × ℝ => (q.1 - k * π, q.2)) (θ, t) hΨ
    (by fun_prop : ContDiff ℝ ∞ fun q : ℝ × ℝ => (q.1 - k * π, q.2)).contDiffAt
  refine ContDiffAt.congr_of_eventuallyEq ?_ hev'
  exact ((contDiffAt_const.sub contDiffAt_snd).mul (contDiffAt_fst.sub contDiffAt_const)).add
    (contDiffAt_snd.mul (hc.add contDiffAt_const))

/-- For `t ∈ [0, 1]`, `∂θ Φ > 0` at `(θ, t)` unless `t = 1` and `θ` is a corner. -/
theorem hasDerivAt_cylΦ {θ t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (h : t ≠ 1 ∨ θ ∉ cornerSet) :
    ∃ d, 0 < d ∧ HasDerivAt (fun θ' => cylΦ θ' t) d θ := by
  obtain ⟨k, hk, hev⟩ := cylΦ_local θ
  obtain ⟨d, hd, hD⟩ := hasDerivAt_cylΨ₀ (Ico_subset_Icc_self hk) ht.2 (base_ne_of k h)
  have hD' : HasDerivAt
      (fun θ' => (1 - t) * (θ' - π / 2) + t * (cylΨ₀ (θ' - k * π) t + k * π))
      ((1 - t) * 1 + t * d) θ :=
    (((hasDerivAt_id' θ).sub_const _).const_mul _).add
      (((hD.comp_sub_const θ _).add_const _).const_mul t)
  refine ⟨_, ?_, hD'.congr_of_eventuallyEq (hev.mono fun θ' h' => h' t)⟩
  rcases eq_or_lt_of_le ht.1 with h0 | h0
  · rw [← h0]; norm_num
  · nlinarith [mul_lt_mul_of_pos_left hd h0, sq_nonneg (1 - t)]

/-- For `t ∈ [0, 1]`, `∂θ Φ > 0` at `(θ, t)` unless `t = 1` and `θ` is a corner. -/
theorem deriv_cylΦ_pos {θ t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (h : t ≠ 1 ∨ θ ∉ cornerSet) :
    0 < deriv (fun θ' => cylΦ θ' t) θ := by
  obtain ⟨d, hd, hD⟩ := hasDerivAt_cylΦ ht h
  rw [hD.deriv]
  exact hd

/-- For `t ∈ [0, 1]`, `Φ (·, t)` is strictly increasing. -/
theorem strictMono_cylΦ {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : StrictMono fun θ => cylΦ θ t := by
  rcases eq_or_lt_of_le ht.2 with h | h
  · subst h
    simp only [cylΦ_one]
    exact strictMono_ψK
  · exact strictMono_of_deriv_pos fun θ => deriv_cylΦ_pos ht (Or.inl h.ne)

/-- The `θ`-partial of the joint derivative is `∂θ Φ`. -/
theorem fderiv_cylΦ_apply {θ t : ℝ} (h : t ≠ 1 ∨ θ ∉ cornerSet) :
    fderiv ℝ (fun p : ℝ × ℝ => cylΦ p.1 p.2) (θ, t) (1, 0) =
      deriv (fun θ' => cylΦ θ' t) θ := by
  have hd := (contDiffAt_cylΦ h).differentiableAt (by norm_num)
  have hc := HasFDerivAt.comp_hasDerivAt (l := fun p : ℝ × ℝ => cylΦ p.1 p.2)
    (f := fun x : ℝ => (x, t)) θ hd.hasFDerivAt
    (HasDerivAt.prodMk (hasDerivAt_id' θ) (hasDerivAt_const θ t))
  exact hc.deriv.symm

end PantsTrace
