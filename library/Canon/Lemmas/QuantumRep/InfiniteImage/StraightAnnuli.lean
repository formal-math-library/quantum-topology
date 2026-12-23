/-
Annuli of the plane with a straight side, bands with straight cross-sections, and the
rescaling of the columns of the plane.
-/
import Canon.Lemmas.QuantumRep.InfiniteImage.BridgeBend
import Canon.Lemmas.QuantumRep.InfiniteImage.StarAnnuli
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Annuli with a straight side

The local relations of the skein module are applied to bands which cross a chart as straight
strips with straight cross-sections.  The annuli of the model on the standard surface are round.
This file prepares the passage from the one to the other in the plane.

* `Surface.StandardModel.bulge e r d` is the polar radius of a closed curve which is the circle
  of radius `r` away from the direction `e` of the real axis and the straight line at the
  distance `d` across that direction.
* `Surface.StandardModel.ringBand c r₁ r₂` is the band between two closed curves with the polar
  radii `r₁ < r₂` about `c` whose cross-sections are the radial segments, run through linearly.
* `Surface.StandardModel.colScale δ u` rescales the columns of the plane, in sheet coordinates:
  at the time `1` the column over `x` is multiplied by `δ x`.  For a column factor `δ`
  (`Surface.StandardModel.IsColFactor`) it is a diffeomorphism which keeps the region of the
  sheets between the holes `0` and `1`.
* `Surface.StandardModel.IsStraightSide g δ e r₁ r₂ d₁ d₂` collects the data of an annulus about
  the centre of the hole `0` (`e = 1`) or the hole `1` (`e = -1`) with a straight side across the
  bridge between the two holes, on whose columns `δ` is `2ρ` divided by the distance from the
  centre of the hole.  The rescaling of the columns then turns the radial cross-sections of its
  ring band into horizontal segments: the band runs up the strip with the parameters
  `(s, t) ↦ (distance (d₁ + d₂)/2 + t (d₂ - d₁)/2, height 2ρ e tan (2πs))`
  (`Surface.StandardModel.IsStraightSide.colScale_ringBand`), and over the bridge the rescaled
  annulus is exactly the strip
  (`Surface.StandardModel.IsStraightSide.exists_colScale_ringBand_eq`,
  `Surface.StandardModel.IsStraightSide.mem_strip_of_colScale_ringBand`).
-/

open Set Function QuantumRep.InfiniteImage
open scoped Manifold ContDiff

noncomputable section

namespace Surface.StandardModel

open Skein Skein.PlanarAnnuli Skein.CircleBand

variable {g n : ℕ}

/-! ### The unit circle in coordinates -/

/-- The first coordinate of the point at the distance `ρ` from the point `c` of the real axis in
the direction of the angle `s`. -/
theorem re_add_mul_curve (c ρ s : ℝ) :
    ((c : ℂ) + (ρ : ℂ) * curve s).re = c + ρ * Real.cos (2 * Real.pi * s) := by
  simp [re_curve]

/-- The second coordinate of the point at the distance `ρ` from the point `c` of the real axis
in the direction of the angle `s`. -/
theorem im_add_mul_curve (c ρ s : ℝ) :
    ((c : ℂ) + (ρ : ℂ) * curve s).im = ρ * Real.sin (2 * Real.pi * s) := by
  simp [im_curve]

/-! ### Radii with a straight side -/

/-- The switch of the bulge, a smooth function of the cosine `c` of the angle to a fixed
direction: `0` for `c ≤ 7/10` and `1` for `c ≥ 4/5`. -/
def bulgeSwitch (c : ℝ) : ℝ :=
  Real.smoothTransition (10 * c - 7)

/-- The polar radius of a closed curve round the origin with a straight side: the circle of
radius `r` away from the direction `e` of the real axis (`e = 1` or `e = -1`), and the straight
line at the distance `d` from the origin, orthogonal to that direction, where the cosine of the
angle to it is at least `4/5`.  The angle `s` is counted in full turns. -/
def bulge (e r d s : ℝ) : ℝ :=
  (1 - bulgeSwitch (e * Real.cos (2 * Real.pi * s))) * r +
    bulgeSwitch (e * Real.cos (2 * Real.pi * s)) /
      (1 - bulgeSwitch (e * Real.cos (2 * Real.pi * s)) +
        bulgeSwitch (e * Real.cos (2 * Real.pi * s)) * (e * Real.cos (2 * Real.pi * s))) * d

/-- The switch has values in `[0, 1]`. -/
theorem bulgeSwitch_mem (c : ℝ) : 0 ≤ bulgeSwitch c ∧ bulgeSwitch c ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

/-- The switch vanishes for `c ≤ 7/10`. -/
theorem bulgeSwitch_of_le {c : ℝ} (h : c ≤ 7 / 10) : bulgeSwitch c = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

/-- The switch is `1` for `c ≥ 4/5`. -/
theorem bulgeSwitch_of_ge {c : ℝ} (h : 4 / 5 ≤ c) : bulgeSwitch c = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

/-- The denominator in the bulge is at least `7/10`. -/
theorem bulge_den_ge (c : ℝ) : 7 / 10 ≤ 1 - bulgeSwitch c + bulgeSwitch c * c := by
  obtain ⟨h0, h1⟩ := bulgeSwitch_mem c
  rcases le_or_gt c (7 / 10) with h | h
  · rw [bulgeSwitch_of_le h]
    norm_num
  · nlinarith

/-- The denominator in the bulge is at most `1` when `c ≤ 1`. -/
theorem bulge_den_le {c : ℝ} (hc : c ≤ 1) : 1 - bulgeSwitch c + bulgeSwitch c * c ≤ 1 := by
  obtain ⟨h0, h1⟩ := bulgeSwitch_mem c
  nlinarith

/-- The bulge is smooth. -/
theorem contDiff_bulge (e r d : ℝ) : ContDiff ℝ ∞ (bulge e r d) := by
  have hc : ContDiff ℝ ∞ fun s : ℝ => e * Real.cos (2 * Real.pi * s) :=
    contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))
  have hψ : ContDiff ℝ ∞ fun s : ℝ => bulgeSwitch (e * Real.cos (2 * Real.pi * s)) :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul hc).sub contDiff_const)
  unfold bulge
  refine ((contDiff_const.sub hψ).mul contDiff_const).add
    ((hψ.div ((contDiff_const.sub hψ).add (hψ.mul hc)) fun s => ?_).mul contDiff_const)
  have := bulge_den_ge (e * Real.cos (2 * Real.pi * s))
  exact ne_of_gt (by linarith)

/-- The bulge is a function of the angle. -/
theorem bulge_add_one (e r d s : ℝ) : bulge e r d (s + 1) = bulge e r d s := by
  have h : Real.cos (2 * Real.pi * (s + 1)) = Real.cos (2 * Real.pi * s) := by
    rw [mul_add, mul_one, Real.cos_add_two_pi]
  unfold bulge
  rw [h]

/-- Away from the direction `e` the bulge is the circle of radius `r`. -/
theorem bulge_of_le {e r d s : ℝ} (h : e * Real.cos (2 * Real.pi * s) ≤ 7 / 10) :
    bulge e r d s = r := by
  unfold bulge
  rw [bulgeSwitch_of_le h]
  ring

/-- Near the direction `e` the bulge is the straight line at the distance `d`. -/
theorem bulge_of_ge {e r d s : ℝ} (h : 4 / 5 ≤ e * Real.cos (2 * Real.pi * s)) :
    bulge e r d s = d / (e * Real.cos (2 * Real.pi * s)) := by
  unfold bulge
  rw [bulgeSwitch_of_ge h]
  ring

/-- The bulge increases strictly with the radius and the distance. -/
theorem bulge_lt_bulge {e r d r' d' : ℝ} (hr : r < r') (hd : d < d') (s : ℝ) :
    bulge e r d s < bulge e r' d' s := by
  obtain ⟨h0, h1⟩ := bulgeSwitch_mem (e * Real.cos (2 * Real.pi * s))
  have hq := bulge_den_ge (e * Real.cos (2 * Real.pi * s))
  unfold bulge
  set ψ := bulgeSwitch (e * Real.cos (2 * Real.pi * s))
  set q := 1 - ψ + ψ * (e * Real.cos (2 * Real.pi * s))
  have hB : 0 ≤ ψ / q := div_nonneg h0 (by linarith)
  rcases eq_or_lt_of_le h1 with h | h
  · have hB' : 0 < ψ / q := div_pos (by rw [h]; norm_num) (by linarith)
    nlinarith
  · nlinarith

/-- The bulge is at least the radius of the circle, if the straight side is not nearer. -/
theorem le_bulge {e r d : ℝ} (he : |e| = 1) (hr : 0 ≤ r) (hd : r ≤ d) (s : ℝ) :
    r ≤ bulge e r d s := by
  have hc : e * Real.cos (2 * Real.pi * s) ≤ 1 := by
    have h := abs_mul e (Real.cos (2 * Real.pi * s))
    rw [he, one_mul] at h
    exact (le_abs_self _).trans (h.le.trans (Real.abs_cos_le_one _))
  obtain ⟨h0, h1⟩ := bulgeSwitch_mem (e * Real.cos (2 * Real.pi * s))
  have hq := bulge_den_ge (e * Real.cos (2 * Real.pi * s))
  have hq1 := bulge_den_le hc
  unfold bulge
  set ψ := bulgeSwitch (e * Real.cos (2 * Real.pi * s))
  set q := 1 - ψ + ψ * (e * Real.cos (2 * Real.pi * s))
  have hB : ψ ≤ ψ / q := by
    rw [le_div_iff₀ (by linarith)]
    nlinarith
  nlinarith

/-- The bulge is at most `10/7` times the distance of the straight side. -/
theorem bulge_le {e r d : ℝ} (hr : 0 ≤ r) (hd : r ≤ d) (s : ℝ) :
    bulge e r d s ≤ 10 / 7 * d := by
  obtain ⟨h0, h1⟩ := bulgeSwitch_mem (e * Real.cos (2 * Real.pi * s))
  have hq := bulge_den_ge (e * Real.cos (2 * Real.pi * s))
  unfold bulge
  set ψ := bulgeSwitch (e * Real.cos (2 * Real.pi * s))
  set q := 1 - ψ + ψ * (e * Real.cos (2 * Real.pi * s))
  have hB : ψ / q ≤ 10 / 7 * ψ := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have hB0 : 0 ≤ ψ / q := div_nonneg h0 (by linarith)
  nlinarith

/-- A point of the curve is at most as far in the direction `e` as the straight side. -/
theorem bulge_mul_le {e r d : ℝ} (he : |e| = 1) (hr : 0 ≤ r) (hd : r ≤ d) (s : ℝ) :
    bulge e r d s * (e * Real.cos (2 * Real.pi * s)) ≤ d := by
  have hc : e * Real.cos (2 * Real.pi * s) ≤ 1 := by
    have h := abs_mul e (Real.cos (2 * Real.pi * s))
    rw [he, one_mul] at h
    exact (le_abs_self _).trans (h.le.trans (Real.abs_cos_le_one _))
  rcases le_or_gt (e * Real.cos (2 * Real.pi * s)) (7 / 10) with h | h
  · rw [bulge_of_le h]
    nlinarith
  · obtain ⟨h0, h1⟩ := bulgeSwitch_mem (e * Real.cos (2 * Real.pi * s))
    have hq := bulge_den_ge (e * Real.cos (2 * Real.pi * s))
    unfold bulge
    set c := e * Real.cos (2 * Real.pi * s)
    set ψ := bulgeSwitch c
    set q := 1 - ψ + ψ * c with hqdef
    have hB : ψ / q * c ≤ ψ := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
      nlinarith [mul_nonneg (mul_nonneg h0 (sub_nonneg.2 h1)) (sub_nonneg.2 hc)]
    have hd0 : 0 ≤ d := hr.trans hd
    have h3 : (1 - ψ) * r * c ≤ (1 - ψ) * d := by
      have : r * c ≤ d := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left this (sub_nonneg.2 h1)]
    have h4 : ψ / q * c * d ≤ ψ * d := mul_le_mul_of_nonneg_right hB hd0
    nlinarith

/-! ### Bands with straight cross-sections -/

/-- A smooth function equal to `t` for `|t| ≤ 6/5`, with values in `[-8/5, 8/5]`. -/
def ringClamp (t : ℝ) : ℝ :=
  4 / 5 * StripSurgery.clamp (5 / 4 * t)

/-- The clamp is smooth. -/
theorem contDiff_ringClamp : ContDiff ℝ ∞ ringClamp :=
  contDiff_const.mul (StripSurgery.contDiff_clamp.comp (contDiff_const.mul contDiff_id))

/-- The clamp is the identity on `[-6/5, 6/5]`. -/
theorem ringClamp_of_abs_le {t : ℝ} (h : |t| ≤ 6 / 5) : ringClamp t = t := by
  unfold ringClamp
  rw [StripSurgery.clamp_of_abs_le]
  · ring
  · rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 5 / 4)]
    linarith

/-- The clamp has values in `[-8/5, 8/5]`. -/
theorem abs_ringClamp_le (t : ℝ) : |ringClamp t| ≤ 8 / 5 := by
  unfold ringClamp
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4 / 5)]
  linarith [StripSurgery.abs_clamp_le (5 / 4 * t)]

/-- The radius of the ring band between the curves with the polar radii `r₁ < r₂`: on the strip
`|t| ≤ 1` it runs linearly in the second variable `t` from `r₁ s` at `t = -1` to `r₂ s` at
`t = 1`, and it stays near the strip for all `t`. -/
def ringRadius (r₁ r₂ : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  (r₁ p.1 + r₂ p.1) / 2 + ringClamp p.2 * ((r₂ p.1 - r₁ p.1) / 2)

/-- The *ring band* about `c` between the closed curves with the polar radii `r₁ < r₂`: the
band in polar coordinates whose cross-sections are the radial segments, run through linearly. -/
def ringBand (c : ℂ) (r₁ r₂ : ℝ → ℝ) : ℝ × ℝ → ℂ :=
  polarBand c (ringRadius r₁ r₂)

variable {r₁ r₂ : ℝ → ℝ}

/-- The radius of a ring band is smooth. -/
theorem contDiff_ringRadius (h₁ : ContDiff ℝ ∞ r₁) (h₂ : ContDiff ℝ ∞ r₂) :
    ContDiff ℝ ∞ (ringRadius r₁ r₂) := by
  have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ => r₁ p.1 := h₁.comp contDiff_fst
  have h2 : ContDiff ℝ ∞ fun p : ℝ × ℝ => r₂ p.1 := h₂.comp contDiff_fst
  have h3 : ContDiff ℝ ∞ fun p : ℝ × ℝ => ringClamp p.2 := contDiff_ringClamp.comp contDiff_snd
  exact ((h1.add h2).div_const 2).add (h3.mul ((h2.sub h1).div_const 2))

/-- A ring band is smooth. -/
theorem contDiff_ringBand (c : ℂ) (h₁ : ContDiff ℝ ∞ r₁) (h₂ : ContDiff ℝ ∞ r₂) :
    ContDiff ℝ ∞ (ringBand c r₁ r₂) :=
  contDiff_polarBand c (contDiff_ringRadius h₁ h₂)

/-- On the strip the radius of a ring band is linear in the second variable. -/
theorem ringRadius_of_abs_le (r₁ r₂ : ℝ → ℝ) (s : ℝ) {t : ℝ} (ht : |t| ≤ 1) :
    ringRadius r₁ r₂ (s, t) = (r₁ s + r₂ s) / 2 + t * ((r₂ s - r₁ s) / 2) := by
  unfold ringRadius
  rw [ringClamp_of_abs_le (ht.trans (by norm_num))]

/-- All radii of a ring band are near the radii of the two curves. -/
theorem ringRadius_mem {s : ℝ} (h : r₁ s ≤ r₂ s) (t : ℝ) :
    r₁ s - 3 / 10 * (r₂ s - r₁ s) ≤ ringRadius r₁ r₂ (s, t) ∧
      ringRadius r₁ r₂ (s, t) ≤ r₂ s + 3 / 10 * (r₂ s - r₁ s) := by
  obtain ⟨h1, h2⟩ := abs_le.1 (abs_ringClamp_le t)
  unfold ringRadius
  constructor <;> nlinarith

/-- On the strip the radii of a ring band lie between the radii of the two curves. -/
theorem ringRadius_mem_Icc {s : ℝ} (h : r₁ s ≤ r₂ s) {t : ℝ} (ht : |t| ≤ 1) :
    r₁ s ≤ ringRadius r₁ r₂ (s, t) ∧ ringRadius r₁ r₂ (s, t) ≤ r₂ s := by
  obtain ⟨h1, h2⟩ := abs_le.1 ht
  rw [ringRadius_of_abs_le r₁ r₂ s ht]
  constructor <;> nlinarith

/-- The value of a ring band, in polar coordinates. -/
theorem ringBand_apply (c : ℂ) (r₁ r₂ : ℝ → ℝ) (p : ℝ × ℝ) :
    ringBand c r₁ r₂ p = c + (ringRadius r₁ r₂ p : ℂ) * curve p.1 :=
  rfl

/-- The derivative of the radius of a ring band across the strip. -/
theorem fderiv_ringRadius_apply (h₁ : ContDiff ℝ ∞ r₁) (h₂ : ContDiff ℝ ∞ r₂) (s : ℝ) {t : ℝ}
    (ht : |t| ≤ 1) : fderiv ℝ (ringRadius r₁ r₂) (s, t) (0, 1) = (r₂ s - r₁ s) / 2 := by
  have hD : HasFDerivAt (ringRadius r₁ r₂) (fderiv ℝ (ringRadius r₁ r₂) (s, t)) (s, t) :=
    ((contDiff_ringRadius h₁ h₂).differentiable (by simp)).differentiableAt.hasFDerivAt
  have e0 : HasDerivAt (fun t : ℝ => ((s, t) : ℝ × ℝ)) ((0 : ℝ), (1 : ℝ)) t :=
    HasDerivAt.prodMk (hasDerivAt_const t s) (hasDerivAt_id t)
  have e1 : HasDerivAt (ringRadius r₁ r₂ ∘ fun t : ℝ => ((s, t) : ℝ × ℝ))
      (fderiv ℝ (ringRadius r₁ r₂) (s, t) (0, 1)) t :=
    HasFDerivAt.comp_hasDerivAt t hD e0
  have e2 : HasDerivAt (fun t : ℝ => (r₁ s + r₂ s) / 2 + t * ((r₂ s - r₁ s) / 2))
      ((r₂ s - r₁ s) / 2) t := by
    simpa using ((hasDerivAt_id t).mul_const ((r₂ s - r₁ s) / 2)).const_add ((r₁ s + r₂ s) / 2)
  have e3 : (ringRadius r₁ r₂ ∘ fun t : ℝ => ((s, t) : ℝ × ℝ)) =ᶠ[nhds t]
      fun t : ℝ => (r₁ s + r₂ s) / 2 + t * ((r₂ s - r₁ s) / 2) := by
    have hopen : IsOpen {t' : ℝ | |t'| < 6 / 5} := isOpen_lt continuous_abs continuous_const
    filter_upwards [hopen.mem_nhds (show |t| < 6 / 5 by linarith)] with t' ht'
    show ringRadius r₁ r₂ (s, t') = _
    unfold ringRadius
    rw [ringClamp_of_abs_le (le_of_lt ht')]
  exact e1.unique (e2.congr_of_eventuallyEq e3)

/-- **A ring band is a band.**  The ring band about `c` between two closed curves with smooth
polar radii `0 < r₁ < r₂` is a family of bands of the plane. -/
theorem isBandFamily_ringBand (c : ℂ) (h₁ : ContDiff ℝ ∞ r₁) (h₂ : ContDiff ℝ ∞ r₂)
    (hp₁ : ∀ s, r₁ (s + 1) = r₁ s) (hp₂ : ∀ s, r₂ (s + 1) = r₂ s) (hpos : ∀ s, 0 < r₁ s)
    (hlt : ∀ s, r₁ s < r₂ s) :
    IsBandFamily 𝓘(ℝ, ℂ) fun _ : Fin 1 => ringBand c r₁ r₂ := by
  refine isBandFamily_polarBand (c := fun _ : Fin 1 => c) (F := fun _ => ringRadius r₁ r₂)
    (fun _ => contDiff_ringRadius h₁ h₂) (fun _ s t => ?_) (fun _ s t ht => ?_)
    (fun _ s t ht => ?_) (fun _ s t t' ht ht' h => ?_)
    (fun i j _ _ _ _ _ _ _ => Subsingleton.elim i j)
  · unfold ringRadius
    rw [hp₁, hp₂]
  · exact (hpos s).trans_le (ringRadius_mem_Icc (hlt s).le ht).1
  · rw [fderiv_ringRadius_apply h₁ h₂ s ht]
    have := hlt s
    exact ne_of_gt (by linarith)
  · rw [ringRadius_of_abs_le r₁ r₂ s ht, ringRadius_of_abs_le r₁ r₂ s ht'] at h
    have h3 : 0 < (r₂ s - r₁ s) / 2 := by linarith [hlt s]
    have h4 : (t - t') * ((r₂ s - r₁ s) / 2) = 0 := by linarith
    have h5 := (mul_eq_zero.1 h4).resolve_right h3.ne'
    linarith

/-- The set swept out by ring bands is the union of the star-shaped annuli between the
curves. -/
theorem bandSet_ringBand {c : Fin n → ℂ} {R₁ R₂ : Fin n → ℝ → ℝ} (hlt : ∀ i s, R₁ i s < R₂ i s) :
    bandSet (fun i => ringBand (c i) (R₁ i) (R₂ i)) = ⋃ i, starAnnulus (c i) (R₁ i) (R₂ i) := by
  ext w
  simp only [mem_iUnion]
  constructor
  · rintro ⟨i, s, t, ht, rfl⟩
    obtain ⟨h1, h2⟩ := ringRadius_mem_Icc (hlt i s).le ht
    exact ⟨i, s, _, h1, h2, rfl⟩
  · rintro ⟨i, s, ρ, h1, h2, rfl⟩
    have h3 : 0 < R₂ i s - R₁ i s := sub_pos.2 (hlt i s)
    have ht : |(2 * ρ - R₁ i s - R₂ i s) / (R₂ i s - R₁ i s)| ≤ 1 := by
      rw [abs_le, le_div_iff₀ h3, div_le_iff₀ h3]
      constructor <;> linarith
    refine ⟨i, s, (2 * ρ - R₁ i s - R₂ i s) / (R₂ i s - R₁ i s), ht, ?_⟩
    show ringBand (c i) (R₁ i) (R₂ i) (s, _) = _
    rw [ringBand_apply, ringRadius_of_abs_le _ _ s ht]
    congr 3
    field_simp
    ring

/-! ### Rescaling the columns of the plane -/

/-- The profile is positive on the columns of the plane between the holes `0` and `1`, up to
the height `5 ρ`. -/
theorem profile_pos_of_abs_sub_neckCentre_lt (hg : 2 ≤ g) {x y : ℝ}
    (hx : |x - neckCentre g| < 2 * holeRadius g) (hy : |y| ≤ 5 * holeRadius g) :
    0 < profile g x y := by
  have hg0 : (0 : ℝ) < g := by exact_mod_cast (by omega : 0 < g)
  have hg2 : (2 : ℝ) ≤ g := by exact_mod_cast hg
  unfold neckCentre holeRadius at *
  set ρ : ℝ := 1 / (3 * (g : ℝ)) with hρdef
  have hρ : 0 < ρ := by positivity
  have h6ρ : 2 / (g : ℝ) = 6 * ρ := by rw [hρdef]; field_simp; norm_num
  have hρg : ρ * g = 1 / 3 := by rw [hρdef]; field_simp
  have hρ6 : ρ ≤ 1 / 6 := by nlinarith
  rw [h6ρ] at hx
  obtain ⟨hx1, hx2⟩ := abs_lt.1 hx
  obtain ⟨hy1, hy2⟩ := abs_le.1 hy
  rw [profile_eq]
  refine mul_pos ?_ (Finset.prod_pos fun j _ => ?_)
  · nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 5 * ρ - y) (by linarith : (0 : ℝ) ≤ 5 * ρ + y),
      mul_pos (by linarith : (0 : ℝ) < x + 1 - 4 * ρ) (by linarith : (0 : ℝ) < 1 - 4 * ρ - x)]
  · have hj : (2 * ((j : ℕ) : ℝ) + 1) / g = (6 * ((j : ℕ) : ℝ) + 3) * ρ := by
      rw [hρdef]
      field_simp
      ring
    unfold hole
    rw [hj]
    rcases Nat.eq_zero_or_pos (j : ℕ) with h0 | h1
    · rw [h0]
      simp only [Nat.cast_zero, mul_zero, zero_add]
      nlinarith [sq_nonneg y, mul_pos (by linarith : (0 : ℝ) < x - (-1 + 3 * ρ) - ρ)
        (by linarith : (0 : ℝ) < x - (-1 + 3 * ρ) + ρ)]
    · have hj1 : (1 : ℝ) ≤ ((j : ℕ) : ℝ) := by exact_mod_cast h1
      have hj2 : 9 * ρ ≤ (6 * ((j : ℕ) : ℝ) + 3) * ρ := by nlinarith
      nlinarith [sq_nonneg y,
        mul_pos (by linarith : (0 : ℝ) < -1 + (6 * ((j : ℕ) : ℝ) + 3) * ρ - x - ρ)
          (by linarith : (0 : ℝ) < -1 + (6 * ((j : ℕ) : ℝ) + 3) * ρ - x + ρ)]

/-- A *column factor* of the standard surface of genus `g`: a smooth function of the first
coordinate of the plane with values in `[1/2, 1]`, equal to `1` away from the columns between
the holes `0` and `1`.  The columns of the plane are rescaled by it. -/
structure IsColFactor (g : ℕ) (δ : ℝ → ℝ) : Prop where
  /-- The factor is smooth. -/
  contDiff : ContDiff ℝ ∞ δ
  /-- The factor is at least `1/2`. -/
  half_le : ∀ x, 1 / 2 ≤ δ x
  /-- The factor is at most `1`. -/
  le_one : ∀ x, δ x ≤ 1
  /-- The factor is `1` at the distance at least `ρ` from the column half-way between the holes
  `0` and `1`. -/
  eq_one : ∀ x, holeRadius g ≤ |x - neckCentre g| → δ x = 1

/-- The factor by which the column over `x` is rescaled at the time `u`: `1` at the time `0`
and `δ x` at the time `1`. -/
def colRate (δ : ℝ → ℝ) (u x : ℝ) : ℝ :=
  1 - Real.smoothTransition u * (1 - δ x)

/-- The rescaling of the columns of the plane at the time `u`, in sheet coordinates: the point
at the height `y` over `x` goes to the height `y · colRate δ u x`, at the same level. -/
def colScale (δ : ℝ → ℝ) (u : ℝ) (p : ℂ × ℝ) : ℂ × ℝ :=
  (⟨p.1.re, p.1.im * colRate δ u p.1.re⟩, p.2)

/-- The inverse of the rescaling of the columns. -/
def colScaleSymm (δ : ℝ → ℝ) (u : ℝ) (p : ℂ × ℝ) : ℂ × ℝ :=
  (⟨p.1.re, p.1.im / colRate δ u p.1.re⟩, p.2)

variable {δ : ℝ → ℝ}

/-- The rate of a column factor lies in `[1/2, 1]`. -/
theorem IsColFactor.colRate_mem (hδ : IsColFactor g δ) (u x : ℝ) :
    1 / 2 ≤ colRate δ u x ∧ colRate δ u x ≤ 1 := by
  have h0 := Real.smoothTransition.nonneg u
  have h1 := Real.smoothTransition.le_one u
  have h2 := hδ.half_le x
  have h3 := hδ.le_one x
  unfold colRate
  constructor <;> nlinarith

/-- At the time `0` the rate is `1`. -/
theorem colRate_zero (δ : ℝ → ℝ) (x : ℝ) : colRate δ 0 x = 1 := by
  unfold colRate
  rw [Real.smoothTransition.zero]
  ring

/-- At the time `1` the rate is the column factor. -/
theorem colRate_one (δ : ℝ → ℝ) (x : ℝ) : colRate δ 1 x = δ x := by
  unfold colRate
  rw [Real.smoothTransition.one]
  ring

/-- The rate is `1` where the column factor is. -/
theorem colRate_of_eq_one {x : ℝ} (h : δ x = 1) (u : ℝ) : colRate δ u x = 1 := by
  unfold colRate
  rw [h]
  ring

/-- The rate is smooth in the time and the column. -/
theorem IsColFactor.contDiff_colRate (hδ : IsColFactor g δ) :
    ContDiff ℝ ∞ fun q : ℝ × ℝ => colRate δ q.1 q.2 := by
  unfold colRate
  exact contDiff_const.sub ((Real.smoothTransition.contDiff.comp contDiff_fst).mul
    (contDiff_const.sub (hδ.contDiff.comp contDiff_snd)))

/-- The rescaling of the columns keeps the first coordinate of the plane. -/
theorem colScale_fst_re (δ : ℝ → ℝ) (u : ℝ) (p : ℂ × ℝ) : (colScale δ u p).1.re = p.1.re :=
  rfl

/-- At the time `0` the columns are not rescaled. -/
theorem colScale_zero (δ : ℝ → ℝ) (p : ℂ × ℝ) : colScale δ 0 p = p := by
  refine Prod.ext (Complex.ext rfl ?_) rfl
  show p.1.im * colRate δ 0 p.1.re = p.1.im
  rw [colRate_zero, mul_one]

/-- The rescaling of the columns is smooth in the time and the point. -/
theorem IsColFactor.contDiff_colScale (hδ : IsColFactor g δ) :
    ContDiff ℝ ∞ fun q : ℝ × ℂ × ℝ => colScale δ q.1 q.2 := by
  have hre : ContDiff ℝ ∞ fun q : ℝ × ℂ × ℝ => q.2.1.re :=
    Complex.reCLM.contDiff.comp (contDiff_fst.comp contDiff_snd)
  have him : ContDiff ℝ ∞ fun q : ℝ × ℂ × ℝ => q.2.1.im :=
    Complex.imCLM.contDiff.comp (contDiff_fst.comp contDiff_snd)
  have hrate : ContDiff ℝ ∞ fun q : ℝ × ℂ × ℝ => colRate δ q.1 q.2.1.re :=
    hδ.contDiff_colRate.comp (contDiff_fst.prodMk hre)
  have h : (fun q : ℝ × ℂ × ℝ => colScale δ q.1 q.2) = fun q : ℝ × ℂ × ℝ =>
      (Complex.equivRealProdCLM.symm (q.2.1.re, q.2.1.im * colRate δ q.1 q.2.1.re), q.2.2) := by
    funext q
    exact Prod.ext (Complex.ext rfl rfl) rfl
  rw [h]
  exact (Complex.equivRealProdCLM.symm.contDiff.comp (hre.prodMk (him.mul hrate))).prodMk
    (contDiff_snd.comp contDiff_snd)

/-- The inverse of the rescaling of the columns is smooth in the time and the point. -/
theorem IsColFactor.contDiff_colScaleSymm (hδ : IsColFactor g δ) :
    ContDiff ℝ ∞ fun q : ℝ × ℂ × ℝ => colScaleSymm δ q.1 q.2 := by
  have hre : ContDiff ℝ ∞ fun q : ℝ × ℂ × ℝ => q.2.1.re :=
    Complex.reCLM.contDiff.comp (contDiff_fst.comp contDiff_snd)
  have him : ContDiff ℝ ∞ fun q : ℝ × ℂ × ℝ => q.2.1.im :=
    Complex.imCLM.contDiff.comp (contDiff_fst.comp contDiff_snd)
  have hrate : ContDiff ℝ ∞ fun q : ℝ × ℂ × ℝ => colRate δ q.1 q.2.1.re :=
    hδ.contDiff_colRate.comp (contDiff_fst.prodMk hre)
  have h : (fun q : ℝ × ℂ × ℝ => colScaleSymm δ q.1 q.2) = fun q : ℝ × ℂ × ℝ =>
      (Complex.equivRealProdCLM.symm (q.2.1.re, q.2.1.im / colRate δ q.1 q.2.1.re), q.2.2) := by
    funext q
    exact Prod.ext (Complex.ext rfl rfl) rfl
  rw [h]
  refine (Complex.equivRealProdCLM.symm.contDiff.comp
    (hre.prodMk (him.div hrate fun q => ?_))).prodMk (contDiff_snd.comp contDiff_snd)
  have := (hδ.colRate_mem q.1 q.2.1.re).1
  exact ne_of_gt (by linarith)

/-- The rescaling of the columns is undone by its inverse. -/
theorem IsColFactor.colScaleSymm_colScale (hδ : IsColFactor g δ) (u : ℝ) (p : ℂ × ℝ) :
    colScaleSymm δ u (colScale δ u p) = p := by
  have h := (hδ.colRate_mem u p.1.re).1
  refine Prod.ext (Complex.ext rfl ?_) rfl
  show p.1.im * colRate δ u p.1.re / colRate δ u p.1.re = p.1.im
  rw [mul_div_assoc, div_self (ne_of_gt (by linarith)), mul_one]

/-- The rescaling of the columns is injective. -/
theorem IsColFactor.injective_colScale (hδ : IsColFactor g δ) (u : ℝ) :
    Injective (colScale δ u) :=
  LeftInverse.injective (hδ.colScaleSymm_colScale u)

/-- The rescaling of the columns carries a family of bands of the space of sheet coordinates
to a family of bands. -/
theorem IsColFactor.isBandFamily_colScale (hδ : IsColFactor g δ) {b : Fin n → ℝ × ℝ → ℂ × ℝ}
    (hb : IsBandFamily 𝓘(ℝ, ℂ × ℝ) b) (u : ℝ) :
    IsBandFamily 𝓘(ℝ, ℂ × ℝ) fun i p => colScale δ u (b i p) := by
  have hsm : ContDiff ℝ ∞ (colScale δ u) :=
    hδ.contDiff_colScale.comp (contDiff_const.prodMk contDiff_id)
  have hsm' : ContDiff ℝ ∞ (colScaleSymm δ u) :=
    hδ.contDiff_colScaleSymm.comp (contDiff_const.prodMk contDiff_id)
  refine hb.comp_of_injOn hsm.contMDiff (hδ.injective_colScale u).injOn (fun x _ => ?_)
    fun _ _ => BoundarylessManifold.isInteriorPoint
  exact injective_mfderiv_of_leftInverse (hsm.contMDiff.mdifferentiableAt (by simp))
    (hsm'.contMDiff.mdifferentiableAt (by simp)) (hδ.colScaleSymm_colScale u)

/-- The rescaling of the columns keeps the points of the region of sheet coordinates up to the
height `5 ρ` in that region. -/
theorem IsColFactor.colScale_mem_sheetDomain (hδ : IsColFactor g δ) (hg : 2 ≤ g) (u : ℝ)
    {p : ℂ × ℝ} (hp : p ∈ sheetDomain g) (hy : |p.1.im| ≤ 5 * holeRadius g) :
    colScale δ u p ∈ sheetDomain g := by
  have hρ := holeRadius_pos (by omega : 0 < g)
  rw [mem_sheetDomain]
  show 0 < profile g p.1.re (p.1.im * colRate δ u p.1.re)
  rcases le_or_gt (holeRadius g) |p.1.re - neckCentre g| with h | h
  · rw [colRate_of_eq_one (hδ.eq_one _ h), mul_one]
    exact mem_sheetDomain.1 hp
  · obtain ⟨h1, h2⟩ := hδ.colRate_mem u p.1.re
    refine profile_pos_of_abs_sub_neckCentre_lt hg (by linarith) ?_
    rw [abs_mul, abs_of_pos (by linarith : 0 < colRate δ u p.1.re)]
    nlinarith [abs_nonneg p.1.im]

/-! ### Annuli with a straight side between the holes -/

/-- The centre of the hole on the side `e` of the point half-way between the holes `0` and `1`:
the centre of the hole `0` for `e = 1` and of the hole `1` for `e = -1`.  The direction `e` of
the real axis points from it to the bridge between the two holes. -/
def sideCentre (g : ℕ) (e : ℝ) : ℝ :=
  neckCentre g - 3 * holeRadius g * e

/-- The centre on the side `1` is the centre of the hole `0`. -/
theorem sideCentre_one (hg : 0 < g) : sideCentre g 1 = holeCentre g 0 := by
  rw [sideCentre, holeCentre_zero hg, mul_one]

/-- The centre on the side `-1` is the centre of the hole `1`. -/
theorem sideCentre_neg_one (hg : 0 < g) : sideCentre g (-1) = holeCentre g 1 := by
  rw [sideCentre, holeCentre_one hg]
  ring

/-- The data of an annulus with a straight side: the annulus about the centre of the hole on
the side `e` between the curves `bulge e r₁ d₁` and `bulge e r₂ d₂`.  Away from the bridge it
is the round annulus with the radii `r₁ < r₂`, and across the bridge it is the straight strip
of the points at the distances `d₁` to `d₂` from the centre of the hole, measured along the real
axis; on the columns of this strip the column factor `δ` is `2 ρ` divided by that distance. -/
structure IsStraightSide (g : ℕ) (δ : ℝ → ℝ) (e r₁ r₂ d₁ d₂ : ℝ) : Prop where
  /-- The side is `1` or `-1`. -/
  abs_side : |e| = 1
  /-- The inner radius is at least `6/5` of the radius of the hole. -/
  le_inner : 6 / 5 * holeRadius g ≤ r₁
  /-- The inner radius is less than the outer radius. -/
  inner_lt : r₁ < r₂
  /-- The outer radius is at most the distance of the strip. -/
  outer_le : r₂ ≤ d₁
  /-- The strip has a positive width. -/
  near_lt : d₁ < d₂
  /-- The strip is at least `12/5` of the radius of the hole from the centre. -/
  le_near : 12 / 5 * holeRadius g ≤ d₁
  /-- The strip is at most `18/5` of the radius of the hole from the centre. -/
  far_le : d₂ ≤ 18 / 5 * holeRadius g
  /-- On the columns of the strip the column factor is `2 ρ` divided by the distance. -/
  factor_eq : ∀ x, d₁ ≤ e * (x - sideCentre g e) → e * (x - sideCentre g e) ≤ d₂ →
    δ x = 2 * holeRadius g / (e * (x - sideCentre g e))

namespace IsStraightSide

variable {δ : ℝ → ℝ} {e r₁ r₂ d₁ d₂ : ℝ}

/-- The square of the side is `1`. -/
theorem side_mul_self (h : IsStraightSide g δ e r₁ r₂ d₁ d₂) : e * e = 1 := by
  rw [← abs_mul_abs_self, h.abs_side, one_mul]

/-- **The straight side in band coordinates.**  Where the cosine of the angle to the direction
of the bridge is at least `4/5`, the ring band of an annulus with a straight side, with its
columns rescaled, runs up the strip: its point with the parameters `(s, t)` lies at the
distance `(d₁ + d₂)/2 + t (d₂ - d₁)/2` from the centre of the hole, at the height
`2 ρ e tan (2πs)`. -/
theorem colScale_ringBand (h : IsStraightSide g δ e r₁ r₂ d₁ d₂) (hg : 0 < g) {s t : ℝ}
    (hs : 4 / 5 ≤ e * Real.cos (2 * Real.pi * s)) (ht : |t| ≤ 1) (ℓ : ℝ) :
    colScale δ 1 (ringBand (sideCentre g e : ℂ) (bulge e r₁ d₁) (bulge e r₂ d₂) (s, t), ℓ) =
      (⟨sideCentre g e + e * ((d₁ + d₂) / 2 + t * ((d₂ - d₁) / 2)),
        2 * holeRadius g * e * Real.tan (2 * Real.pi * s)⟩, ℓ) := by
  have hρ := holeRadius_pos hg
  have hee := h.side_mul_self
  obtain ⟨ht1, ht2⟩ := abs_le.1 ht
  set C := e * Real.cos (2 * Real.pi * s) with hC
  set D := (d₁ + d₂) / 2 + t * ((d₂ - d₁) / 2) with hD
  have hC0 : 0 < C := by linarith
  have hD1 : d₁ ≤ D := by
    have := h.near_lt
    rw [hD]
    nlinarith
  have hD2 : D ≤ d₂ := by
    have := h.near_lt
    rw [hD]
    nlinarith
  have hD0 : 0 < D := by
    have := h.le_near
    linarith
  have hcos : Real.cos (2 * Real.pi * s) = e * C := by
    rw [hC, ← mul_assoc, hee, one_mul]
  have hcos0 : Real.cos (2 * Real.pi * s) ≠ 0 := by
    intro h0
    rw [hC, h0, mul_zero] at hC0
    exact lt_irrefl _ hC0
  have hrad : ringRadius (bulge e r₁ d₁) (bulge e r₂ d₂) (s, t) = D / C := by
    rw [ringRadius_of_abs_le _ _ s ht, bulge_of_ge hs, bulge_of_ge hs, ← hC, hD]
    field_simp
  have hre : (ringBand (sideCentre g e : ℂ) (bulge e r₁ d₁) (bulge e r₂ d₂) (s, t)).re =
      sideCentre g e + e * D := by
    rw [ringBand_apply, re_add_mul_curve, hrad, hcos]
    field_simp
  have him : (ringBand (sideCentre g e : ℂ) (bulge e r₁ d₁) (bulge e r₂ d₂) (s, t)).im =
      D / C * Real.sin (2 * Real.pi * s) := by
    rw [ringBand_apply, im_add_mul_curve, hrad]
  have hfac : δ (sideCentre g e + e * D) = 2 * holeRadius g / D := by
    have hx : e * (sideCentre g e + e * D - sideCentre g e) = D := by
      rw [add_sub_cancel_left, ← mul_assoc, hee, one_mul]
    rw [h.factor_eq _ (by rw [hx]; exact hD1) (by rw [hx]; exact hD2), hx]
  refine Prod.ext (Complex.ext hre ?_) rfl
  show _ * colRate δ 1 _ = 2 * holeRadius g * e * Real.tan (2 * Real.pi * s)
  rw [colRate_one, hre, hfac, him, Real.tan_eq_sin_div_cos, hcos]
  have he0 : e ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hee
    exact zero_ne_one hee
  field_simp

/-- An angle whose cosine towards the side `e` is `1 / √(1 + v²)` and whose tangent is `v`. -/
theorem exists_angle_tan_eq {e : ℝ} (he : |e| = 1) (v : ℝ) :
    ∃ s : ℝ, e * Real.cos (2 * Real.pi * s) = 1 / √(1 + v ^ 2) ∧
      Real.tan (2 * Real.pi * s) = v := by
  have hπ : (2 * Real.pi) ≠ 0 := by positivity
  rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).1 he with rfl | rfl
  · refine ⟨Real.arctan v / (2 * Real.pi), ?_, ?_⟩
    · rw [mul_div_cancel₀ _ hπ, one_mul, Real.cos_arctan]
    · rw [mul_div_cancel₀ _ hπ, Real.tan_arctan]
  · refine ⟨(Real.arctan v + Real.pi) / (2 * Real.pi), ?_, ?_⟩
    · rw [mul_div_cancel₀ _ hπ, Real.cos_add_pi, Real.cos_arctan]
      ring
    · rw [mul_div_cancel₀ _ hπ, Real.tan_periodic, Real.tan_arctan]

/-- **The points of the strip are points of the band.**  Every point of the strip of an annulus
with a straight side, up to the height `3ρ/10`, is the image under the rescaling of the columns
of a point of the ring band. -/
theorem exists_colScale_ringBand_eq (h : IsStraightSide g δ e r₁ r₂ d₁ d₂) (hg : 0 < g) {w : ℂ}
    (hw : |w.im| ≤ 3 / 10 * holeRadius g) (h1 : d₁ ≤ e * (w.re - sideCentre g e))
    (h2 : e * (w.re - sideCentre g e) ≤ d₂) (ℓ : ℝ) :
    ∃ s t : ℝ, |t| ≤ 1 ∧ colScale δ 1
      (ringBand (sideCentre g e : ℂ) (bulge e r₁ d₁) (bulge e r₂ d₂) (s, t), ℓ) = (w, ℓ) := by
  have hρ := holeRadius_pos hg
  have hee := h.side_mul_self
  have hdd : 0 < d₂ - d₁ := sub_pos.2 h.near_lt
  set v := e * w.im / (2 * holeRadius g) with hv
  have hv2 : v ^ 2 ≤ 9 / 16 := by
    have h3 : v ^ 2 = w.im ^ 2 / (2 * holeRadius g) ^ 2 := by
      rw [hv, div_pow, mul_pow, sq e, hee, one_mul]
    rw [h3, div_le_iff₀ (by positivity)]
    have := abs_le.1 hw
    nlinarith
  obtain ⟨s, hs, htan⟩ := exists_angle_tan_eq h.abs_side v
  have hs' : 4 / 5 ≤ e * Real.cos (2 * Real.pi * s) := by
    rw [hs, le_div_iff₀ (Real.sqrt_pos.2 (by positivity))]
    have h4 : √(1 + v ^ 2) ≤ 5 / 4 := by
      rw [Real.sqrt_le_left (by norm_num)]
      nlinarith
    linarith
  have ht : |(2 * (e * (w.re - sideCentre g e)) - d₁ - d₂) / (d₂ - d₁)| ≤ 1 := by
    rw [abs_le, le_div_iff₀ hdd, div_le_iff₀ hdd]
    constructor <;> linarith
  refine ⟨s, _, ht, ?_⟩
  rw [h.colScale_ringBand hg hs' ht, htan]
  refine Prod.ext (Complex.ext ?_ ?_) rfl
  · show sideCentre g e + e * ((d₁ + d₂) / 2 +
      (2 * (e * (w.re - sideCentre g e)) - d₁ - d₂) / (d₂ - d₁) * ((d₂ - d₁) / 2)) = w.re
    have h5 : (2 * (e * (w.re - sideCentre g e)) - d₁ - d₂) / (d₂ - d₁) * ((d₂ - d₁) / 2) =
        (2 * (e * (w.re - sideCentre g e)) - d₁ - d₂) / 2 := by
      field_simp
    rw [h5]
    linear_combination (w.re - sideCentre g e) * hee
  · show 2 * holeRadius g * e * v = w.im
    rw [hv]
    field_simp
    linear_combination w.im * hee

/-- **The points of the band over the bridge are points of the strip.**  If the image under the
rescaling of the columns of a point of the ring band of an annulus with a straight side lies at
most `3ρ/10` from the real axis and less than `3ρ` from the column half-way between the holes,
then the cosine of the angle of the point to the direction of the bridge is at least `4/5`. -/
theorem le_cos_of_colScale_ringBand (h : IsStraightSide g δ e r₁ r₂ d₁ d₂)
    (hδ : IsColFactor g δ) (hg : 0 < g) {s t : ℝ} (ht : |t| ≤ 1) (ℓ : ℝ)
    (hy : |(colScale δ 1
      (ringBand (sideCentre g e : ℂ) (bulge e r₁ d₁) (bulge e r₂ d₂) (s, t), ℓ)).1.im| ≤
        3 / 10 * holeRadius g)
    (hx : |(colScale δ 1
      (ringBand (sideCentre g e : ℂ) (bulge e r₁ d₁) (bulge e r₂ d₂) (s, t), ℓ)).1.re -
        neckCentre g| < 3 * holeRadius g) :
    4 / 5 ≤ e * Real.cos (2 * Real.pi * s) := by
  have hρ := holeRadius_pos hg
  have hee := h.side_mul_self
  have hr0 : 0 ≤ r₁ := by
    have := h.le_inner
    linarith
  have hrd : r₁ ≤ d₁ := h.inner_lt.le.trans h.outer_le
  have hR1 := le_bulge h.abs_side hr0 hrd s
  have hlt := bulge_lt_bulge (e := e) h.inner_lt h.near_lt s
  obtain ⟨hr1, -⟩ := ringRadius_mem_Icc hlt.le ht
  set r := ringRadius (bulge e r₁ d₁) (bulge e r₂ d₂) (s, t) with hr
  have hrρ : 6 / 5 * holeRadius g ≤ r := h.le_inner.trans (hR1.trans hr1)
  have hre : (colScale δ 1
      (ringBand (sideCentre g e : ℂ) (bulge e r₁ d₁) (bulge e r₂ d₂) (s, t), ℓ)).1.re =
      sideCentre g e + r * Real.cos (2 * Real.pi * s) := by
    rw [colScale_fst_re, ringBand_apply, re_add_mul_curve]
  have him : (colScale δ 1
      (ringBand (sideCentre g e : ℂ) (bulge e r₁ d₁) (bulge e r₂ d₂) (s, t), ℓ)).1.im =
      r * Real.sin (2 * Real.pi * s) * δ (sideCentre g e + r * Real.cos (2 * Real.pi * s)) := by
    show _ * colRate δ 1 _ = _
    rw [colRate_one, ringBand_apply, im_add_mul_curve, re_add_mul_curve]
  rw [hre] at hx
  rw [him] at hy
  by_contra hcon
  rw [not_le] at hcon
  rcases le_or_gt (e * Real.cos (2 * Real.pi * s)) 0 with hC | hC
  · have h3 : e * (sideCentre g e + r * Real.cos (2 * Real.pi * s) - neckCentre g) ≤
        -(3 * holeRadius g) := by
      have h4 : e * (sideCentre g e + r * Real.cos (2 * Real.pi * s) - neckCentre g) =
          r * (e * Real.cos (2 * Real.pi * s)) - 3 * holeRadius g := by
        unfold sideCentre
        linear_combination (-(3 * holeRadius g)) * hee
      rw [h4]
      nlinarith
    have h5 : |e * (sideCentre g e + r * Real.cos (2 * Real.pi * s) - neckCentre g)| =
        |sideCentre g e + r * Real.cos (2 * Real.pi * s) - neckCentre g| := by
      rw [abs_mul, h.abs_side, one_mul]
    have h6 := neg_abs_le (e * (sideCentre g e + r * Real.cos (2 * Real.pi * s) - neckCentre g))
    rw [h5] at h6
    linarith
  · have hcos2 : Real.cos (2 * Real.pi * s) ^ 2 < 16 / 25 := by
      have h3 : Real.cos (2 * Real.pi * s) ^ 2 = (e * Real.cos (2 * Real.pi * s)) ^ 2 := by
        rw [mul_pow, sq e, hee, one_mul]
      rw [h3]
      nlinarith
    have hsin2 : 9 / 25 < Real.sin (2 * Real.pi * s) ^ 2 := by
      have := Real.sin_sq_add_cos_sq (2 * Real.pi * s)
      linarith
    have hsin : 3 / 5 < |Real.sin (2 * Real.pi * s)| := by
      by_contra h7
      rw [not_lt] at h7
      have h8 := abs_le.1 h7
      nlinarith
    have hδ2 := hδ.half_le (sideCentre g e + r * Real.cos (2 * Real.pi * s))
    have hA : 3 / 5 * holeRadius g ≤
        r * δ (sideCentre g e + r * Real.cos (2 * Real.pi * s)) := by
      nlinarith
    have h9 : |r * Real.sin (2 * Real.pi * s) *
        δ (sideCentre g e + r * Real.cos (2 * Real.pi * s))| =
        r * δ (sideCentre g e + r * Real.cos (2 * Real.pi * s)) *
          |Real.sin (2 * Real.pi * s)| := by
      rw [abs_mul, abs_mul, abs_of_pos (by linarith : 0 < r),
        abs_of_pos (by linarith : 0 < δ (sideCentre g e + r * Real.cos (2 * Real.pi * s)))]
      ring
    rw [h9] at hy
    nlinarith

/-- The points of the ring band of an annulus with a straight side which the rescaling of the
columns carries to the height at most `3ρ/10`, less than `3ρ` from the column half-way between
the holes, go to points of the strip. -/
theorem mem_strip_of_colScale_ringBand (h : IsStraightSide g δ e r₁ r₂ d₁ d₂)
    (hδ : IsColFactor g δ) (hg : 0 < g) {s t : ℝ} (ht : |t| ≤ 1) {ℓ : ℝ} {q : ℂ × ℝ}
    (hq : colScale δ 1
      (ringBand (sideCentre g e : ℂ) (bulge e r₁ d₁) (bulge e r₂ d₂) (s, t), ℓ) = q)
    (hy : |q.1.im| ≤ 3 / 10 * holeRadius g) (hx : |q.1.re - neckCentre g| < 3 * holeRadius g) :
    q.2 = ℓ ∧ d₁ ≤ e * (q.1.re - sideCentre g e) ∧ e * (q.1.re - sideCentre g e) ≤ d₂ := by
  have hee := h.side_mul_self
  subst hq
  have hs := h.le_cos_of_colScale_ringBand hδ hg ht ℓ hy hx
  rw [h.colScale_ringBand hg hs ht]
  obtain ⟨ht1, ht2⟩ := abs_le.1 ht
  have hdd := h.near_lt
  have h3 : e * ((⟨sideCentre g e + e * ((d₁ + d₂) / 2 + t * ((d₂ - d₁) / 2)),
      2 * holeRadius g * e * Real.tan (2 * Real.pi * s)⟩ : ℂ).re - sideCentre g e) =
      (d₁ + d₂) / 2 + t * ((d₂ - d₁) / 2) := by
    show e * (sideCentre g e + e * ((d₁ + d₂) / 2 + t * ((d₂ - d₁) / 2)) - sideCentre g e) = _
    linear_combination ((d₁ + d₂) / 2 + t * ((d₂ - d₁) / 2)) * hee
  refine ⟨rfl, ?_, ?_⟩
  · rw [h3]
    nlinarith
  · rw [h3]
    nlinarith

/-- The strip of an annulus with a straight side lies at most `3ρ/5` from the column half-way
between the holes. -/
theorem abs_sub_neckCentre_le (h : IsStraightSide g δ e r₁ r₂ d₁ d₂) {x : ℝ}
    (h1 : d₁ ≤ e * (x - sideCentre g e)) (h2 : e * (x - sideCentre g e) ≤ d₂) :
    |x - neckCentre g| ≤ 3 / 5 * holeRadius g := by
  have hee := h.side_mul_self
  have h3 : e * (x - sideCentre g e) = e * (x - neckCentre g) + 3 * holeRadius g := by
    unfold sideCentre
    linear_combination (3 * holeRadius g) * hee
  have h4 : |e * (x - neckCentre g)| = |x - neckCentre g| := by
    rw [abs_mul, h.abs_side, one_mul]
  rw [← h4, abs_le]
  have := h.le_near
  have := h.far_le
  constructor <;> linarith

end IsStraightSide

end Surface.StandardModel
