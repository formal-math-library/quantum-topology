/-
Two ovals round the first two holes with straight strips across the bridge.
-/
import Canon.Lemmas.QuantumRep.InfiniteImage.BridgeCassini
import Canon.Lemmas.Skein.TwoCentre.StripRadius
import Canon.Lemmas.Analysis.SmoothClamp

/-!
# Two ovals with straight strips across the bridge

For `g ≥ 2` let `x₀` be the point half-way between the centres `x₀ ∓ 3ρ` of the holes `0` and
`1` of the standard surface of genus `g`, where `ρ = 1 / (3 g)` is the radius of the holes.
This file constructs two bands of the plane, one round each of the two holes, which cross the
bridge between the holes in straight vertical strips:

* the bands are given in the oval charts `Skein.TwoCentre.ovalChart` about the two centres
  (the two-centre coordinate `(z - x₀)² - (3ρ)²` in polar form), by a radius which increases
  across the band;
* at the angles pointing towards the other hole the radius is the radius
  `Skein.TwoCentre.vertRadius` of the first crossing with a vertical line, so that there the
  band of the hole `i` is the strip `|± (x - x₀) - 9/20 ρ| ≤ 3/800 ρ`; at the other angles it
  is a constant, and a cut-off function of the angle joins the two.

## Main definitions

* `Surface.StandardModel.ovalRadius`: the radius of the bands in the oval charts.
* `Surface.StandardModel.ovalBand`: the two bands.

## Main statements

* `Surface.StandardModel.isBandFamily_ovalBand`: the two ovals form a family of bands.
* `Surface.StandardModel.bandSet_ovalBand`: the set they sweep out, between the curves of the
  radii `ovalInner` and `ovalOuter` of the oval charts.
* `Surface.StandardModel.ovalBand_eq_of_re_eq`: the points of the straight strips, with their
  parameters.
* `Surface.StandardModel.abs_sub_le_of_mem_bandSet_ovalBand`: over the box `|y| ≤ 1 / (10 g)`,
  `|x - x₀| < 1 / g` the ovals are the two strips `||x - x₀| - 3 / (20 g)| ≤ 1 / (800 g)`.
* `Surface.StandardModel.ovalChart_mem_sheetRegion`: the region of the ovals lies in the
  region over which the surface has two sheets.
* `Surface.StandardModel.bandIsotopic_cassini_ovalBand`: the lift of the ovals to the upper
  sheet is isotopic to the lift of the annuli between two Cassini ovals about the two centres.
* `Surface.StandardModel.isotopicB_holeAnnuli_ovalBand`: the lift of the round annuli of `v` is
  isotopic to the lift of the ovals.
-/

open Set Function Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace Surface.StandardModel

open Skein Skein.PlanarAnnuli Skein.CircleBand Skein.TwoCentre

variable {g : ℕ}

/-! ### The clamp and the cut-off -/

/-- A smooth clamp of the line: increasing with positive derivative, the identity on
`[-1, 1]`, with all its values in `(-2, 2)`. -/
def bandClamp : ℝ → ℝ :=
  Classical.choose (SmoothReparam.exists_clamp one_pos one_lt_two)

/-- The clamp is smooth. -/
theorem contDiff_bandClamp : ContDiff ℝ ∞ bandClamp :=
  (Classical.choose_spec (SmoothReparam.exists_clamp one_pos one_lt_two)).1

/-- The derivative of the clamp is positive. -/
theorem deriv_bandClamp_pos (u : ℝ) : 0 < deriv bandClamp u :=
  (Classical.choose_spec (SmoothReparam.exists_clamp one_pos one_lt_two)).2.1 u

/-- The clamp is the identity on `[-1, 1]`. -/
theorem bandClamp_of_abs_le {u : ℝ} (h : |u| ≤ 1) : bandClamp u = u :=
  (Classical.choose_spec (SmoothReparam.exists_clamp one_pos one_lt_two)).2.2.1 u h

/-- The values of the clamp lie in `(-2, 2)`. -/
theorem abs_bandClamp_lt (u : ℝ) : |bandClamp u| < 2 :=
  (Classical.choose_spec (SmoothReparam.exists_clamp one_pos one_lt_two)).2.2.2 u

/-- The cut-off of the ovals, a function of the angle `2πs`: it is `1` where
`1 + cos (2πs) ≤ 1/500` and `0` where `1 + cos (2πs) ≥ 1/200`. -/
def ovalCut (s : ℝ) : ℝ :=
  Real.smoothTransition ((1 / 200 - (1 + Real.cos (2 * Real.pi * s))) / (1 / 200 - 1 / 500))

/-- The cut-off is smooth. -/
theorem contDiff_ovalCut : ContDiff ℝ ∞ ovalCut :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.sub (contDiff_const.add
    (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)))).div_const _)

/-- The cut-off is a function of the angle. -/
theorem ovalCut_add_one (s : ℝ) : ovalCut (s + 1) = ovalCut s := by
  unfold ovalCut
  rw [mul_add, mul_one, Real.cos_add_two_pi]

/-- The cut-off is not negative. -/
theorem ovalCut_nonneg (s : ℝ) : 0 ≤ ovalCut s := Real.smoothTransition.nonneg _

/-- The cut-off is at most `1`. -/
theorem ovalCut_le_one (s : ℝ) : ovalCut s ≤ 1 := Real.smoothTransition.le_one _

/-- The cut-off is `1` where `1 + cos (2πs) ≤ 1/500`. -/
theorem ovalCut_of_le {s : ℝ} (h : 1 + Real.cos (2 * Real.pi * s) ≤ 1 / 500) : ovalCut s = 1 := by
  refine Real.smoothTransition.one_of_one_le ?_
  rw [le_div_iff₀ (by norm_num)]
  linarith

/-- The cut-off vanishes where `1 + cos (2πs) ≥ 1/200`. -/
theorem ovalCut_of_ge {s : ℝ} (h : 1 / 200 ≤ 1 + Real.cos (2 * Real.pi * s)) : ovalCut s = 0 := by
  refine Real.smoothTransition.zero_of_nonpos ?_
  rw [div_nonpos_iff]
  right
  constructor
  · linarith
  · norm_num

/-- Where the cut-off does not vanish, `1 + cos (2πs) < 1/200`. -/
theorem lt_of_ovalCut_ne_zero {s : ℝ} (h : ovalCut s ≠ 0) :
    1 + Real.cos (2 * Real.pi * s) < 1 / 200 :=
  not_le.1 fun h' => h (ovalCut_of_ge h')

/-! ### The radii -/

/-- The radius of the bands of the two ovals, in the oval charts about the centres of the holes
`0` and `1`, as a function of the angle `s` and of the parameter `t` across the band. -/
def ovalRadius (g : ℕ) (p : ℝ × ℝ) : ℝ :=
  (1 - ovalCut p.1) * ((39 / 4 + 1 / 4 * bandClamp p.2) * holeRadius g ^ 2) +
    ovalCut p.1 * vertRadius (3 * holeRadius g)
      ((9 / 20 - 3 / 800 * bandClamp p.2) * holeRadius g) (2 * Real.pi * p.1)

/-- The inner radius of the ovals. -/
def ovalInner (g : ℕ) (s : ℝ) : ℝ :=
  (1 - ovalCut s) * (19 / 2 * holeRadius g ^ 2) +
    ovalCut s * vertRadius (3 * holeRadius g) (363 / 800 * holeRadius g) (2 * Real.pi * s)

/-- The outer radius of the ovals. -/
def ovalOuter (g : ℕ) (s : ℝ) : ℝ :=
  (1 - ovalCut s) * (10 * holeRadius g ^ 2) +
    ovalCut s * vertRadius (3 * holeRadius g) (357 / 800 * holeRadius g) (2 * Real.pi * s)

/-- The upper bound of the region of the ovals. -/
def ovalUpper (g : ℕ) (s : ℝ) : ℝ :=
  (1 - ovalCut s) * (12 * holeRadius g ^ 2) +
    ovalCut s * vertRadius (3 * holeRadius g) (351 / 800 * holeRadius g) (2 * Real.pi * s)

/-- The bands of the two ovals. -/
def ovalBand (g : ℕ) (i : Fin 2) : ℝ × ℝ → ℂ :=
  chartBand (ovalChart (neckCentre g) (3 * holeRadius g) (2 * (i : ℝ) - 1)) (ovalRadius g)

/-- The radius of the ovals on the inner edge of the bands. -/
theorem ovalRadius_neg_one (g : ℕ) (s : ℝ) : ovalRadius g (s, -1) = ovalInner g s := by
  have h : bandClamp (-1) = -1 := bandClamp_of_abs_le (by norm_num)
  simp only [ovalRadius, ovalInner, h]
  norm_num

/-- The radius of the ovals on the outer edge of the bands. -/
theorem ovalRadius_one (g : ℕ) (s : ℝ) : ovalRadius g (s, 1) = ovalOuter g s := by
  have h : bandClamp 1 = 1 := bandClamp_of_abs_le (by norm_num)
  simp only [ovalRadius, ovalOuter, h]
  norm_num

/-! ### Mixtures -/

/-- A mixture of smaller numbers is smaller, when the second numbers are only compared where
their weight does not vanish. -/
theorem mix_lt_mix {χ C C' V V' : ℝ} (h0 : 0 ≤ χ) (h1 : χ ≤ 1) (hC : C < C')
    (hV : χ ≠ 0 → V < V') : (1 - χ) * C + χ * V < (1 - χ) * C' + χ * V' := by
  rcases eq_or_lt_of_le h0 with h | h
  · rw [← h]
    simpa using hC
  · have h2 := mul_nonneg (sub_nonneg.2 h1) (sub_pos.2 hC).le
    have h3 := mul_pos h (sub_pos.2 (hV h.ne'))
    linarith

/-- A lower bound of a mixture. -/
theorem lt_mix {χ a C V : ℝ} (h0 : 0 ≤ χ) (h1 : χ ≤ 1) (hC : a < C) (hV : χ ≠ 0 → a < V) :
    a < (1 - χ) * C + χ * V := by
  have h := mix_lt_mix h0 h1 hC hV
  linarith

/-- An upper bound of a mixture. -/
theorem mix_le {χ M C V : ℝ} (h0 : 0 ≤ χ) (h1 : χ ≤ 1) (hC : C ≤ M) (hV : χ ≠ 0 → V ≤ M) :
    (1 - χ) * C + χ * V ≤ M := by
  rcases eq_or_lt_of_le h0 with h | h
  · rw [← h]
    simpa using hC
  · have h2 := mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 hC)
    have h3 := mul_nonneg h.le (sub_nonneg.2 (hV h.ne'))
    linarith

/-! ### The angles of the strips -/

section Angles

variable {ρ δ s : ℝ}

/-- At the angles with `1 + cos (2πs) < 1/100` the rays of the oval charts point to the left
and meet the vertical lines at the distances `δ ρ ≥ 351/800 ρ` from the midpoint. -/
theorem cos_neg_and_sq_mul_sin_sq_lt (hρ : 0 < ρ)
    (hc : 1 + Real.cos (2 * Real.pi * s) < 1 / 100) (hδ : 351 / 800 ≤ δ) :
    Real.cos (2 * Real.pi * s) < 0 ∧
      (3 * ρ) ^ 2 * Real.sin (2 * Real.pi * s) ^ 2 < (δ * ρ) ^ 2 := by
  have h1 := Real.sin_sq_add_cos_sq (2 * Real.pi * s)
  have h2 := Real.neg_one_le_cos (2 * Real.pi * s)
  refine ⟨by linarith, ?_⟩
  have h3 : Real.sin (2 * Real.pi * s) ^ 2 < 1 / 50 := by nlinarith
  have h4 : (351 / 800 : ℝ) ^ 2 ≤ δ ^ 2 := pow_le_pow_left₀ (by norm_num) hδ 2
  have h5 : 0 < ρ ^ 2 := by positivity
  have h6 := mul_lt_mul_of_pos_left h3 h5
  have h7 := mul_le_mul_of_nonneg_right h4 h5.le
  calc (3 * ρ) ^ 2 * Real.sin (2 * Real.pi * s) ^ 2
      = 9 * (ρ ^ 2 * Real.sin (2 * Real.pi * s) ^ 2) := by ring
    _ < (351 / 800 : ℝ) ^ 2 * ρ ^ 2 := by linarith
    _ ≤ δ ^ 2 * ρ ^ 2 := h7
    _ = (δ * ρ) ^ 2 := by ring

/-- The same where the cut-off of the ovals does not vanish. -/
theorem cos_neg_and_sq_mul_sin_sq_lt_of_ovalCut (hρ : 0 < ρ) (hs : ovalCut s ≠ 0)
    (hδ : 351 / 800 ≤ δ) :
    Real.cos (2 * Real.pi * s) < 0 ∧
      (3 * ρ) ^ 2 * Real.sin (2 * Real.pi * s) ^ 2 < (δ * ρ) ^ 2 :=
  cos_neg_and_sq_mul_sin_sq_lt hρ ((lt_of_ovalCut_ne_zero hs).trans (by norm_num)) hδ

/-- A lower bound of the radius of the first crossing with the vertical lines at the distance
`δ ρ < ρ / 2`, where the cut-off does not vanish. -/
theorem lt_vertRadius_of_ovalCut (hρ : 0 < ρ) (hs : ovalCut s ≠ 0) (hδ : 351 / 800 ≤ δ)
    (hδ' : δ < 1 / 2) :
    35 / 4 * ρ ^ 2 < vertRadius (3 * ρ) (δ * ρ) (2 * Real.pi * s) := by
  obtain ⟨h1, -⟩ := cos_neg_and_sq_mul_sin_sq_lt_of_ovalCut hρ hs hδ
  have h2 : 0 < δ * ρ := mul_pos (by linarith) hρ
  have h3 : δ * ρ < 3 * ρ := by nlinarith
  have h4 := sub_sq_le_vertRadius h2 h3 h1
  have h5 : (δ * ρ) ^ 2 < (1 / 2 * ρ) ^ 2 :=
    pow_lt_pow_left₀ (by nlinarith) h2.le two_ne_zero
  nlinarith

/-- An upper bound of the radius of the first crossing, where the cut-off does not vanish. -/
theorem vertRadius_le_of_ovalCut (hρ : 0 < ρ) (hs : ovalCut s ≠ 0) (hδ : 351 / 800 ≤ δ) :
    vertRadius (3 * ρ) (δ * ρ) (2 * Real.pi * s) ≤ 18 * ρ ^ 2 := by
  obtain ⟨h1, h2⟩ := cos_neg_and_sq_mul_sin_sq_lt_of_ovalCut hρ hs hδ
  have h3 := vertRadius_le_neg_mul_cos (mul_pos (by linarith) hρ) h1 h2.le
  have h4 := Real.neg_one_le_cos (2 * Real.pi * s)
  nlinarith [sq_nonneg ρ]

/-- The cut-off times the radius of the first crossing with vertical lines at the distances
`D x ≥ 351/800 ρ` is a smooth function. -/
theorem contDiff_ovalCut_mul_vertRadius {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hρ : 0 < ρ) {σ D : E → ℝ} (hσ : ContDiff ℝ ∞ σ) (hD : ContDiff ℝ ∞ D)
    (hD' : ∀ x, 351 / 800 ≤ D x) :
    ContDiff ℝ ∞ fun x =>
      ovalCut (σ x) * vertRadius (3 * ρ) (D x * ρ) (2 * Real.pi * σ x) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : 1 + Real.cos (2 * Real.pi * σ x) < 1 / 100
  · obtain ⟨h1, h2⟩ := cos_neg_and_sq_mul_sin_sq_lt hρ hx (hD' x)
    have h3 : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => vertRadius (3 * ρ) p.1 p.2)
        (D x * ρ, 2 * Real.pi * σ x) :=
      contDiffAt_vertRadius (mul_pos (lt_of_lt_of_le (by norm_num) (hD' x)) hρ) h1 h2
    have h4 : ContDiffAt ℝ ∞ (fun y => (D y * ρ, 2 * Real.pi * σ y)) x :=
      ((hD.mul contDiff_const).prodMk (contDiff_const.mul hσ)).contDiffAt
    have h5 : ContDiffAt ℝ ∞ ((fun p : ℝ × ℝ => vertRadius (3 * ρ) p.1 p.2) ∘
        fun y => (D y * ρ, 2 * Real.pi * σ y)) x := h3.comp x h4
    exact (contDiff_ovalCut.comp hσ).contDiffAt.mul h5
  · have hc : ContinuousAt (fun y => 1 + Real.cos (2 * Real.pi * σ y)) x :=
      (continuous_const.add (Real.continuous_cos.comp
        (continuous_const.mul hσ.continuous))).continuousAt
    have hev : (fun y => ovalCut (σ y) * vertRadius (3 * ρ) (D y * ρ) (2 * Real.pi * σ y))
        =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [hc.eventually (lt_mem_nhds
        (show (1 / 200 : ℝ) < 1 + Real.cos (2 * Real.pi * σ x) by linarith))] with y hy
      rw [ovalCut_of_ge hy.le, zero_mul]
    exact contDiffAt_const.congr_of_eventuallyEq hev

end Angles

/-! ### The radii are radii of bands -/

/-- The upper bound of the region of the ovals is a function of the angle. -/
theorem ovalUpper_add_one (g : ℕ) (s : ℝ) : ovalUpper g (s + 1) = ovalUpper g s := by
  rw [ovalUpper, ovalUpper, ovalCut_add_one, mul_add, mul_one, vertRadius_add_two_pi]

/-- The upper bound of the region of the ovals is smooth. -/
theorem contDiff_ovalUpper (hg : 2 ≤ g) : ContDiff ℝ ∞ (ovalUpper g) :=
  ((contDiff_const.sub contDiff_ovalCut).mul contDiff_const).add
    (contDiff_ovalCut_mul_vertRadius (holeRadius_pos (by omega : 0 < g)) contDiff_id
      contDiff_const fun _ => le_rfl)

/-- The upper bound of the region of the ovals is at most `18 ρ²`. -/
theorem ovalUpper_le (hg : 2 ≤ g) (s : ℝ) : ovalUpper g s ≤ 18 * holeRadius g ^ 2 :=
  mix_le (ovalCut_nonneg s) (ovalCut_le_one s) (by nlinarith [sq_nonneg (holeRadius g)])
    fun h => vertRadius_le_of_ovalCut (holeRadius_pos (by omega : 0 < g)) h le_rfl

/-- The upper bound of the region of the ovals is more than `35/4 ρ²`. -/
theorem lt_ovalUpper (hg : 2 ≤ g) (s : ℝ) : 35 / 4 * holeRadius g ^ 2 < ovalUpper g s :=
  lt_mix (ovalCut_nonneg s) (ovalCut_le_one s)
    (by nlinarith [pow_pos (holeRadius_pos (by omega : 0 < g)) 2])
    fun h => lt_vertRadius_of_ovalCut (holeRadius_pos (by omega : 0 < g)) h le_rfl
      (by norm_num)

/-- **The radii of the ovals are radii of bands**, in the regions between `71/10 ρ²` and the
upper bound: the radius increases across the band with a positive derivative. -/
theorem isBandRadius_ovalRadius (hg : 2 ≤ g) :
    IsBandRadius (fun (_ : Fin 2) (_ : ℝ) => 71 / 10 * holeRadius g ^ 2) (fun _ => ovalUpper g)
      (fun _ => ovalRadius g) := by
  have hρ := holeRadius_pos (by omega : 0 < g)
  have hρ2 : 0 < holeRadius g ^ 2 := by positivity
  have hψ : ∀ t, -2 < bandClamp t ∧ bandClamp t < 2 := fun t => abs_lt.1 (abs_bandClamp_lt t)
  have hδ : ∀ t, (351 / 800 : ℝ) < 9 / 20 - 3 / 800 * bandClamp t := fun t => by
    linarith [(hψ t).2]
  have hδ' : ∀ t, 9 / 20 - 3 / 800 * bandClamp t < (1 / 2 : ℝ) := fun t => by
    linarith [(hψ t).1]
  have hcd : ContDiff ℝ ∞ (ovalRadius g) := by
    have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ =>
        (1 - ovalCut p.1) * ((39 / 4 + 1 / 4 * bandClamp p.2) * holeRadius g ^ 2) :=
      (contDiff_const.sub (contDiff_ovalCut.comp contDiff_fst)).mul
        ((contDiff_const.add (contDiff_const.mul
          (contDiff_bandClamp.comp contDiff_snd))).mul contDiff_const)
    exact h1.add (contDiff_ovalCut_mul_vertRadius hρ contDiff_fst
      (D := fun p : ℝ × ℝ => 9 / 20 - 3 / 800 * bandClamp p.2)
      (contDiff_const.sub (contDiff_const.mul (contDiff_bandClamp.comp contDiff_snd)))
      fun p => (hδ p.2).le)
  refine ⟨fun _ => hcd, fun _ s t => ?_, fun _ s t => ?_, fun _ s t => ?_, fun _ s t _ => ?_⟩
  · simp only [ovalRadius]
    rw [ovalCut_add_one, mul_add, mul_one, vertRadius_add_two_pi]
  · refine lt_mix (ovalCut_nonneg s) (ovalCut_le_one s) ?_ fun h => ?_
    · nlinarith [(hψ t).1]
    · have := lt_vertRadius_of_ovalCut hρ h (hδ t).le (hδ' t)
      linarith
  · refine mix_lt_mix (ovalCut_nonneg s) (ovalCut_le_one s) ?_ fun h => ?_
    · nlinarith [(hψ t).2]
    · obtain ⟨h1, h2⟩ := cos_neg_and_sq_mul_sin_sq_lt_of_ovalCut hρ h (le_refl (351 / 800 : ℝ))
      exact vertRadius_lt_vertRadius (by positivity) (by nlinarith [hδ t])
        (by nlinarith [hδ' t]) h1 h2.le
  · have hψd : HasDerivAt bandClamp (deriv bandClamp t) t :=
      ((contDiff_bandClamp.differentiable (by simp)) t).hasDerivAt
    have hψ' := deriv_bandClamp_pos t
    have h1 : HasDerivAt (fun t' => (39 / 4 + 1 / 4 * bandClamp t') * holeRadius g ^ 2)
        (1 / 4 * deriv bandClamp t * holeRadius g ^ 2) t :=
      ((hψd.const_mul (1 / 4)).const_add (39 / 4)).mul_const _
    have h2 : HasDerivAt (fun t' => (9 / 20 - 3 / 800 * bandClamp t') * holeRadius g)
        (-(3 / 800 * deriv bandClamp t) * holeRadius g) t :=
      ((hψd.const_mul (3 / 800)).const_sub (9 / 20)).mul_const _
    show 0 < fderiv ℝ (ovalRadius g) (s, t) (0, 1)
    by_cases hχ : ovalCut s = 0
    · have h3 : HasDerivAt (fun t' => ovalRadius g (s, t'))
          (1 / 4 * deriv bandClamp t * holeRadius g ^ 2) t := by
        refine h1.congr_of_eventuallyEq (Eventually.of_forall fun t' => ?_)
        simp [ovalRadius, hχ]
      rw [fderiv_snd_eq hcd h3]
      positivity
    · obtain ⟨h4, h5⟩ := cos_neg_and_sq_mul_sin_sq_lt_of_ovalCut hρ hχ (hδ t).le
      obtain ⟨v, hv, hV⟩ := exists_hasDerivAt_vertRadius_neg
        (mul_pos (lt_trans (by norm_num) (hδ t)) hρ)
        (show (9 / 20 - 3 / 800 * bandClamp t) * holeRadius g < 3 * holeRadius g by
          nlinarith [hδ' t]) h4 h5
      have h6 : HasDerivAt ((fun d' => vertRadius (3 * holeRadius g) d' (2 * Real.pi * s)) ∘
          fun t' => (9 / 20 - 3 / 800 * bandClamp t') * holeRadius g)
          (v * (-(3 / 800 * deriv bandClamp t) * holeRadius g)) t := hV.comp t h2
      have h7 : HasDerivAt (fun t' => ovalRadius g (s, t'))
          ((1 - ovalCut s) * (1 / 4 * deriv bandClamp t * holeRadius g ^ 2) +
            ovalCut s * (v * (-(3 / 800 * deriv bandClamp t) * holeRadius g))) t :=
        (h1.const_mul (1 - ovalCut s)).add (h6.const_mul (ovalCut s))
      rw [fderiv_snd_eq hcd h7]
      have h8 : 0 ≤ (1 - ovalCut s) * (1 / 4 * deriv bandClamp t * holeRadius g ^ 2) :=
        mul_nonneg (sub_nonneg.2 (ovalCut_le_one s)) (by positivity)
      have h9 : 0 < ovalCut s * (v * (-(3 / 800 * deriv bandClamp t) * holeRadius g)) :=
        mul_pos (lt_of_le_of_ne (ovalCut_nonneg s) (Ne.symm hχ))
          (mul_pos_of_neg_of_neg hv (by nlinarith))
      linarith

/-- The inner and the outer radius of the ovals are radii of annuli in the regions between
`71/10 ρ²` and the upper bound. -/
theorem isStarRadii_ovalInner_ovalOuter (hg : 2 ≤ g) :
    IsStarRadii (fun (_ : Fin 2) (_ : ℝ) => 71 / 10 * holeRadius g ^ 2) (fun _ => ovalUpper g)
      (fun _ => ovalInner g) fun _ => ovalOuter g := by
  have hF := isBandRadius_ovalRadius hg
  have e1 : ovalInner g = fun s => ovalRadius g (s, -1) :=
    funext fun s => (ovalRadius_neg_one g s).symm
  have e2 : ovalOuter g = fun s => ovalRadius g (s, 1) :=
    funext fun s => (ovalRadius_one g s).symm
  refine ⟨fun _ => ?_, fun _ => ?_, fun _ s => ?_, fun _ s => ?_, fun _ s => ?_, fun _ s => ?_,
    fun _ s => ?_⟩
  · rw [e1]
    exact (hF.contDiff 0).comp (contDiff_id.prodMk contDiff_const)
  · rw [e2]
    exact (hF.contDiff 0).comp (contDiff_id.prodMk contDiff_const)
  · rw [e1]
    exact hF.periodic 0 s (-1)
  · rw [e2]
    exact hF.periodic 0 s 1
  · rw [e1]
    exact hF.lower_lt 0 s (-1)
  · rw [e1, e2]
    exact hF.lt 0 s le_rfl (by norm_num) le_rfl
  · rw [e2]
    exact hF.lt_upper 0 s 1

/-- **The region of the ovals.**  The oval charts about the centres of the holes `0` and `1`
are charts of angle and radius on the regions between `71/10 ρ²` and the upper bound. -/
theorem isChartRegion_bridgeOvals (hg : 2 ≤ g) :
    IsChartRegion (fun (i : Fin 2) (q : ℝ × ℝ × ℝ) =>
      ovalChart (neckCentre g) (3 * holeRadius g) (2 * (i : ℝ) - 1) q.2)
      (fun _ _ => 71 / 10 * holeRadius g ^ 2) (fun _ => ovalUpper g) := by
  have hρ := holeRadius_pos (by omega : 0 < g)
  have hF := isBandRadius_ovalRadius hg
  refine isChartRegion_ovalChart (neckCentre g) (3 * holeRadius g) (fun _ => contDiff_const)
    (fun _ => contDiff_ovalUpper hg) (fun _ _ => rfl) (fun _ s => ovalUpper_add_one g s)
    (fun i s => (hF.lower_lt i s 0).trans (hF.lt_upper i s 0)) (fun _ _ => by positivity)
    fun _ s hs => ?_
  have hc : Real.cos (2 * Real.pi * s) = -1 := by
    rw [← curve_re, hs]
    simp
  have hχ : ovalCut s = 1 := ovalCut_of_le (by rw [hc]; norm_num)
  rw [ovalUpper, hχ, sub_self, zero_mul, zero_add, one_mul,
    vertRadius_of_cos_eq_neg_one _ (by positivity) hc]
  nlinarith [sq_nonneg (351 / 800 * holeRadius g)]

/-- The two ovals form a family of bands of the plane. -/
theorem isBandFamily_ovalBand (hg : 2 ≤ g) : IsBandFamily 𝓘(ℝ, ℂ) (ovalBand g) :=
  (isChartRegion_bridgeOvals hg).isBandFamily_chartBand (isBandRadius_ovalRadius hg)
    (u := 0) ⟨le_rfl, zero_le_one⟩

/-- The set swept out by the two ovals. -/
theorem bandSet_ovalBand (hg : 2 ≤ g) :
    bandSet (ovalBand g) = ⋃ i : Fin 2,
      chartAnnulus (ovalChart (neckCentre g) (3 * holeRadius g) (2 * (i : ℝ) - 1))
        (ovalInner g) (ovalOuter g) := by
  have h := (isBandRadius_ovalRadius hg).bandSet_chartBand
    (fun i : Fin 2 => ovalChart (neckCentre g) (3 * holeRadius g) (2 * (i : ℝ) - 1))
  simp only [ovalRadius_neg_one, ovalRadius_one] at h
  exact h

/-! ### The straight strips -/

/-- **The straight strips of the ovals, point by point.**  Let `z` be a point at the distance
at most `f = 3ρ` from the midpoint `m` whose difference from `m` has the real part
`± (9/20 - 3/800 ψ(t)) ρ`, with the sign of the oval `i`, and let `(R, 2πs)` be polar
coordinates of `(z - m) ^ 2 - f ^ 2` with an angle at which the cut-off is `1`.  Then `z` is
the point of the band of the oval `i` with the parameters `(s, t)`. -/
theorem ovalBand_eq_of_re_eq (hg : 2 ≤ g) (i : Fin 2) {s t R : ℝ} {z : ℂ} (hs : ovalCut s = 1)
    (hR : 0 < R)
    (hz : (z - neckCentre g) ^ 2 = ((3 * holeRadius g : ℝ) : ℂ) ^ 2 + R * curve s)
    (hre : (2 * (i : ℝ) - 1) * (z - neckCentre g).re =
      (9 / 20 - 3 / 800 * bandClamp t) * holeRadius g)
    (hn : ‖z - neckCentre g‖ ≤ 3 * holeRadius g) : ovalBand g i (s, t) = z := by
  have hρ := holeRadius_pos (by omega : 0 < g)
  have he : (2 * ((i : ℕ) : ℝ) - 1) ^ 2 = 1 := by
    fin_cases i <;> norm_num
  have hψ := abs_lt.1 (abs_bandClamp_lt t)
  have hδ : (351 / 800 : ℝ) ≤ 9 / 20 - 3 / 800 * bandClamp t := by linarith
  have hd0 : 0 < (9 / 20 - 3 / 800 * bandClamp t) * holeRadius g :=
    mul_pos (by linarith) hρ
  have hdf : (9 / 20 - 3 / 800 * bandClamp t) * holeRadius g < 3 * holeRadius g := by
    nlinarith
  obtain ⟨hα, hsin⟩ := cos_neg_and_sq_mul_sin_sq_lt_of_ovalCut hρ
    (show ovalCut s ≠ 0 by rw [hs]; exact one_ne_zero) hδ
  have hW : (z - neckCentre g) ^ 2 =
      (R : ℂ) * Complex.exp (((2 * Real.pi * s : ℝ) : ℂ) * Complex.I) +
        ((3 * holeRadius g : ℝ) : ℂ) ^ 2 := by
    rw [hz, curve_eq_exp, add_comm]
  have hn' : Complex.normSq (z - neckCentre g) ≤ (3 * holeRadius g) ^ 2 := by
    rw [Complex.normSq_eq_norm_sq]
    exact pow_le_pow_left₀ (norm_nonneg _) hn 2
  have habs : |(z - neckCentre g).re| = (9 / 20 - 3 / 800 * bandClamp t) * holeRadius g := by
    have h1 : |2 * ((i : ℕ) : ℝ) - 1| = 1 := by
      fin_cases i <;> norm_num
    rw [← abs_of_pos hd0, ← hre, abs_mul, h1, one_mul]
  have hRV := eq_vertRadius_of_abs_re_eq hd0 hdf hα hsin hR hW hn' habs
  have hrad : ovalRadius g (s, t) = R := by
    simp only [ovalRadius, hs]
    rw [sub_self, zero_mul, zero_add, one_mul, ← hRV]
  rw [ovalBand, chartBand, hrad]
  exact ovalChart_eq_of_sq_eq he hz (by rw [hre]; exact hd0)

/-- The points of the region of the ovals lie in the region of the sheets. -/
theorem ovalChart_mem_sheetRegion (hg : 2 ≤ g) (i : Fin 2) {s R : ℝ}
    (h1 : 71 / 10 * holeRadius g ^ 2 < R) (h2 : R < ovalUpper g s) :
    ovalChart (neckCentre g) (3 * holeRadius g) (2 * (i : ℝ) - 1) (s, R) ∈ sheetRegion g := by
  have hρ := holeRadius_pos (by omega : 0 < g)
  have hρ2 : 0 < holeRadius g ^ 2 := by positivity
  have he : (2 * ((i : ℕ) : ℝ) - 1) ^ 2 = 1 := by
    fin_cases i <;> norm_num
  have hR : 0 < R := lt_trans (by positivity) h1
  have hup := ovalUpper_le hg s
  have hnorm : ‖(R : ℂ) * curve s‖ = R := by
    rw [norm_mul, norm_curve, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR]
  refine mem_sheetRegion_of_sq_eq hg (ζ := R * curve s)
    (ovalChart_sub_sq (neckCentre g : ℂ) (3 * holeRadius g) he (s, R)) ?_ ?_
  · rw [hnorm]
    linarith
  · rw [hnorm]
    linarith

/-- The points of the ovals lie in the region of the sheets. -/
theorem ovalBand_mem_sheetRegion (hg : 2 ≤ g) (i : Fin 2) (p : ℝ × ℝ) :
    ovalBand g i p ∈ sheetRegion g :=
  ovalChart_mem_sheetRegion hg i ((isBandRadius_ovalRadius hg).lower_lt i p.1 p.2)
    ((isBandRadius_ovalRadius hg).lt_upper i p.1 p.2)

/-! ### The box of the bridge -/

section Box

variable {P u v R c : ℝ}

/-- An estimate for the box of the bridge: if `R² = (9P + v - u)² + 4uv` with `0 ≤ v ≤ 9P/100`,
`u < 9P` and `71P/10 < R`, then `u < 9P/4`. -/
private theorem box_near (hP : 0 < P) (hv0 : 0 ≤ v) (hv : v ≤ 9 / 100 * P) (hu9 : u < 9 * P)
    (hR : 71 / 10 * P < R) (hRsq : R ^ 2 = (9 * P + v - u) ^ 2 + 4 * (u * v)) :
    u < 9 / 4 * P := by
  by_contra hcon
  rw [not_lt] at hcon
  have hRsq_low : (71 / 10 * P) ^ 2 < R ^ 2 := pow_lt_pow_left₀ hR (by positivity) two_ne_zero
  have hA0 : 0 ≤ 9 * P + v - u := by linarith
  have hA1 : 0 ≤ 171 / 25 * P - (9 * P + v - u) := by linarith
  linarith [mul_nonneg hA0 hA1, mul_nonneg hA1 hP.le, mul_nonneg (sub_nonneg.2 hu9.le) hv0,
    mul_nonneg (sub_nonneg.2 hv) hP.le, mul_pos hP hP]

/-- An estimate for the box of the bridge: if `R² = (9P + v - u)² + 4uv` with `0 ≤ v ≤ 9P/100` and
`19P/100 < u < 9P/4`, then `R < 19P/2`. -/
private theorem box_radius_lt (hP : 0 < P) (hv0 : 0 ≤ v) (hv : v ≤ 9 / 100 * P)
    (hu : u < 9 / 4 * P) (hu' : 19 / 100 * P < u)
    (hRsq : R ^ 2 = (9 * P + v - u) ^ 2 + 4 * (u * v)) : R < 19 / 2 * P := by
  refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
  have hA0 : 0 ≤ 9 * P + v - u := by linarith
  have hA1 : 0 ≤ 89 / 10 * P - (9 * P + v - u) := by linarith
  linarith [mul_nonneg hA0 hA1, mul_nonneg hA1 hP.le, mul_nonneg (sub_nonneg.2 hu.le) hv0,
    mul_nonneg (sub_nonneg.2 hv) hP.le, mul_pos hP hP]

/-- An estimate for the box of the bridge: if `R² = (9P + v - u)² + 4uv` with `0 ≤ v ≤ 9P/100`,
`u < P/5` and `u - v = R c + 9P`, then `1 + c ≤ 1/500`. -/
private theorem box_angle (hP : 0 < P) (hv0 : 0 ≤ v) (hv : v ≤ 9 / 100 * P)
    (hu : u < 1 / 5 * P) (hR : 0 < R) (hRsq : R ^ 2 = (9 * P + v - u) ^ 2 + 4 * (u * v))
    (hc : u - v = R * c + 9 * P) : 1 + c ≤ 1 / 500 := by
  have hA0 : 0 ≤ 9 * P + v - u - 44 / 5 * P := by linarith
  have hA1 : 0 ≤ 9 * P + v - u := by linarith
  have h499 : 499 * R ≤ 500 * (9 * P + v - u) := by
    refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 ?_
    linarith [mul_nonneg hA0 hA1, mul_nonneg hA0 hP.le, mul_nonneg (sub_nonneg.2 hu.le) hv0,
      mul_nonneg (sub_nonneg.2 hv) hP.le, mul_pos hP hP]
  have h5 : R * (1 + c) ≤ R * (1 / 500) := by linarith
  exact le_of_mul_le_mul_left h5 hR

end Box

/-- The box of the bridge, for a point `X + i Y` of the two-centre coordinates with the
focal distance `3ρ`: between the inner and the outer radius of the ovals, the points with
`|Y| ≤ 3/10 ρ` and `|X| < 3ρ` have `||X| - 9/20 ρ| ≤ 3/800 ρ`. -/
theorem abs_sub_le_of_ovalInner_le (hg : 2 ≤ g) {s R X Y : ℝ} (hR1 : ovalInner g s ≤ R)
    (hR2 : R ≤ ovalOuter g s)
    (hW : (⟨X, Y⟩ : ℂ) ^ 2 = (R : ℂ) * Complex.exp (((2 * Real.pi * s : ℝ) : ℂ) * Complex.I) +
      ((3 * holeRadius g : ℝ) : ℂ) ^ 2)
    (hy : |Y| ≤ 3 / 10 * holeRadius g) (hx : |X| < 3 * holeRadius g) :
    |(|X|) - 9 / 20 * holeRadius g| ≤ 3 / 800 * holeRadius g := by
  have hρ := holeRadius_pos (by omega : 0 < g)
  have hP : 0 < holeRadius g ^ 2 := by positivity
  have hr := isStarRadii_ovalInner_ovalOuter hg
  obtain ⟨h1, h2⟩ := re_sq_sub_im_sq_and_of_sq_eq hW
  simp only at h1 h2
  have hRlow : 71 / 10 * holeRadius g ^ 2 < R := lt_of_lt_of_le (hr.lower_lt 0 s) hR1
  have hRpos : 0 < R := lt_trans (by positivity) hRlow
  have hRsq : R ^ 2 = (9 * holeRadius g ^ 2 + Y ^ 2 - X ^ 2) ^ 2 + 4 * (X ^ 2 * Y ^ 2) := by
    have hcs := Real.sin_sq_add_cos_sq (2 * Real.pi * s)
    linear_combination (9 * holeRadius g ^ 2 + Y ^ 2 - X ^ 2 -
      R * Real.cos (2 * Real.pi * s)) * h1 - (2 * X * Y + R * Real.sin (2 * Real.pi * s)) * h2 -
        R ^ 2 * hcs
  have hc : X ^ 2 - Y ^ 2 = R * Real.cos (2 * Real.pi * s) + 9 * holeRadius g ^ 2 := by
    rw [h1]
    ring
  have hv : Y ^ 2 ≤ 9 / 100 * holeRadius g ^ 2 := by
    have := sq_le_sq' (abs_le.1 hy).1 (abs_le.1 hy).2
    linarith
  have hu9 : X ^ 2 < 9 * holeRadius g ^ 2 := by
    have := sq_lt_sq' (abs_lt.1 hx).1 (abs_lt.1 hx).2
    linarith
  have hu := box_near hP (sq_nonneg Y) hv hu9 hRlow hRsq
  have hn : Complex.normSq (⟨X, Y⟩ : ℂ) ≤ (3 * holeRadius g) ^ 2 := by
    rw [Complex.normSq_mk]
    linarith
  have hr' := (normSq_le_sq_iff hRpos hW).1 hn
  rw [abs_sub_le_iff]
  constructor
  · -- the points beyond the strips have radii below the inner radius
    by_contra hcon
    rw [not_le] at hcon
    have hXgt : 363 / 800 * holeRadius g < |X| := by linarith
    have hu' : 19 / 100 * holeRadius g ^ 2 < X ^ 2 := by
      have h3 : (363 / 800 * holeRadius g) ^ 2 < |X| ^ 2 :=
        pow_lt_pow_left₀ hXgt (by positivity) two_ne_zero
      rw [sq_abs] at h3
      linarith
    have hR19 := box_radius_lt hP (sq_nonneg Y) hv hu hu' hRsq
    have h3 := mix_lt_mix (ovalCut_nonneg s) (ovalCut_le_one s) hR19 (V := R)
      (V' := vertRadius (3 * holeRadius g) (363 / 800 * holeRadius g) (2 * Real.pi * s))
      fun hχ => by
        obtain ⟨hα, hsin⟩ := cos_neg_and_sq_mul_sin_sq_lt_of_ovalCut hρ hχ
          (show (351 / 800 : ℝ) ≤ 363 / 800 by norm_num)
        by_contra hle
        rw [not_lt] at hle
        have h4 := (abs_re_le_iff_vertRadius_le (by positivity) (by linarith) hα hsin hRpos
          hr' hW).2 hle
        simp only at h4
        linarith
    rw [ovalInner] at hR1
    linarith
  · -- the points before the strips have radii above the outer radius
    by_contra hcon
    rw [not_le] at hcon
    have hXlt : |X| < 357 / 800 * holeRadius g := by linarith
    have hu' : X ^ 2 < 1 / 5 * holeRadius g ^ 2 := by
      have h3 : |X| ^ 2 < (357 / 800 * holeRadius g) ^ 2 :=
        pow_lt_pow_left₀ hXlt (abs_nonneg _) two_ne_zero
      rw [sq_abs] at h3
      linarith
    have hcos := box_angle hP (sq_nonneg Y) hv hu' hRpos hRsq hc
    have hRV : R ≤ vertRadius (3 * holeRadius g) (357 / 800 * holeRadius g)
        (2 * Real.pi * s) := by
      rw [ovalOuter, ovalCut_of_le hcos] at hR2
      simpa using hR2
    obtain ⟨hα, hsin⟩ := cos_neg_and_sq_mul_sin_sq_lt hρ
      (show 1 + Real.cos (2 * Real.pi * s) < 1 / 100 by linarith)
      (show (351 / 800 : ℝ) ≤ 357 / 800 by norm_num)
    have h4 := le_abs_re_of_le_vertRadius (by positivity) (by linarith) hα hsin hRpos hRV hW
    simp only at h4
    linarith

/-- **The box of the bridge.**  The points of the ovals over the rectangle `|y| ≤ 1 / (10 g)`,
`|x - x₀| < 1 / g` lie in the two vertical strips `||x - x₀| - 3 / (20 g)| ≤ 1 / (800 g)`. -/
theorem abs_sub_le_of_mem_bandSet_ovalBand (hg : 2 ≤ g) {z : ℂ} (hz : z ∈ bandSet (ovalBand g))
    (hy : |z.im| ≤ 1 / (10 * g)) (hx : |z.re - neckCentre g| < 1 / g) :
    |(|z.re - neckCentre g|) - 3 / (20 * g)| ≤ 1 / (800 * g) := by
  have hg0 : (0 : ℝ) < g := by exact_mod_cast (by omega : 0 < g)
  have e1 : (1 : ℝ) / (10 * g) = 3 / 10 * holeRadius g := by
    unfold holeRadius
    field_simp
  have e2 : (1 : ℝ) / g = 3 * holeRadius g := by
    unfold holeRadius
    field_simp
  have e3 : (3 : ℝ) / (20 * g) = 9 / 20 * holeRadius g := by
    unfold holeRadius
    field_simp
    norm_num
  have e4 : (1 : ℝ) / (800 * g) = 3 / 800 * holeRadius g := by
    unfold holeRadius
    field_simp
  rw [e1] at hy
  rw [e2] at hx
  rw [e3, e4]
  rw [bandSet_ovalBand hg, mem_iUnion] at hz
  obtain ⟨i, s, R, hR1, hR2, rfl⟩ := hz
  have he : (2 * ((i : ℕ) : ℝ) - 1) ^ 2 = 1 := by
    fin_cases i <;> norm_num
  have hW := ovalChart_sub_sq_exp (neckCentre g : ℂ) (3 * holeRadius g) he s R
  obtain ⟨X, Y, hXY⟩ : ∃ X Y : ℝ,
      ovalChart (neckCentre g) (3 * holeRadius g) (2 * (i : ℝ) - 1) (s, R) - (neckCentre g : ℂ)
        = ⟨X, Y⟩ := ⟨_, _, (Complex.eta _).symm⟩
  have hre : (ovalChart (neckCentre g) (3 * holeRadius g) (2 * (i : ℝ) - 1) (s, R)).re -
      neckCentre g = X := by
    have := congrArg Complex.re hXY
    simpa using this
  have him : (ovalChart (neckCentre g) (3 * holeRadius g) (2 * (i : ℝ) - 1) (s, R)).im = Y := by
    have := congrArg Complex.im hXY
    simpa using this
  rw [hre] at hx ⊢
  rw [him] at hy
  rw [hXY] at hW
  exact abs_sub_le_of_ovalInner_le hg hR1 hR2 hW hy hx

/-! ### The isotopy -/

/-- The annuli between the curves of the radii `36/5 ρ²` and `42/5 ρ²` of the oval charts lie
in the region of the ovals. -/
theorem isStarRadii_bridgeCassini (hg : 2 ≤ g) :
    IsStarRadii (fun (_ : Fin 2) (_ : ℝ) => 71 / 10 * holeRadius g ^ 2) (fun _ => ovalUpper g)
      (fun _ _ => 36 / 5 * holeRadius g ^ 2) fun _ _ => 42 / 5 * holeRadius g ^ 2 := by
  have hρ2 : 0 < holeRadius g ^ 2 := pow_pos (holeRadius_pos (by omega : 0 < g)) 2
  exact isStarRadii_const (fun _ _ => by linarith) (fun _ => by linarith)
    fun _ s => lt_trans (by linarith) (lt_ovalUpper hg s)

/-- **The ovals are isotopic to the Cassini annuli.**  Let `U` be an open subset of `ℝ³`
containing the standard surface of genus `g ≥ 2`.  A framed link of `U` that is the lift to
the upper sheet of the annuli between the curves of the radii `36/5 ρ²` and `42/5 ρ²` of the
oval charts about the centres of the holes `0` and `1` is joined by an isotopy of bands of `U`
to every framed link of `U` that is the lift of the two ovals. -/
theorem bandIsotopic_cassini_ovalBand (hg : 2 ≤ g)
    {U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))}
    (hU : Surface.standard g ⊆ (U : Set (EuclideanSpace ℝ (Fin 3))))
    {N N' : FramedLink (𝓡 3) U}
    (hN : Subtype.val '' (N : Set U) = sheet g 1 '' ⋃ i : Fin 2,
      chartAnnulus (ovalChart (neckCentre g) (3 * holeRadius g) (2 * (i : ℝ) - 1))
        (fun _ => 36 / 5 * holeRadius g ^ 2) fun _ => 42 / 5 * holeRadius g ^ 2)
    (hN' : Subtype.val '' (N' : Set U) = sheet g 1 '' bandSet (ovalBand g)) :
    N.BandIsotopic N' := by
  refine bandIsotopic_sheet_chartAnnulus (isChartRegion_bridgeOvals hg)
    (isStarRadii_bridgeCassini hg) (isStarRadii_ovalInner_ovalOuter hg)
    (fun i _ s R h1 h2 => ovalChart_mem_sheetRegion hg i h1 h2)
    (fun i _ s R h1 h2 => sheet_mem_of_standard_subset hU (ovalChart_mem_sheetRegion hg i h1 h2))
    hN ?_
  rw [hN', bandSet_ovalBand hg]

/-- **The annuli of `v` are isotopic to the ovals.**  Let `U` be an open subset of `ℝ³`
containing the standard surface of genus `g ≥ 2`.  A framed link of `U` that is the lift to
the upper sheet of the round annuli of `v`, about the centres of the holes `0` and `1`, is
isotopic in `U` to every framed link of `U` that is the lift of the two ovals. -/
theorem isotopicB_holeAnnuli_ovalBand (hg : 2 ≤ g)
    {U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))}
    (hU : Surface.standard g ⊆ (U : Set (EuclideanSpace ℝ (Fin 3))))
    {N N' : FramedLink (𝓡 3) U}
    (hN : Subtype.val '' (N : Set U) = sheet g 1 '' holeAnnuli g)
    (hN' : Subtype.val '' (N' : Set U) = sheet g 1 '' bandSet (ovalBand g)) :
    N.IsotopicB N' := by
  have hreg := isChartRegion_bridgeOvals hg
  have hr := isStarRadii_bridgeCassini hg
  have hF := isBandRadius_radiusBand hreg.contDiff_lower hreg.contDiff_upper
    hreg.periodic_lower hreg.periodic_upper hr
  obtain ⟨M, hM⟩ := exists_framedLink_opens_sheet_chart hreg hF (u := 0) ⟨le_rfl, zero_le_one⟩
    (fun i s R h1 h2 => ovalChart_mem_sheetRegion hg i h1 h2) (U := U)
    (fun i s R h1 h2 => sheet_mem_of_standard_subset hU (ovalChart_mem_sheetRegion hg i h1 h2))
  rw [← hF.bandSet_chartBand, hr.bandSet_chartBand hreg.contDiff_lower hreg.contDiff_upper
    hreg.periodic_lower hreg.periodic_upper] at hM
  exact Relation.EqvGen.trans _ _ _ (bandIsotopic_holeAnnuli_cassini hg hU hN hM).isotopic
    (bandIsotopic_cassini_ovalBand hg hU hM hN').isotopic

end Surface.StandardModel
