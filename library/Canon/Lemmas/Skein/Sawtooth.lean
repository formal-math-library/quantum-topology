/-
A smooth sawtooth, and plane curves that it unfolds.
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.DerivativeTest

/-!
# A smooth sawtooth

For `0 < r < 1` the function `s ↦ -r sin (2π s) / (1 - r cos (2π s))` of period `1` decreases on
the short interval where `cos (2π s) > r` and increases on the rest of the period.  If a periodic
function `h` has a single nondegenerate lowest point `s₀` in each period, then for `r` close to
`1` the closed plane curve `s ↦ (sawtooth r (s - s₀), h s)` is embedded: the sawtooth sweeps back
only near the lowest point of `h`, below the rest of the curve.

## Main definitions and results

* `Skein.sawtooth r`: the sawtooth.
* `Skein.exists_sawtooth_injective`: the curve `(sawtooth r (s - s₀), h s)` is injective modulo
  the period and has nowhere vanishing velocity, for a suitable `r`.
* `Skein.sawtooth_eq_imp`: the curve `(cos (2π s), sawtooth r s)` is injective modulo the period.
-/

open Real
open scoped ContDiff

noncomputable section

namespace Skein

/-- The smooth sawtooth of parameter `r`: the function `s ↦ -r sin (2π s) / (1 - r cos (2π s))`
of period `1`.  For `0 < r < 1` it is strictly decreasing where `cos (2π s) > r`, a short
interval about the integers when `r` is close to `1`, and strictly increasing where
`cos (2π s) < r`. -/
def sawtooth (r s : ℝ) : ℝ :=
  -(r * sin (2 * Real.pi * s)) / (1 - r * cos (2 * Real.pi * s))

/-- The denominator of the sawtooth is at least `1 - r`. -/
theorem one_sub_le_sawtooth_denom {r : ℝ} (h0 : 0 ≤ r) (s : ℝ) :
    1 - r ≤ 1 - r * cos (2 * Real.pi * s) := by
  have := mul_le_of_le_one_right h0 (Real.cos_le_one (2 * Real.pi * s))
  linarith

/-- The denominator of the sawtooth is positive. -/
theorem sawtooth_denom_pos {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) (s : ℝ) :
    0 < 1 - r * cos (2 * Real.pi * s) := by
  have := one_sub_le_sawtooth_denom h0 s
  linarith

/-- The sawtooth is smooth. -/
theorem contDiff_sawtooth {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) : ContDiff ℝ ∞ (sawtooth r) := by
  have hθ : ContDiff ℝ ∞ fun s : ℝ => 2 * Real.pi * s := contDiff_const.mul contDiff_id
  exact ContDiff.div (contDiff_const.mul (Real.contDiff_sin.comp hθ)).neg
    (contDiff_const.sub (contDiff_const.mul (Real.contDiff_cos.comp hθ)))
    fun s => (sawtooth_denom_pos h0 h1 s).ne'

/-- The sawtooth has period `1`. -/
theorem sawtooth_add_one (r s : ℝ) : sawtooth r (s + 1) = sawtooth r s := by
  unfold sawtooth
  rw [mul_add, mul_one, Real.sin_add_two_pi, Real.cos_add_two_pi]

/-- The sawtooth is invariant under integer translations. -/
theorem sawtooth_add_int (r s : ℝ) (k : ℤ) : sawtooth r (s + k) = sawtooth r s := by
  unfold sawtooth
  have h : 2 * Real.pi * (s + k) = 2 * Real.pi * s + k * (2 * Real.pi) := by ring
  rw [h, Real.sin_add_int_mul_two_pi, Real.cos_add_int_mul_two_pi]

/-- The sawtooth is bounded by `r / (1 - r)`. -/
theorem abs_sawtooth_le {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) (s : ℝ) :
    |sawtooth r s| ≤ r / (1 - r) := by
  have hD := sawtooth_denom_pos h0 h1 s
  unfold sawtooth
  rw [abs_div, abs_of_pos hD, abs_neg, abs_mul, abs_of_nonneg h0]
  exact div_le_div₀ h0 (mul_le_of_le_one_right h0 (Real.abs_sin_le_one _)) (by linarith)
    (one_sub_le_sawtooth_denom h0 s)

/-- The sawtooth is negative where the sine is positive. -/
theorem sawtooth_neg_of_sin_pos {r : ℝ} (h0 : 0 < r) (h1 : r < 1) {s : ℝ}
    (h : 0 < sin (2 * Real.pi * s)) : sawtooth r s < 0 :=
  div_neg_of_neg_of_pos (neg_neg_of_pos (mul_pos h0 h)) (sawtooth_denom_pos h0.le h1 s)

/-- The sawtooth is positive where the sine is negative. -/
theorem sawtooth_pos_of_sin_neg {r : ℝ} (h0 : 0 < r) (h1 : r < 1) {s : ℝ}
    (h : sin (2 * Real.pi * s) < 0) : 0 < sawtooth r s :=
  div_pos (neg_pos.mpr (mul_neg_of_pos_of_neg h0 h)) (sawtooth_denom_pos h0.le h1 s)

/-- The closed curve `s ↦ (cos (2π s), sawtooth r s)` is injective modulo its period: the
sawtooth recovers the sine. -/
theorem sawtooth_eq_imp {r : ℝ} (h0 : 0 < r) (h1 : r < 1) {s s' : ℝ}
    (hc : cos (2 * Real.pi * s) = cos (2 * Real.pi * s')) (h : sawtooth r s = sawtooth r s') :
    ∃ k : ℤ, s' = s + k := by
  have hD := sawtooth_denom_pos h0.le h1 s
  have hsin : sin (2 * Real.pi * s) = sin (2 * Real.pi * s') := by
    unfold sawtooth at h
    rw [← hc, div_left_inj' hD.ne'] at h
    exact mul_left_cancel₀ h0.ne' (neg_injective h)
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp (Real.Angle.cos_sin_inj hc hsin)
  refine ⟨-k, ?_⟩
  have hpi := Real.pi_pos
  have h2 : 2 * Real.pi * (s' - (s + ((-k : ℤ) : ℝ))) = 0 := by
    push_cast
    linarith
  have h3 := (mul_eq_zero.mp h2).resolve_left (by positivity)
  linarith

/-- The derivative of the sawtooth. -/
theorem hasDerivAt_sawtooth {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) (s : ℝ) :
    HasDerivAt (sawtooth r)
      (-(2 * Real.pi * r * (cos (2 * Real.pi * s) - r)) / (1 - r * cos (2 * Real.pi * s)) ^ 2)
      s := by
  have hD := sawtooth_denom_pos h0 h1 s
  have hθ : HasDerivAt (fun s : ℝ => 2 * Real.pi * s) (2 * Real.pi) s := by
    simpa using (hasDerivAt_id s).const_mul (2 * Real.pi)
  have hsin := (Real.hasDerivAt_sin (2 * Real.pi * s)).comp s hθ
  have hcos := (Real.hasDerivAt_cos (2 * Real.pi * s)).comp s hθ
  have h := ((hsin.const_mul r).neg).div ((hcos.const_mul r).const_sub 1) hD.ne'
  refine (h.congr_deriv ?_ : HasDerivAt (sawtooth r) _ s)
  simp only [Function.comp_apply, Pi.neg_apply]
  rw [div_left_inj' (pow_ne_zero 2 hD.ne')]
  linear_combination (2 * Real.pi * r ^ 2) * Real.sin_sq_add_cos_sq (2 * Real.pi * s)

/-- The sawtooth decreases where the cosine is larger than `r`. -/
theorem deriv_sawtooth_neg {r : ℝ} (h0 : 0 < r) (h1 : r < 1) {s : ℝ}
    (h : r < cos (2 * Real.pi * s)) : deriv (sawtooth r) s < 0 := by
  rw [(hasDerivAt_sawtooth h0.le h1 s).deriv]
  exact div_neg_of_neg_of_pos
    (neg_neg_of_pos (mul_pos (mul_pos (by positivity) h0) (sub_pos.mpr h)))
    (pow_pos (sawtooth_denom_pos h0.le h1 s) 2)

/-- The sawtooth increases where the cosine is smaller than `r`. -/
theorem deriv_sawtooth_pos {r : ℝ} (h0 : 0 < r) (h1 : r < 1) {s : ℝ}
    (h : cos (2 * Real.pi * s) < r) : 0 < deriv (sawtooth r) s := by
  rw [(hasDerivAt_sawtooth h0.le h1 s).deriv]
  exact div_pos
    (neg_pos.mpr (mul_neg_of_pos_of_neg (mul_pos (by positivity) h0) (sub_neg.mpr h)))
    (pow_pos (sawtooth_denom_pos h0.le h1 s) 2)

/-- The derivative of the sawtooth vanishes exactly where the cosine is `r`. -/
theorem deriv_sawtooth_eq_zero_iff {r : ℝ} (h0 : 0 < r) (h1 : r < 1) {s : ℝ} :
    deriv (sawtooth r) s = 0 ↔ cos (2 * Real.pi * s) = r := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rcases lt_trichotomy (cos (2 * Real.pi * s)) r with hlt | heq | hgt
    · exact absurd h (deriv_sawtooth_pos h0 h1 hlt).ne'
    · exact heq
    · exact absurd h (deriv_sawtooth_neg h0 h1 hgt).ne
  · rw [(hasDerivAt_sawtooth h0.le h1 s).deriv, h, sub_self, mul_zero, neg_zero, zero_div]

/-- Where the sine vanishes the sawtooth has nonzero derivative; so the velocity of the curve
`s ↦ (cos (2π s), sawtooth r s)` vanishes nowhere. -/
theorem deriv_sawtooth_ne_zero {r : ℝ} (h0 : 0 < r) (h1 : r < 1) {s : ℝ}
    (h : sin (2 * Real.pi * s) = 0) : deriv (sawtooth r) s ≠ 0 := by
  intro hd
  have hc := (deriv_sawtooth_eq_zero_iff h0 h1).mp hd
  have := Real.sin_sq_add_cos_sq (2 * Real.pi * s)
  rw [h, hc] at this
  nlinarith

/-- The cosine of `2π s` is larger than that of `2π δ` for `|s| < δ ≤ 1/2`. -/
theorem cos_two_pi_mul_lt_cos_of_abs_lt {δ s : ℝ} (hδ : δ ≤ 1 / 2) (hs : |s| < δ) :
    cos (2 * Real.pi * δ) < cos (2 * Real.pi * s) := by
  have hpi := Real.pi_pos
  rw [← Real.cos_abs (2 * Real.pi * s)]
  have h1 : |2 * Real.pi * s| = 2 * Real.pi * |s| := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
  rw [h1]
  refine Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) ?_ ?_
  · nlinarith
  · exact mul_lt_mul_of_pos_left hs (by positivity)

/-- The cosine of `2π s` is smaller than that of `2π δ` for `0 ≤ δ < s < 1 - δ`. -/
theorem cos_two_pi_mul_lt_cos_of_lt {δ s : ℝ} (hδ : 0 ≤ δ) (hs : δ < s) (hs' : s < 1 - δ) :
    cos (2 * Real.pi * s) < cos (2 * Real.pi * δ) := by
  have hpi := Real.pi_pos
  rcases le_or_gt s (1 / 2) with h | h
  · refine Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) ?_ ?_
    · nlinarith
    · exact mul_lt_mul_of_pos_left hs (by positivity)
  · have e : cos (2 * Real.pi * s) = cos (2 * Real.pi * (1 - s)) := by
      rw [mul_sub, mul_one, Real.cos_two_pi_sub]
    rw [e]
    refine Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) ?_ ?_
    · nlinarith
    · exact mul_lt_mul_of_pos_left (by linarith) (by positivity)

/-- The sawtooth is negative on the first half of the period. -/
theorem sawtooth_neg_of_pos_of_lt {r : ℝ} (h0 : 0 < r) (h1 : r < 1) {s : ℝ} (hs : 0 < s)
    (hs' : s < 1 / 2) : sawtooth r s < 0 := by
  have hpi := Real.pi_pos
  exact sawtooth_neg_of_sin_pos h0 h1 (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith))

/-- The sawtooth is positive on the second half of the period. -/
theorem sawtooth_pos_of_neg_of_lt {r : ℝ} (h0 : 0 < r) (h1 : r < 1) {s : ℝ} (hs : s < 0)
    (hs' : -(1 / 2) < s) : 0 < sawtooth r s := by
  have hpi := Real.pi_pos
  exact sawtooth_pos_of_sin_neg h0 h1
    (Real.sin_neg_of_neg_of_neg_pi_lt (by nlinarith) (by nlinarith))

/-- The case `s₀ = 0` of `Skein.exists_sawtooth_injective`. -/
theorem exists_sawtooth_injective_zero {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h)
    (hp : ∀ s, h (s + 1) = h s) (hmin : ∀ s, h 0 ≤ h s)
    (huniq : ∀ s, h s = h 0 → ∃ k : ℤ, s = k) (hpos : 0 < deriv (deriv h) 0) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧
      (∀ s s', sawtooth r s = sawtooth r s' → h s = h s' → ∃ k : ℤ, s' = s + k) ∧
      ∀ s, deriv (sawtooth r) s = 0 → deriv h s ≠ 0 := by
  have hpi := Real.pi_pos
  -- periodicity of `h` and of its derivative
  have hint : ∀ (s : ℝ) (k : ℤ), h (s + k) = h s := fun s k => by
    have := (Function.Periodic.int_mul (show Function.Periodic h 1 from hp) k) s
    simpa using this
  have hdint : ∀ (s : ℝ) (k : ℤ), deriv h (s + k) = deriv h s := fun s k => by
    rw [← deriv_comp_add_const h (k : ℝ) s]
    exact congrArg (fun f => deriv f s) (funext fun x => hint x k)
  -- the sign of the derivative of `h` near its lowest point
  have hd0 : deriv h 0 = 0 := IsLocalMin.deriv_eq_zero (Filter.Eventually.of_forall hmin)
  obtain ⟨ε, hε, hsign⟩ := Metric.eventually_nhds_iff.mp
    (eventually_nhdsWithin_sign_eq_of_deriv_pos hpos hd0)
  obtain ⟨ρ, hρ0, hρ4, hρε⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 / 4 ∧ ρ < ε :=
    ⟨min (ε / 2) (1 / 4), by positivity, min_le_right _ _,
      lt_of_le_of_lt (min_le_left _ _) (by linarith)⟩
  have hdpos : ∀ t, 0 < t → t ≤ ρ → 0 < deriv h t := fun t ht ht' => by
    have h1 := hsign (y := t) (by rw [Real.dist_eq, sub_zero, abs_of_pos ht]; linarith)
    rw [sub_zero, sign_pos ht] at h1
    exact sign_eq_one_iff.mp h1
  have hdneg : ∀ t, -ρ ≤ t → t < 0 → deriv h t < 0 := fun t ht ht' => by
    have h1 := hsign (y := t) (by rw [Real.dist_eq, sub_zero, abs_of_neg ht']; linarith)
    rw [sub_zero, sign_neg ht'] at h1
    exact sign_eq_neg_one_iff.mp h1
  have hmono : StrictMonoOn h (Set.Icc 0 ρ) :=
    strictMonoOn_of_deriv_pos (convex_Icc 0 ρ) hh.continuous.continuousOn fun x hx => by
      rw [interior_Icc] at hx
      exact hdpos x hx.1 hx.2.le
  have hanti : StrictAntiOn h (Set.Icc (-ρ) 0) :=
    strictAntiOn_of_deriv_neg (convex_Icc (-ρ) 0) hh.continuous.continuousOn fun x hx => by
      rw [interior_Icc] at hx
      exact hdneg x hx.1.le hx.2
  -- the height of `h` away from its lowest point
  obtain ⟨x, hx, hxmin⟩ := (isCompact_Icc : IsCompact (Set.Icc ρ (1 - ρ))).exists_isMinOn
    (Set.nonempty_Icc.mpr (by linarith)) hh.continuous.continuousOn
  have hx0 : h 0 < h x := by
    refine lt_of_le_of_ne (hmin x) fun heq => ?_
    obtain ⟨k, hk⟩ := huniq x heq.symm
    have h1 : (0 : ℝ) < k := by rw [← hk]; linarith [hx.1]
    have h2 : (k : ℝ) < 1 := by rw [← hk]; linarith [hx.2]
    have h3 : (0 : ℤ) < k := by exact_mod_cast h1
    have h4 : k < 1 := by exact_mod_cast h2
    omega
  have hc : ∀ s ∈ Set.Icc ρ (1 - ρ), h x ≤ h s := fun s hs => hxmin hs
  obtain ⟨δ₁, hδ₁, hnear⟩ := Metric.eventually_nhds_iff.mp
    ((hh.continuous.tendsto 0).eventually_lt_const hx0)
  obtain ⟨δ, hδ0, hδρ, hδ₁'⟩ : ∃ δ : ℝ, 0 < δ ∧ δ < ρ ∧ δ < δ₁ :=
    ⟨min δ₁ ρ / 2, by positivity, by linarith [min_le_right δ₁ ρ], by linarith [min_le_left δ₁ ρ]⟩
  have hlow : ∀ t, |t| ≤ δ → h t < h x := fun t ht =>
    hnear (y := t) (by rw [Real.dist_eq, sub_zero]; linarith)
  -- the parameter of the sawtooth
  have hr0 : 0 < cos (2 * Real.pi * δ) :=
    Real.cos_pos_of_mem_Ioo ⟨by nlinarith, by nlinarith⟩
  have hr1 : cos (2 * Real.pi * δ) < 1 := by
    have := Real.cos_lt_cos_of_nonneg_of_le_pi (le_refl 0)
      (by nlinarith : 2 * Real.pi * δ ≤ Real.pi) (by positivity : (0 : ℝ) < 2 * Real.pi * δ)
    rwa [Real.cos_zero] at this
  refine ⟨cos (2 * Real.pi * δ), hr0, hr1, ?_, ?_⟩
  · -- injectivity
    set g := sawtooth (cos (2 * Real.pi * δ)) with hg
    have hgA : StrictAntiOn g (Set.Icc (-δ) δ) :=
      strictAntiOn_of_deriv_neg (convex_Icc (-δ) δ)
        (contDiff_sawtooth hr0.le hr1).continuous.continuousOn fun y hy => by
          rw [interior_Icc] at hy
          exact deriv_sawtooth_neg hr0 hr1
            (cos_two_pi_mul_lt_cos_of_abs_lt (by linarith) (abs_lt.mpr ⟨hy.1, hy.2⟩))
    have hgM : StrictMonoOn g (Set.Icc δ (1 - δ)) :=
      strictMonoOn_of_deriv_pos (convex_Icc δ (1 - δ))
        (contDiff_sawtooth hr0.le hr1).continuous.continuousOn fun y hy => by
          rw [interior_Icc] at hy
          exact deriv_sawtooth_pos hr0 hr1 (cos_two_pi_mul_lt_cos_of_lt hδ0.le hy.1 hy.2)
    -- the two branches of the sawtooth do not meet on the curve
    have hcross : ∀ σ σ' : ℝ, -δ ≤ σ' → σ' < δ → δ < σ → σ < 1 - δ → g σ = g σ' →
        h σ = h σ' → False := by
      intro σ σ' h1 h2 h3 h4 hgσ hhσ
      have hσ'low : h σ' < h x := hlow σ' (abs_le.mpr ⟨h1, h2.le⟩)
      have hσ : σ < ρ ∨ 1 - ρ < σ := by
        by_contra hcon
        push Not at hcon
        have := hc σ ⟨hcon.1, hcon.2⟩
        linarith
      rcases hσ with hσ | hσ
      · rcases le_or_gt 0 σ' with h5 | h5
        · have := hmono ⟨h5, by linarith⟩ ⟨by linarith, hσ.le⟩ (by linarith : σ' < σ)
          linarith
        · have := sawtooth_pos_of_neg_of_lt hr0 hr1 h5 (by linarith : -(1 / 2) < σ')
          have := sawtooth_neg_of_pos_of_lt hr0 hr1 (by linarith : 0 < σ) (by linarith)
          linarith
      · have hgτ : g (σ - 1) = g σ := by
          have := sawtooth_add_one (cos (2 * Real.pi * δ)) (σ - 1)
          rw [sub_add_cancel] at this
          exact this.symm
        have hhτ : h (σ - 1) = h σ := by
          have := hp (σ - 1)
          rw [sub_add_cancel] at this
          exact this.symm
        rcases lt_or_ge 0 σ' with h5 | h5
        · have := sawtooth_neg_of_pos_of_lt hr0 hr1 h5 (by linarith : σ' < 1 / 2)
          have := sawtooth_pos_of_neg_of_lt hr0 hr1 (by linarith : σ - 1 < 0)
            (by linarith : -(1 / 2) < σ - 1)
          linarith
        · have := hanti ⟨by linarith, by linarith⟩ ⟨by linarith, h5⟩ (by linarith : σ - 1 < σ')
          linarith
    intro s s' hgs hhs
    -- representatives in `[-δ, 1 - δ)`
    have hrep : ∀ t : ℝ, -δ ≤ t - ⌊t + δ⌋ ∧ t - ⌊t + δ⌋ < 1 - δ ∧
        g (t - ⌊t + δ⌋) = g t ∧ h (t - ⌊t + δ⌋) = h t := fun t => by
      refine ⟨by linarith [Int.floor_le (t + δ)], by linarith [Int.lt_floor_add_one (t + δ)],
        ?_, ?_⟩
      · have := sawtooth_add_int (cos (2 * Real.pi * δ)) t (-⌊t + δ⌋)
        rw [Int.cast_neg, ← sub_eq_add_neg] at this
        exact this
      · have := hint t (-⌊t + δ⌋)
        rw [Int.cast_neg, ← sub_eq_add_neg] at this
        exact this
    obtain ⟨a1, a2, a3, a4⟩ := hrep s
    obtain ⟨b1, b2, b3, b4⟩ := hrep s'
    have hgσ : g (s - ⌊s + δ⌋) = g (s' - ⌊s' + δ⌋) := by rw [a3, b3, hgs]
    have hhσ : h (s - ⌊s + δ⌋) = h (s' - ⌊s' + δ⌋) := by rw [a4, b4, hhs]
    have key : s - ⌊s + δ⌋ = s' - ⌊s' + δ⌋ := by
      rcases lt_trichotomy (s - ⌊s + δ⌋) δ with c1 | c1 | c1
      · rcases le_or_gt (s' - ⌊s' + δ⌋) δ with c2 | c2
        · exact hgA.injOn ⟨a1, c1.le⟩ ⟨b1, c2⟩ hgσ
        · exact (hcross _ _ a1 c1 c2 b2 hgσ.symm hhσ.symm).elim
      · rcases lt_or_ge (s' - ⌊s' + δ⌋) δ with c2 | c2
        · exact hgA.injOn ⟨a1, c1.le⟩ ⟨b1, c2.le⟩ hgσ
        · exact hgM.injOn ⟨c1.ge, a2.le⟩ ⟨c2, b2.le⟩ hgσ
      · rcases lt_or_ge (s' - ⌊s' + δ⌋) δ with c2 | c2
        · exact (hcross _ _ b1 c2 c1 a2 hgσ hhσ).elim
        · exact hgM.injOn ⟨c1.le, a2.le⟩ ⟨c2, b2.le⟩ hgσ
    refine ⟨⌊s' + δ⌋ - ⌊s + δ⌋, ?_⟩
    push_cast
    linarith
  · -- velocity
    intro s hs
    have hcos := (deriv_sawtooth_eq_zero_iff hr0 hr1).mp hs
    obtain ⟨k, hk | hk⟩ := Real.cos_eq_cos_iff.mp hcos
    · have e : δ = s + (k : ℝ) := by
        have h2 : 2 * Real.pi * (δ - (s + (k : ℝ))) = 0 := by linarith
        have h3 := (mul_eq_zero.mp h2).resolve_left (by positivity)
        linarith
      have h1 := hdint s k
      rw [← e] at h1
      rw [← h1]
      exact (hdpos δ hδ0 hδρ.le).ne'
    · have e : -δ = s + ((-k : ℤ) : ℝ) := by
        have h2 : 2 * Real.pi * (-δ - (s + ((-k : ℤ) : ℝ))) = 0 := by
          push_cast
          linarith
        have h3 := (mul_eq_zero.mp h2).resolve_left (by positivity)
        linarith
      have h1 := hdint s (-k)
      rw [← e] at h1
      rw [← h1]
      exact (hdneg (-δ) (by linarith) (by linarith)).ne

/-- **The sawtooth unfolds a periodic function with one nondegenerate lowest point.**  Let `h`
be a smooth function of period `1` whose minimum is attained exactly at the points `s₀ + k`,
`k ∈ ℤ`, and whose second derivative at `s₀` is positive.  Then for a suitable `0 < r < 1` the
closed plane curve `s ↦ (sawtooth r (s - s₀), h s)` is injective modulo the period, and its
velocity vanishes nowhere. -/
theorem exists_sawtooth_injective {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) (hp : ∀ s, h (s + 1) = h s)
    {s₀ : ℝ} (hmin : ∀ s, h s₀ ≤ h s) (huniq : ∀ s, h s = h s₀ → ∃ k : ℤ, s = s₀ + k)
    (hpos : 0 < deriv (deriv h) s₀) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧
      (∀ s s', sawtooth r (s - s₀) = sawtooth r (s' - s₀) → h s = h s' → ∃ k : ℤ, s' = s + k) ∧
      ∀ s, deriv (fun s => sawtooth r (s - s₀)) s = 0 → deriv h s ≠ 0 := by
  have hderiv : deriv (fun s => h (s + s₀)) = fun s => deriv h (s + s₀) :=
    funext fun s => deriv_comp_add_const h s₀ s
  obtain ⟨r, hr0, hr1, hinj, hvel⟩ := exists_sawtooth_injective_zero (h := fun s => h (s + s₀))
    (hh.comp (contDiff_id.add contDiff_const))
    (fun s => by rw [add_right_comm, hp])
    (fun s => by simpa using hmin (s + s₀))
    (fun s hs => by
      obtain ⟨k, hk⟩ := huniq (s + s₀) (by simpa using hs)
      exact ⟨k, by linarith⟩)
    (by rw [hderiv, deriv_comp_add_const, zero_add]; exact hpos)
  refine ⟨r, hr0, hr1, fun s s' hg hhs => ?_, fun s hs => ?_⟩
  · obtain ⟨k, hk⟩ := hinj (s - s₀) (s' - s₀) hg (by simpa using hhs)
    exact ⟨k, by linarith⟩
  · rw [deriv_comp_sub_const] at hs
    have := hvel (s - s₀) hs
    rw [hderiv] at this
    simpa only [sub_add_cancel] using this

end Skein
