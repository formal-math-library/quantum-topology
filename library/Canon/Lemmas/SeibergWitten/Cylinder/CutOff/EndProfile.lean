/-
The profile of a cylindrical end and profiles of long necks which agree with it.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.Stretch
import Canon.Lemmas.SeibergWitten.Cylinder.CutOff.Profile
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Profiles of an end

On both sides of `0` the profile `1 + b t / |t|`, with `b` the bump of the neck, makes the length
towards `0` infinite: `endCoord t = -log |t| - |t|` is an arclength for `|t| ≤ 1 / 4`.  The
profiles `cappedProfile n` are smooth on the whole line, give long necks and agree with it for
`1 / n ≤ |t|`.  A cut-off in the arclength of the end is then a smooth function on the line which
vanishes near `0` and whose derivative, divided by the profile, is small.

## Main definitions

* `SeibergWitten.Cylinder.endProfile`, `SeibergWitten.Cylinder.endCoord`: the end.
* `SeibergWitten.Cylinder.cappedProfile`: the profiles of the necks.

## Main results

* `SeibergWitten.Cylinder.cappedProfile_eq`: the agreement.
* `SeibergWitten.Cylinder.hasDerivAt_endCoord`: the arclength.
* `SeibergWitten.Cylinder.exists_endCutoff`: the cut-offs.
-/

open scoped ContDiff Topology
open Set Filter

noncomputable section

namespace SeibergWitten.Cylinder

/-- The profile of the end on both sides of `0`. -/
def endProfile (t : ℝ) : ℝ := 1 + neckBump t / |t|

/-- The arclength of the end near `0`, growing towards `0`. -/
def endCoord (t : ℝ) : ℝ := -Real.log t - |t|

/-- The profile of a neck: that of the end for `1 / n ≤ |t|`, capped nearer `0`. -/
def cappedProfile (n t : ℝ) : ℝ :=
  1 + neckBump t * (Real.smoothTransition (2 * n * |t| - 1) / |t|)

theorem one_le_endProfile (t : ℝ) : 1 ≤ endProfile t :=
  le_add_of_nonneg_right (div_nonneg neckBump.nonneg (abs_nonneg t))

theorem endProfile_of_half_le {t : ℝ} (ht : 1 / 2 ≤ |t|) : endProfile t = 1 := by
  rw [endProfile, neckBump.zero_of_le_dist (x := t) (le_of_le_of_eq ht (by simp)), zero_div,
    add_zero]

theorem contDiffAt_endProfile {t : ℝ} (ht : t ≠ 0) : ContDiffAt ℝ ∞ endProfile t :=
  contDiffAt_const.add (neckBump.contDiff.contDiffAt.div (contDiffAt_abs ht) (abs_ne_zero.2 ht))

/-- **The capped profile is that of the end away from the middle.** -/
theorem cappedProfile_eq {n t : ℝ} (hn : 0 < n) (ht : 1 / n ≤ |t|) :
    cappedProfile n t = endProfile t := by
  have h : 1 ≤ 2 * n * |t| - 1 := by
    have := mul_le_mul_of_nonneg_left ht hn.le
    rw [mul_one_div_cancel hn.ne'] at this
    linarith
  rw [cappedProfile, endProfile, Real.smoothTransition.one_of_one_le h, mul_one_div]

theorem one_le_cappedProfile (n t : ℝ) : 1 ≤ cappedProfile n t :=
  le_add_of_nonneg_right (mul_nonneg neckBump.nonneg
    (div_nonneg (Real.smoothTransition.nonneg _) (abs_nonneg t)))

theorem cappedProfile_of_half_le (n : ℝ) {t : ℝ} (ht : 1 / 2 ≤ |t|) : cappedProfile n t = 1 := by
  rw [cappedProfile, neckBump.zero_of_le_dist (x := t) (le_of_le_of_eq ht (by simp)), zero_mul,
    add_zero]

theorem contDiff_cappedProfile (n : ℝ) : ContDiff ℝ ∞ (cappedProfile n) := by
  refine contDiff_const.add (neckBump.contDiff.mul (contDiff_iff_contDiffAt.2 fun t => ?_))
  rcases eq_or_ne t 0 with rfl | ht
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    have hc : Continuous fun s : ℝ => 2 * n * |s| - 1 := by fun_prop
    filter_upwards [hc.continuousAt.eventually_lt continuousAt_const
      (show 2 * n * |(0 : ℝ)| - 1 < 0 by simp)] with s hs
    rw [Real.smoothTransition.zero_of_nonpos hs.le, zero_div]
  · exact (Real.smoothTransition.contDiff.contDiffAt.comp t
      ((contDiffAt_const.mul (contDiffAt_abs ht)).sub contDiffAt_const)).div (contDiffAt_abs ht)
      (abs_ne_zero.2 ht)

/-- **The arclength of the end**: its derivative is the profile up to sign where the bump is
one. -/
theorem hasDerivAt_endCoord {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt endCoord (-(SignType.sign t : ℝ) * (1 / |t| + 1)) t := by
  have h := ((Real.hasDerivAt_log ht).neg).sub (hasDerivAt_abs ht)
  refine h.congr_deriv ?_
  rcases ht.lt_or_gt with h' | h'
  · rw [sign_neg h', abs_of_neg h']
    simp [one_div]
  · rw [sign_pos h', abs_of_pos h']
    simp [one_div]
    ring

theorem endProfile_of_le_quarter {t : ℝ} (ht : |t| ≤ 1 / 4) : endProfile t = 1 / |t| + 1 := by
  rw [endProfile, neckBump.one_of_mem_closedBall (by simpa [Real.dist_eq, neckBump] using ht)]
  ring

/-- **Cut-offs in the arclength of the end.** -/
theorem exists_endCutoff :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a L : ℝ, endCoord (1 / 4) ≤ a → 0 < L → ∃ φ ψ : ℝ → ℝ,
      ContDiff ℝ ∞ φ ∧ ContDiff ℝ ∞ ψ ∧ (∀ t, φ t ^ 2 + ψ t ^ 2 = 1) ∧
      (∀ t, |deriv φ t| ≤ C / L * endProfile t ∧ |deriv ψ t| ≤ C / L * endProfile t) ∧
      (∀ t, 1 / 4 ≤ |t| → φ t = 1 ∧ ψ t = 0) ∧
      (∀ t, |t| ≤ Real.exp (-(a + L + 1)) → φ t = 0) ∧
      ∀ t, t ≠ 0 → endCoord t ≤ a → φ t = 1 := by
  obtain ⟨C, hC0, hC⟩ := exists_partition_profile
  refine ⟨C, hC0, fun a L ha hL => ?_⟩
  obtain ⟨f, g, hf, hg, hfg, hd, hl, hr⟩ := hC a L hL
  classical
  set φ : ℝ → ℝ := fun t => if t = 0 then 0 else g (endCoord t) with hφdef
  set ψ : ℝ → ℝ := fun t => if t = 0 then 1 else f (endCoord t) with hψdef
  have hclose : ∀ t, t ≠ 0 → |t| ≤ Real.exp (-(a + L + 1)) → a + L ≤ endCoord t := by
    intro t ht htr
    have h1 := Real.log_le_log (abs_pos.2 ht) htr
    rw [Real.log_exp, Real.log_abs] at h1
    have h2 : |t| ≤ 1 := htr.trans (Real.exp_le_one_iff.2 (by
      have : (0 : ℝ) ≤ Real.log 4 - 1 / 4 := by
        linarith [Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 4 by norm_num)]
      have h4 : endCoord (1 / 4) = Real.log 4 - 1 / 4 := by
        rw [endCoord, one_div, Real.log_inv, abs_of_pos (by norm_num : (0 : ℝ) < 4⁻¹)]
        ring
      linarith))
    simp only [endCoord]
    linarith
  have hnear : ∀ t, |t| ≤ Real.exp (-(a + L + 1)) → φ t = 0 ∧ ψ t = 1 := fun t ht => by
    by_cases h0 : t = 0
    · simp [φ, ψ, h0]
    · simp [φ, ψ, h0, hr _ (hclose t h0 ht)]
  have hfar : ∀ t, t ≠ 0 → endCoord t ≤ a → φ t = 1 ∧ ψ t = 0 := fun t h0 ht => by
    simp [φ, ψ, h0, hl _ ht]
  have hquarter : ∀ t, 1 / 4 ≤ |t| → t ≠ 0 ∧ endCoord t ≤ a := fun t ht => by
    have h0 : t ≠ 0 := abs_pos.1 (lt_of_lt_of_le (by norm_num) ht)
    refine ⟨h0, le_trans ?_ ha⟩
    have h1 := Real.log_le_log (by norm_num) ht
    rw [Real.log_abs] at h1
    simp only [endCoord, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
    linarith
  have hkey : ∀ (G : ℝ → ℝ) (c : ℝ) (P : ℝ → ℝ), ContDiff ℝ ∞ G →
      (∀ s, |deriv G s| ≤ C / L) → (∀ t, t ≠ 0 → P t = G (endCoord t)) →
      (∀ t, |t| ≤ Real.exp (-(a + L + 1)) → P t = c) →
      (∀ t, t ≠ 0 → endCoord t ≤ a → P t = 1 - c) →
      ContDiff ℝ ∞ P ∧ ∀ t, |deriv P t| ≤ C / L * endProfile t := by
    intro G c P hG hGd hP hP0 hP1
    have hat0 : P =ᶠ[𝓝 0] fun _ => c := by
      filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) (Real.exp_pos (-(a + L + 1)))] with s hs
      exact hP0 s (by simpa using hs)
    have hev : ∀ t, t ≠ 0 → P =ᶠ[𝓝 t] G ∘ endCoord := fun t ht => by
      filter_upwards [isOpen_ne.mem_nhds ht] with s hs
      exact hP s hs
    refine ⟨contDiff_iff_contDiffAt.2 fun t => ?_, fun t => ?_⟩
    · rcases eq_or_ne t 0 with rfl | ht
      · exact contDiffAt_const.congr_of_eventuallyEq hat0
      · refine (hG.contDiffAt.comp t ?_).congr_of_eventuallyEq (hev t ht)
        exact (Real.contDiffAt_log.2 ht).neg.sub (contDiffAt_abs ht)
    · have hpos : 0 ≤ C / L * endProfile t :=
        mul_nonneg (by positivity) (zero_le_one.trans (one_le_endProfile t))
      rcases eq_or_ne t 0 with rfl | ht
      · rw [hat0.deriv_eq, deriv_const, abs_zero]
        exact hpos
      rcases le_or_gt |t| (1 / 4) with h4 | h4
      · rw [(hev t ht).deriv_eq,
          (((hG.differentiable (by simp)) _).hasDerivAt.comp t (hasDerivAt_endCoord ht)).deriv,
          endProfile_of_le_quarter h4, abs_mul]
        refine mul_le_mul (hGd _) (le_of_eq ?_) (abs_nonneg _) (by positivity)
        rcases ht.lt_or_gt with h' | h'
        · rw [sign_neg h']
          simp only [SignType.coe_neg_one, neg_neg, one_mul]
          exact abs_of_nonneg (by positivity)
        · rw [sign_pos h']
          simp only [SignType.coe_one, neg_one_mul, abs_neg]
          exact abs_of_nonneg (by positivity)
      · have : P =ᶠ[𝓝 t] fun _ => 1 - c := by
          filter_upwards [continuous_abs.continuousAt.eventually_const_le h4] with s hs
          exact hP1 s (hquarter s hs).1 (hquarter s hs).2
        rw [this.deriv_eq, deriv_const, abs_zero]
        exact hpos
  obtain ⟨hφs, hφd⟩ := hkey g 0 φ hg (fun s => (hd s).2) (fun t ht => if_neg ht)
    (fun t ht => (hnear t ht).1) fun t h0 ht => by simp [(hfar t h0 ht).1]
  obtain ⟨hψs, hψd⟩ := hkey f 1 ψ hf (fun s => (hd s).1) (fun t ht => if_neg ht)
    (fun t ht => (hnear t ht).2) fun t h0 ht => by simp [(hfar t h0 ht).2]
  refine ⟨φ, ψ, hφs, hψs, fun t => ?_, fun t => ⟨hφd t, hψd t⟩,
    fun t ht => hfar t (hquarter t ht).1 (hquarter t ht).2, fun t ht => (hnear t ht).1,
    fun t h0 ht => (hfar t h0 ht).1⟩
  by_cases h0 : t = 0
  · simp [φ, ψ, h0]
  · simp only [φ, ψ, if_neg h0]
    linarith [hfg (endCoord t)]

end SeibergWitten.Cylinder
