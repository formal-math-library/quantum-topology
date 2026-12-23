/-
The collapse of a closed part of the unit circle by a map of the plane.
-/
import Canon.Lemmas.Surface.GenusReduction
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Collapsing a closed part of the unit circle

Let `S` be a closed part of the unit circle. If `S` is not the whole circle, a map of the plane
which moves the angles by the primitive of the distance to `S` collapses the arcs of `S` and no
others, and is injective elsewhere off the open disc. If `S` is the whole circle, the closed disc
is collapsed to its centre.

## Main results

* `StatementNotions.OpenModuli.exists_circleCollapse`.
-/

open Set Metric Topology Complex Function
open scoped Real

noncomputable section

namespace StatementNotions.OpenModuli

namespace CircleCollapse

/-- The angle that collapses the arcs of a closed set `S` of the unit circle, and nothing else: the
primitive of the distance to `S`, scaled to degree one. -/
theorem exists_monotone_collapse {S : Set ℂ} (hS : IsClosed S) (hne : S.Nonempty) {a : ℝ}
    (ha : exp (a * I) ∉ S) :
    ∃ φ : ℝ → ℝ, Continuous φ ∧ Monotone φ ∧ (∀ t, φ (t + 2 * π) = φ t + 2 * π) ∧
      ∀ s t : ℝ, s < t → (φ s = φ t ↔ ∀ r ∈ Icc s t, exp (r * I) ∈ S) := by
  let f : ℝ → ℝ := fun t => infDist (exp (t * I)) S
  have hf : Continuous f := (continuous_infDist_pt S).comp (by fun_prop)
  have hf0 : ∀ t, f t = 0 ↔ exp (t * I) ∈ S := fun t => (hS.mem_iff_infDist_zero hne).symm
  have hfn : ∀ t, 0 ≤ f t := fun t => infDist_nonneg
  have hfp : Periodic f (2 * π) := fun t => by
    simp only [f]
    push_cast
    rw [add_mul, exp_add, exp_two_pi_mul_I, mul_one]
  have hint : ∀ s t, IntervalIntegrable f MeasureTheory.volume s t :=
    fun s t => hf.intervalIntegrable s t
  have hpos : ∀ s t : ℝ, s < t → (∃ r ∈ Icc s t, exp (r * I) ∉ S) → 0 < ∫ x in s..t, f x := by
    rintro s t hst ⟨r, hr, hrS⟩
    exact intervalIntegral.integral_pos hst hf.continuousOn (fun x _ => hfn x)
      ⟨r, hr, lt_of_le_of_ne (hfn r) fun h => hrS ((hf0 r).1 h.symm)⟩
  set c := ∫ x in a..a + 2 * π, f x with hc
  have hc0 : 0 < c := hpos _ _ (by linarith [Real.pi_pos])
    ⟨a, ⟨le_rfl, by linarith [Real.pi_pos]⟩, ha⟩
  have hk : 0 < 2 * π / c := div_pos Real.two_pi_pos hc0
  have hsub : ∀ s t, 2 * π / c * (∫ x in (0 : ℝ)..t, f x) - 2 * π / c * (∫ x in (0 : ℝ)..s, f x) =
      2 * π / c * ∫ x in s..t, f x := fun s t => by
    rw [← mul_sub, intervalIntegral.integral_interval_sub_left (hint _ _) (hint _ _)]
  refine ⟨fun t => 2 * π / c * ∫ x in (0 : ℝ)..t, f x,
    continuous_const.mul (intervalIntegral.continuous_primitive (fun s t => hint s t) 0),
    fun s t hst => ?_, fun t => ?_, fun s t hst => ?_⟩
  · rw [← sub_nonneg, hsub]
    exact mul_nonneg hk.le (intervalIntegral.integral_nonneg hst fun x _ => hfn x)
  · rw [← sub_eq_iff_eq_add', hsub, hfp.intervalIntegral_add_eq t a, ← hc,
      div_mul_cancel₀ _ hc0.ne']
  · rw [eq_comm, ← sub_eq_zero, hsub, mul_eq_zero, or_iff_right hk.ne']
    constructor
    · intro h r hr
      by_contra hrS
      exact (hpos s t hst ⟨r, hr, hrS⟩).ne' h
    · intro h
      rw [intervalIntegral.integral_congr (g := fun _ => 0), intervalIntegral.integral_zero]
      intro r hr
      rw [uIcc_of_le hst.le] at hr
      exact (hf0 r).2 (h r hr)

/-- The weight of the turn on the circle of radius `r`: one on the unit disc, zero outside the disc
of radius two. -/
def turnWeight (r : ℝ) : ℝ := max 0 (min 1 (2 - r))

/-- The weight depends continuously on the radius. -/
theorem continuous_turnWeight : Continuous turnWeight := by
  unfold turnWeight
  fun_prop

/-- The weight is not negative. -/
theorem turnWeight_nonneg (r : ℝ) : 0 ≤ turnWeight r := le_max_left _ _

/-- The weight is at most one. -/
theorem turnWeight_le_one (r : ℝ) : turnWeight r ≤ 1 := max_le zero_le_one (min_le_left _ _)

/-- The weight vanishes far out. -/
theorem turnWeight_of_two_le {r : ℝ} (hr : 2 ≤ r) : turnWeight r = 0 :=
  max_eq_left ((min_le_right _ _).trans (by linarith))

/-- On the unit circle the weight is one. -/
theorem turnWeight_one : turnWeight 1 = 1 := by norm_num [turnWeight]

/-- Outside the unit circle the weight is less than one. -/
theorem turnWeight_lt_one {r : ℝ} (hr : 1 < r) : turnWeight r < 1 :=
  max_lt zero_lt_one ((min_le_right _ _).trans_lt (by linarith))

/-- The map of the plane that preserves the circles about the origin and moves the angles towards
their images under `φ`, by the weight of the circle. -/
def turn (φ : ℝ → ℝ) (z : ℂ) : ℂ := z * exp ((turnWeight ‖z‖ * (φ (arg z) - arg z) : ℝ) * I)

variable {φ : ℝ → ℝ} (hφ : ∀ t, φ (t + 2 * π) = φ t + 2 * π)

/-- The turn preserves the circles about the origin. -/
theorem norm_turn (z : ℂ) : ‖turn φ z‖ = ‖z‖ := by
  rw [turn, norm_mul, norm_exp_ofReal_mul_I, mul_one]

/-- The turn is the identity far out. -/
theorem turn_of_two_le {z : ℂ} (hz : 2 ≤ ‖z‖) : turn φ z = z := by
  simp [turn, turnWeight_of_two_le hz]

include hφ

/-- A map of degree one commutes with whole turns. -/
theorem add_int_mul (t : ℝ) (n : ℤ) : φ (t + n * (2 * π)) = φ t + n * (2 * π) := by
  have hp : Periodic (fun t => φ t - t) (2 * π) := fun t => by
    show φ (t + 2 * π) - (t + 2 * π) = φ t - t
    rw [hφ]
    ring
  have h : φ (t + n * (2 * π)) - (t + n * (2 * π)) = φ t - t := hp.int_mul n t
  linarith

/-- The turn can be computed with any angle of the point. -/
theorem turn_eq {z : ℂ} {t : ℝ} (h : z = ‖z‖ * exp (t * I)) :
    turn φ z = z * exp ((turnWeight ‖z‖ * (φ t - t) : ℝ) * I) := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp [turn]
  have h1 : exp (arg z * I) = exp (t * I) :=
    mul_left_cancel₀ (ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz))
      ((norm_mul_exp_arg_mul_I z).trans h)
  obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 h1
  have h2 : arg z = t + n * (2 * π) := by
    have h3 : (arg z : ℂ) * I = ((t + n * (2 * π) : ℝ) : ℂ) * I := by
      rw [hn]
      push_cast
      ring
    exact ofReal_injective (mul_right_cancel₀ I_ne_zero h3)
  rw [turn, h2, add_int_mul hφ, add_sub_add_right_eq_sub]

/-- The turn in polar coordinates. -/
theorem turn_polar {r : ℝ} (hr : 0 ≤ r) (t : ℝ) :
    turn φ (r * exp (t * I)) = r * exp ((t + turnWeight r * (φ t - t) : ℝ) * I) := by
  have hn : ‖(r * exp (t * I) : ℂ)‖ = r := by
    rw [norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_of_nonneg hr]
  rw [turn_eq hφ (t := t) (by rw [hn]), hn, mul_assoc, ← exp_add]
  push_cast
  ring_nf

/-- The turn by a continuous map of degree one is continuous. -/
theorem continuous_turn (hc : Continuous φ) : Continuous (turn φ) := by
  refine continuous_iff_continuousAt.2 fun z₀ => ?_
  rcases eq_or_ne z₀ 0 with rfl | hz
  · have h0 : turn φ 0 = 0 := by simp [turn]
    rw [ContinuousAt, h0, tendsto_zero_iff_norm_tendsto_zero]
    simp only [norm_turn]
    exact tendsto_norm_zero
  · have h1 : ∀ᶠ z in 𝓝 z₀, z / z₀ ∈ slitPlane :=
      (continuous_id.div_const z₀).continuousAt.eventually
        (isOpen_slitPlane.mem_nhds (by simp [div_self hz]))
    have h2 : ContinuousAt (fun z => arg z₀ + arg (z / z₀)) z₀ :=
      continuousAt_const.add ((continuousAt_arg (x := z₀ / z₀) (by simp [div_self hz])).comp
        (f := fun z => z / z₀) (continuous_id.div_const z₀).continuousAt)
    have h3 : ContinuousAt (fun z => z * exp ((turnWeight ‖z‖ *
        (φ (arg z₀ + arg (z / z₀)) - (arg z₀ + arg (z / z₀))) : ℝ) * I)) z₀ := by
      refine continuousAt_id.mul (continuous_exp.continuousAt.comp
        ((continuous_ofReal.continuousAt.comp ?_).mul continuousAt_const))
      exact (continuous_turnWeight.comp continuous_norm).continuousAt.mul
        ((hc.continuousAt.comp h2).sub h2)
    refine h3.congr ?_
    filter_upwards [h1] with z hz'
    refine (turn_eq hφ ?_).symm
    have h4 := norm_mul_exp_arg_mul_I (z / z₀)
    have h5 := norm_mul_exp_arg_mul_I z₀
    push_cast
    rw [add_mul, exp_add]
    calc z = z₀ * (z / z₀) := by field_simp
      _ = (‖z₀‖ * exp (arg z₀ * I)) * (‖z / z₀‖ * exp (arg (z / z₀) * I)) := by rw [h4, h5]
      _ = (‖z₀‖ * ‖z / z₀‖ : ℝ) * (exp (arg z₀ * I) * exp (arg (z / z₀) * I)) := by
        push_cast
        ring
      _ = _ := by rw [← norm_mul, mul_div_cancel₀ _ hz]

/-- The turn by a continuous map of degree one is onto. -/
theorem surjective_turn (hc : Continuous φ) : Surjective (turn φ) := by
  intro w
  set r := ‖w‖
  let ψ : ℝ → ℝ := fun t => t + turnWeight r * (φ t - t)
  have hψ : Continuous ψ := by fun_prop
  have hψn : ∀ n : ℤ, ψ (n * (2 * π)) = ψ 0 + n * (2 * π) := fun n => by
    have := add_int_mul hφ 0 n
    rw [zero_add] at this
    simp only [ψ, this]
    ring
  obtain ⟨n, hn⟩ := exists_int_gt ((arg w - ψ 0) / (2 * π))
  obtain ⟨m, hm⟩ := exists_int_lt ((arg w - ψ 0) / (2 * π))
  rw [div_lt_iff₀ Real.two_pi_pos] at hn
  rw [lt_div_iff₀ Real.two_pi_pos] at hm
  obtain ⟨t, ht⟩ := mem_range_of_exists_le_of_exists_ge (c := arg w) hψ
    ⟨m * (2 * π), by rw [hψn]; linarith⟩ ⟨n * (2 * π), by rw [hψn]; linarith⟩
  refine ⟨r * exp (t * I), ?_⟩
  rw [turn_polar hφ (norm_nonneg w)]
  show (r : ℂ) * exp ((ψ t : ℝ) * I) = w
  rw [ht]
  exact norm_mul_exp_arg_mul_I w

/-- The turn on the unit circle. -/
theorem turn_exp (t : ℝ) : turn φ (exp (t * I)) = exp (φ t * I) := by
  have h := turn_polar hφ zero_le_one t
  rw [ofReal_one, one_mul, one_mul, turnWeight_one, one_mul, add_sub_cancel] at h
  exact h

variable {S : Set ℂ} (hmono : Monotone φ)
  (hS : ∀ s t : ℝ, s < t → (φ s = φ t ↔ ∀ r ∈ Icc s t, exp (r * I) ∈ S))

include hmono hS

/-- Off the open disc, the turn identifies only points of an arc of `S`. -/
theorem eq_or_exists_isPreconnected_of_turn_eq {z w : ℂ} (hz : 1 ≤ ‖z‖)
    (h : turn φ z = turn φ w) : z = w ∨ ∃ T ⊆ S, IsPreconnected T ∧ z ∈ T ∧ w ∈ T := by
  have hr : ‖w‖ = ‖z‖ := by rw [← norm_turn (φ := φ) w, ← h, norm_turn]
  set r := ‖z‖
  have hr0 : 0 ≤ r := norm_nonneg z
  let ψ : ℝ → ℝ := fun t => t + turnWeight r * (φ t - t)
  have hz' : (r : ℂ) * exp (arg z * I) = z := norm_mul_exp_arg_mul_I z
  have hw' : (r : ℂ) * exp (arg w * I) = w := hr ▸ norm_mul_exp_arg_mul_I w
  have h1 : exp ((ψ (arg z) : ℝ) * I) = exp ((ψ (arg w) : ℝ) * I) := by
    refine mul_left_cancel₀ (ofReal_ne_zero.2 (zero_lt_one.trans_le hz).ne') ?_
    rw [← turn_polar hφ hr0, ← turn_polar hφ hr0, hz', hw', h]
  obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 h1
  have hψn : ψ (arg z) = ψ (arg w + n * (2 * π)) := by
    have h3 : ((ψ (arg z) : ℝ) : ℂ) * I = ((ψ (arg w) + n * (2 * π) : ℝ) : ℂ) * I := by
      rw [hn]
      push_cast
      ring
    have h4 := ofReal_injective (mul_right_cancel₀ I_ne_zero h3)
    rw [h4]
    simp only [ψ, add_int_mul hφ]
    ring
  have hwt : (r : ℂ) * exp ((arg w + n * (2 * π) : ℝ) * I) = w := by
    have h4 : exp ((arg w + n * (2 * π) : ℝ) * I) = exp (arg w * I) :=
      exp_eq_exp_iff_exists_int.2 ⟨n, by push_cast; ring⟩
    rw [h4, hw']
  -- two parameters with the same value
  have key : ∀ s t : ℝ, s < t → ψ s = ψ t → r = 1 ∧ ∀ x ∈ Icc s t, exp (x * I) ∈ S := by
    intro s t hst hψ
    have h5 := hmono hst.le
    have h6 : turnWeight r = 1 := by
      by_contra hne
      have h7 := lt_of_le_of_ne (turnWeight_le_one r) hne
      simp only [ψ] at hψ
      nlinarith [turnWeight_nonneg r, mul_nonneg (turnWeight_nonneg r) (sub_nonneg.2 h5),
        mul_pos (sub_pos.2 h7) (sub_pos.2 hst)]
    refine ⟨?_, (hS s t hst).1 ?_⟩
    · by_contra hne
      exact (turnWeight_lt_one (lt_of_le_of_ne hz (Ne.symm hne))).ne h6
    · simp only [ψ, h6] at hψ
      linarith
  have harc : ∀ s t : ℝ, IsPreconnected ((fun x : ℝ => exp (x * I)) '' Icc s t) := fun s t =>
    isPreconnected_Icc.image _ (by fun_prop)
  rcases lt_trichotomy (arg z) (arg w + n * (2 * π)) with hlt | heq | hlt
  · obtain ⟨h1r, hx⟩ := key _ _ hlt hψn
    rw [h1r, ofReal_one, one_mul] at hz' hwt
    exact Or.inr ⟨_, image_subset_iff.2 hx, harc _ _, ⟨_, left_mem_Icc.2 hlt.le, hz'⟩,
      ⟨_, right_mem_Icc.2 hlt.le, hwt⟩⟩
  · left
    rw [← hz', heq, hwt]
  · obtain ⟨h1r, hx⟩ := key _ _ hlt hψn.symm
    rw [h1r, ofReal_one, one_mul] at hz' hwt
    exact Or.inr ⟨_, image_subset_iff.2 hx, harc _ _, ⟨_, right_mem_Icc.2 hlt.le, hz'⟩,
      ⟨_, left_mem_Icc.2 hlt.le, hwt⟩⟩

omit hmono in
/-- The turn is constant on the connected subsets of `S`, if `S` is not the whole circle. -/
theorem turn_eq_of_isPreconnected (hsub : S ⊆ sphere 0 1) {a : ℝ} (ha : exp (a * I) ∉ S)
    {T : Set ℂ} (hTS : T ⊆ S) (hT : IsPreconnected T) {z w : ℂ} (hz : z ∈ T) (hw : w ∈ T) :
    turn φ z = turn φ w := by
  let L : ℂ → ℝ := fun z => a + π + arg (z * exp (-(a + π : ℝ) * I))
  have hL : ∀ z ∈ T, exp (L z * I) = z := fun z hz => by
    have h1 : ‖z * exp (-(a + π : ℝ) * I)‖ = 1 := by
      rw [norm_mul, ← ofReal_neg, norm_exp_ofReal_mul_I, mul_one]
      exact mem_sphere_zero_iff_norm.1 (hsub (hTS hz))
    have h2 := norm_mul_exp_arg_mul_I (z * exp (-(a + π : ℝ) * I))
    rw [h1, ofReal_one, one_mul] at h2
    simp only [L]
    rw [ofReal_add, add_mul, exp_add, h2, mul_left_comm, ← exp_add, neg_mul, add_neg_cancel,
      exp_zero, mul_one]
  have hLc : ContinuousOn L T := by
    intro z hz
    have h1 : z * exp (-(a + π : ℝ) * I) ∈ slitPlane := by
      have hz1 : z ≠ 0 := norm_ne_zero_iff.1 (by
        rw [mem_sphere_zero_iff_norm.1 (hsub (hTS hz))]
        exact one_ne_zero)
      refine mem_slitPlane_iff_arg.2 ⟨fun h => ha ?_, mul_ne_zero hz1 (exp_ne_zero _)⟩
      have h3 := hL z hz
      simp only [L, h] at h3
      have h4 : exp (((a + π + π : ℝ) : ℂ) * I) = exp (a * I) :=
        exp_eq_exp_iff_exists_int.2 ⟨1, by push_cast; ring⟩
      rw [← h4, h3]
      exact hTS hz
    exact (continuousAt_const.add ((continuousAt_arg h1).comp
      (f := fun z => z * exp (-(a + π : ℝ) * I)) (by fun_prop))).continuousWithinAt
  have hord := (hT.image L hLc).ordConnected
  have key : ∀ z ∈ T, ∀ w ∈ T, L z ≤ L w → φ (L z) = φ (L w) := fun z hz w hw hzw => by
    rcases hzw.eq_or_lt with h | h
    · rw [h]
    · refine (hS _ _ h).2 fun r hr => ?_
      obtain ⟨t, ht, rfl⟩ := hord.out (mem_image_of_mem L hz) (mem_image_of_mem L hw) hr
      rw [hL t ht]
      exact hTS ht
  rw [← hL z hz, ← hL w hw, turn_exp hφ, turn_exp hφ]
  rcases le_total (L z) (L w) with h | h
  · rw [key z hz w hw h]
  · rw [key w hw z hz h]

omit hφ hmono hS

/-- The map of the plane that squeezes the closed unit disc to its centre. -/
theorem exists_discCollapse : ∃ F : ℂ → ℂ, Continuous F ∧ Surjective F ∧
    (∀ z, 2 ≤ ‖z‖ → F z = z) ∧ (∀ z, ‖z‖ ≤ 1 → F z = 0) ∧
    ∀ z w, 1 < ‖z‖ → F z = F w → z = w := by
  classical
  have hF : ∀ z : ℂ, 1 < ‖z‖ → (if ‖z‖ ≤ 1 then 0 else RadialCollapse.pushMap 1 z) =
      RadialCollapse.pushMap 1 z := fun z hz => if_neg (not_le.2 hz)
  have hne : ∀ z : ℂ, 1 < ‖z‖ → RadialCollapse.pushMap 1 z ≠ 0 := fun z hz => by
    rw [← norm_pos_iff, RadialCollapse.norm_pushMap one_pos hz]
    exact RadialCollapse.push_pos one_pos hz
  refine ⟨fun z => if ‖z‖ ≤ 1 then 0 else RadialCollapse.pushMap 1 z,
    continuous_if_le continuous_norm continuous_const continuousOn_const
      ((RadialCollapse.continuousOn_pushMap 1).mono fun z hz =>
        norm_pos_iff.1 (zero_lt_one.trans_le hz)) fun z hz => ?_,
    fun w => ?_, fun z hz => ?_, fun z hz => if_pos hz, fun z w hz h => ?_⟩
  · simp [RadialCollapse.pushMap, RadialCollapse.push, hz]
  · rcases eq_or_ne w 0 with rfl | hw
    · exact ⟨0, if_pos (by simp)⟩
    · refine ⟨RadialCollapse.pullMap 1 w, ?_⟩
      simp only
      rw [hF, RadialCollapse.pushMap_pullMap one_pos hw]
      rw [RadialCollapse.norm_pullMap one_pos hw]
      exact RadialCollapse.one_lt_pull one_pos (norm_pos_iff.2 hw)
  · simp only
    rw [hF z (by linarith), RadialCollapse.pushMap_of_le one_pos (by linarith)]
  · simp only [hF z hz] at h
    have hw : 1 < ‖w‖ := by
      by_contra hw
      rw [if_pos (not_lt.1 hw)] at h
      exact hne z hz h
    rw [hF w hw] at h
    rw [← RadialCollapse.pullMap_pushMap one_pos hz, h, RadialCollapse.pullMap_pushMap one_pos hw]

end CircleCollapse

open CircleCollapse in
/-- **Collapsing a closed part of the unit circle.**  For a closed set `S` of the unit circle there
is a map of the plane onto itself, the identity far out, that is injective off the open disc and
`S` and identifies two points of `S` exactly when a connected part of `S` contains both.  It
preserves the norm, or collapses the closed disc to its centre if `S` is the whole circle. -/
theorem exists_circleCollapse {S : Set ℂ} (hS : IsClosed S) (hsub : S ⊆ sphere 0 1)
    (hne : S.Nonempty) :
    ∃ F : ℂ → ℂ, Continuous F ∧ Surjective F ∧ (∀ z, 2 ≤ ‖z‖ → F z = z) ∧
      (∀ z ∉ ball 0 1 ∪ S, ∀ w, F z = F w → z = w) ∧
      (∀ T ⊆ S, IsPreconnected T → ∀ z ∈ T, ∀ w ∈ T, F z = F w) ∧
      (∀ z ∈ S, ∀ w ∈ S, F z = F w → ∃ T ⊆ S, IsPreconnected T ∧ z ∈ T ∧ w ∈ T) ∧
      (S ≠ sphere 0 1 → ∀ z, ‖F z‖ = ‖z‖) ∧ (S = sphere 0 1 → ∀ z, ‖z‖ ≤ 1 → F z = 0) := by
  by_cases hfull : S = sphere 0 1
  · obtain ⟨F, hc, hs, h2, h0, hinj⟩ := exists_discCollapse
    have hle : ∀ z ∈ S, ‖z‖ ≤ 1 := fun z hz => (mem_sphere_zero_iff_norm.1 (hsub hz)).le
    refine ⟨F, hc, hs, h2, fun z hz w => hinj z w ?_, fun T hT _ z hz w hw => ?_,
      fun z hz w hw _ => ⟨S, Subset.rfl, ?_, hz, hw⟩, absurd hfull, fun _ => h0⟩
    · rw [hfull, ball_union_sphere, mem_closedBall_zero_iff, not_le] at hz
      exact hz
    · rw [h0 z (hle z (hT hz)), h0 w (hle w (hT hw))]
    · rw [hfull]
      exact isPreconnected_sphere (by simp [rank_real_complex]) 0 1
  · obtain ⟨p, hp, hpS⟩ := not_subset.1 fun h => hfull (hsub.antisymm h)
    have hpa : exp (arg p * I) = p := by
      have := norm_mul_exp_arg_mul_I p
      rwa [mem_sphere_zero_iff_norm.1 hp, ofReal_one, one_mul] at this
    have ha : exp (arg p * I) ∉ S := by rwa [hpa]
    obtain ⟨φ, hφc, hmono, hφ, hφS⟩ := exists_monotone_collapse hS hne ha
    refine ⟨turn φ, continuous_turn hφ hφc, surjective_turn hφ hφc, fun z => turn_of_two_le,
      fun z hz w h => ?_, fun T hTS hT z hz w hw =>
        turn_eq_of_isPreconnected hφ hφS hsub ha hTS hT hz hw,
      fun z hz w hw h => ?_, fun _ => norm_turn, fun h => absurd h hfull⟩
    · rw [mem_union, mem_ball_zero_iff, not_or, not_lt] at hz
      rcases eq_or_exists_isPreconnected_of_turn_eq hφ hmono hφS hz.1 h with h | ⟨T, hTS, -, hzT, -⟩
      exacts [h, absurd (hTS hzT) hz.2]
    · rcases eq_or_exists_isPreconnected_of_turn_eq hφ hmono hφS
        (mem_sphere_zero_iff_norm.1 (hsub hz)).ge h with rfl | h
      exacts [⟨{z}, singleton_subset_iff.2 hz, isPreconnected_singleton, rfl, rfl⟩, h]

end StatementNotions.OpenModuli
