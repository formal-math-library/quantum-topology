/-
Lemmas only: the closed bigons of the crossed diagram in the round coordinates.
-/
import Canon.Models.FloerTheory.SuturedShellSigns.RoundBigons
import Canon.Models.FloerTheory.SuturedShellCount.Domains

/-!
# The closed bigons in the round coordinates

A diffeomorphism that keeps the cosine of the argument, is the identity far from the unit circle
and rounds the two circles keeps the sides of the circles.  So the closed bigon `|u| ≤ ± cos θ`
is the preimage of the image of the closed upper half disc.

## Main results

* `FloerTheory.SuturedShellSigns.RoundedRegions.normSq_lt_two_iff`: the sides are kept.
* `FloerTheory.SuturedShellSigns.RoundedRegions.mem_closedBigon_iff`: the closed bigons.
* `FloerTheory.SuturedShellSigns.RoundedRegions.subset_openBigon`: open sets that avoid the other
  regions lie in the bigon.
-/

open scoped Manifold ContDiff Topology
open Set Filter Sutured.Shell
open FloerTheory.SuturedShellCount (bigonSign)
open FloerTheory.SuturedShellSigns.RoundBigons (coeffP coeffQ denom denom_inv map_inv inv)

noncomputable section

namespace FloerTheory.SuturedShellSigns.RoundedRegions

/-- The point on the ray of `q` with the logarithm `t` of the radius. -/
def radial (q : Equator) (t : ℝ) : Equator :=
  ⟨(Real.exp (t - logRadius (q : ℂ)) : ℂ) * q,
    mul_ne_zero (Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne') q.ne_zero⟩

theorem logRadius_radial (q : Equator) (t : ℝ) : logRadius (radial q t : ℂ) = t := by
  rw [radial, logRadius_smul (Real.exp_pos _) q.ne_zero, Real.log_exp, sub_add_cancel]

theorem cosArg_radial (q : Equator) (t : ℝ) : cosArg (radial q t : ℂ) = cosArg (q : ℂ) :=
  cosArg_smul (Real.exp_pos _) _

theorem radial_self (q : Equator) : radial q (logRadius (q : ℂ)) = q :=
  Subtype.ext (by simp [radial])

theorem continuous_radial (q : Equator) : Continuous (radial q) :=
  Continuous.subtype_mk (by fun_prop) _

theorem continuous_logRadius : Continuous fun q : Equator => logRadius (q : ℂ) :=
  continuousOn_logRadius.comp_continuous continuous_subtype_val fun q => q.ne_zero

theorem continuous_cosArg : Continuous fun q : Equator => cosArg (q : ℂ) :=
  continuousOn_cosArg.comp_continuous continuous_subtype_val fun q => q.ne_zero

/-- The squared distance from a real point in the polar coordinates. -/
theorem normSq_sub_eq (q : Equator) (a : ℝ) : Complex.normSq ((q : ℂ) - a) =
    Real.exp (logRadius (q : ℂ)) ^ 2 - 2 * a * Real.exp (logRadius (q : ℂ)) * cosArg (q : ℂ) +
      a ^ 2 := by
  have hn : 0 < ‖(q : ℂ)‖ := norm_pos_iff.2 q.ne_zero
  rw [logRadius, Real.exp_log hn, cosArg, mul_assoc (2 * a), mul_div_cancel₀ _ hn.ne',
    Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

variable {Φ : Equator ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ Equator}
  (hround : ∀ (w : Equator) (a : ℝ), a = 1 ∨ a = -1 →
    (logRadius (w : ℂ) = a * cosArg (w : ℂ) ↔ Complex.normSq ((Φ w : ℂ) - a) = 2))
  (hfix : ∀ w : Equator, 5 ≤ logRadius (w : ℂ) ^ 2 → Φ w = w)

include hround hfix

/-- **The diffeomorphism keeps the sides of the circles.** -/
theorem normSq_lt_two_iff (q : Equator) {a : ℝ} (ha : a = 1 ∨ a = -1) :
    Complex.normSq ((Φ q : ℂ) - a) < 2 ↔ logRadius (q : ℂ) < a * cosArg (q : ℂ) := by
  set u := logRadius (q : ℂ)
  set c := cosArg (q : ℂ)
  set g : ℝ → ℝ := fun t => Complex.normSq ((Φ (radial q t) : ℂ) - a)
  have hg : Continuous g := Complex.continuous_normSq.comp ((continuous_subtype_val.comp
    (Φ.continuous.comp (continuous_radial q))).sub continuous_const)
  have hzero : ∀ t, g t = 2 → t = a * c := fun t ht => by
    have := (hround (radial q t) a ha).2 ht
    rwa [logRadius_radial, cosArg_radial] at this
  have hc := abs_le.1 (abs_cosArg_le (q : ℂ))
  have hac : |a * c| ≤ 1 := by
    rw [abs_mul, show |a| = 1 by rcases ha with rfl | rfl <;> simp, one_mul]
    exact abs_cosArg_le _
  have hfar : ∀ t : ℝ, 5 ≤ t ^ 2 →
      g t = Real.exp t ^ 2 - 2 * (a * c) * Real.exp t + 1 := fun t ht => by
    simp only [g]
    rw [hfix _ (by rw [logRadius_radial]; exact ht), normSq_sub_eq, logRadius_radial,
      cosArg_radial]
    rcases ha with rfl | rfl <;> ring
  have hlow : ∀ t : ℝ, t ≤ -3 → g t < 2 := fun t ht => by
    rw [hfar t (by nlinarith)]
    have h4 : 4 * Real.exp t ≤ 1 := by
      have h := Real.add_one_le_exp (-t)
      rw [Real.exp_neg] at h
      have h' := mul_le_mul_of_nonneg_right (show (4 : ℝ) ≤ (Real.exp t)⁻¹ by linarith)
        (Real.exp_pos t).le
      rwa [inv_mul_cancel₀ (Real.exp_pos t).ne'] at h'
    nlinarith [Real.exp_pos t, (abs_le.1 hac).1, (abs_le.1 hac).2]
  have hhigh : ∀ t : ℝ, 3 ≤ t → 2 < g t := fun t ht => by
    rw [hfar t (by nlinarith)]
    nlinarith [Real.add_one_le_exp t, (abs_le.1 hac).2]
  have hgu : g u = Complex.normSq ((Φ q : ℂ) - a) := by simp only [g, u, radial_self]
  rw [← hgu]
  constructor
  · intro h
    by_contra hle
    rw [not_lt] at hle
    obtain ⟨t, ht, hgt⟩ := intermediate_value_Icc (le_max_left u 3) hg.continuousOn
      ⟨h.le, (hhigh _ (le_max_right u 3)).le⟩
    have hlt : u < t := ht.1.lt_of_ne fun e => h.ne (e ▸ hgt)
    linarith [hzero t hgt]
  · intro h
    by_contra hle
    rw [not_lt] at hle
    obtain ⟨t, ht, hgt⟩ := intermediate_value_Icc (min_le_left u (-3)) hg.continuousOn
      ⟨(hlow _ (min_le_right u (-3))).le, hle⟩
    linarith [hzero t hgt, ht.2]

/-- The sides with the circles. -/
theorem normSq_le_two_iff (q : Equator) {a : ℝ} (ha : a = 1 ∨ a = -1) :
    Complex.normSq ((Φ q : ℂ) - a) ≤ 2 ↔ logRadius (q : ℂ) ≤ a * cosArg (q : ℂ) := by
  rw [le_iff_lt_or_eq, le_iff_lt_or_eq, normSq_lt_two_iff hround hfix q ha, hround q a ha]

omit hround hfix

/-- The closed bigon, corners included. -/
def closedBigon (s : Bool) : Set Equator :=
  {q | |logRadius (q : ℂ)| ≤ bigonSign s * cosArg (q : ℂ)}

theorem isClosed_closedBigon (s : Bool) : IsClosed (closedBigon s) :=
  isClosed_le continuous_logRadius.abs (continuous_const.mul continuous_cosArg)

theorem normSq_coeffQ_pos (s : Bool) : 0 < Complex.normSq (coeffQ s) := by
  refine Complex.normSq_pos.2 fun h => ?_
  have h1 := congrArg Complex.im h
  cases s <;> simp [coeffQ, RoundBigons.side] at h1

include hround hfix in
/-- **The closed bigons are the images of the closed half disc.** -/
theorem mem_closedBigon_iff (s : Bool) (q : Equator) :
    q ∈ closedBigon s ↔ Complex.I * coeffP s - coeffQ s * (Φ q : ℂ) ≠ 0 ∧
      0 ≤ (inv s (Φ q : ℂ)).im ∧ ‖inv s (Φ q : ℂ)‖ ≤ 1 := by
  set w := (Φ q : ℂ)
  set A := Complex.normSq (w - (1 : ℝ)) - 2
  set B := Complex.normSq (w - ((-1 : ℝ) : ℂ)) - 2
  have hbigon : q ∈ closedBigon s ↔ (RoundBigons.side s).re * A ≤ 0 ∧
      0 ≤ (RoundBigons.side s).re * B := by
    have h1 := normSq_le_two_iff hround hfix q (a := 1) (Or.inl rfl)
    have h2 := normSq_lt_two_iff hround hfix q (a := 1) (Or.inl rfl)
    have h3 := normSq_le_two_iff hround hfix q (a := -1) (Or.inr rfl)
    have h4 := normSq_lt_two_iff hround hfix q (a := -1) (Or.inr rfl)
    show |logRadius (q : ℂ)| ≤ bigonSign s * cosArg (q : ℂ) ↔ _
    rw [abs_le]
    cases s <;> simp only [bigonSign, RoundBigons.side, Bool.false_eq_true, if_false, if_true,
      Complex.one_re,
      Complex.neg_re, one_mul, neg_one_mul, neg_neg, neg_nonneg, neg_nonpos]
    · rw [sub_nonpos, sub_nonneg]
      exact ⟨fun ⟨a, b⟩ => ⟨h1.2 (by linarith), not_lt.1 fun h => by linarith [h4.1 h]⟩,
        fun ⟨a, b⟩ => ⟨not_lt.1 fun h => absurd (h4.2 (by linarith)) (not_lt.2 b),
          by linarith [h1.1 a]⟩⟩
    · rw [sub_nonneg, sub_nonpos]
      exact ⟨fun ⟨a, b⟩ => ⟨not_lt.1 fun h => by linarith [h2.1 h], h3.2 (by linarith)⟩,
        fun ⟨a, b⟩ => ⟨not_lt.1 fun h => absurd (h2.2 (by linarith)) (not_lt.2 a),
          by linarith [h3.1 b]⟩⟩
  have hσ : (RoundBigons.side s).re * (RoundBigons.side s).re = 1 := by
    cases s <;> simp [RoundBigons.side]
  have h2 : (0 : ℝ) < √2 := Real.sqrt_pos.2 two_pos
  by_cases hd : Complex.I * coeffP s - coeffQ s * w = 0
  · refine iff_of_false (fun hq => ?_) fun h => h.1 hd
    have hB : B * Complex.normSq (coeffQ s) = -8 * √2 * (RoundBigons.side s).re := by
      simp only [B]
      rw [sub_mul, ← map_mul,
        show (w - ((-1 : ℝ) : ℂ)) * coeffQ s = Complex.I * coeffP s + coeffQ s by
          push_cast; linear_combination -hd]
      cases s <;> simp [coeffP, coeffQ, RoundBigons.side, Complex.normSq_apply] <;>
        nlinarith [RoundBigons.sqrtTwo_mul_sqrtTwo]
    have h := mul_nonneg (hbigon.1 hq).2 (normSq_coeffQ_pos s).le
    rw [mul_assoc, hB] at h
    nlinarith
  · rw [hbigon, and_iff_right hd]
    set z := inv s w
    have hz : denom s z ≠ 0 := by
      rw [denom_inv hd]
      exact div_ne_zero (mul_ne_zero Complex.I_ne_zero (RoundBigons.det_ne_zero s)) hd
    have hD := Complex.normSq_pos.2 hz
    have eA : A * Complex.normSq (denom s z) = -16 * √2 * (RoundBigons.side s).re * z.im := by
      rw [← RoundBigons.normSq_numer_sub]
      simp only [A]
      rw [sub_mul, ← map_mul, Complex.ofReal_one, sub_mul, one_mul]
      congr 3
      rw [← map_inv hd, RoundBigons.map, div_mul_cancel₀ _ hz]
    have eB : B * Complex.normSq (denom s z) =
        -8 * √2 * (RoundBigons.side s).re * (Complex.normSq z - 1) := by
      rw [← RoundBigons.normSq_numer_add]
      simp only [B]
      rw [sub_mul, ← map_mul, Complex.ofReal_neg, Complex.ofReal_one, sub_neg_eq_add, add_mul,
        one_mul]
      congr 3
      rw [← map_inv hd, RoundBigons.map, div_mul_cancel₀ _ hz]
    have hA' : (RoundBigons.side s).re * A ≤ 0 ↔ 0 ≤ z.im := by
      rw [← mul_le_mul_iff_left₀ hD, zero_mul, mul_assoc, eA,
        show (RoundBigons.side s).re * (-16 * √2 * (RoundBigons.side s).re * z.im) =
          -(16 * √2 * ((RoundBigons.side s).re * (RoundBigons.side s).re)) * z.im by ring,
        hσ, mul_one, neg_mul,
        neg_nonpos]
      exact mul_nonneg_iff_of_pos_left (by positivity)
    have hB' : 0 ≤ (RoundBigons.side s).re * B ↔ ‖z‖ ≤ 1 := by
      rw [← mul_le_mul_iff_left₀ hD, zero_mul, mul_assoc, eB,
        show (RoundBigons.side s).re *
            (-8 * √2 * (RoundBigons.side s).re * (Complex.normSq z - 1)) =
          8 * √2 * ((RoundBigons.side s).re * (RoundBigons.side s).re) *
            (1 - Complex.normSq z) by ring, hσ, mul_one,
        mul_nonneg_iff_of_pos_left (by positivity), sub_nonneg, Complex.normSq_eq_norm_sq,
        sq_le_one_iff₀ (norm_nonneg _)]
    rw [hA', hB']

/-- **An open set that avoids the other regions** lies in the open bigon. -/
theorem subset_openBigon (s : Bool) {U : Set Equator} (hU : IsOpen U)
    (hout : ∀ q ∈ U, ¬ |cosArg (q : ℂ)| < |logRadius (q : ℂ)|)
    (hother : ∀ q ∈ U, ¬ |logRadius (q : ℂ)| < -(bigonSign s * cosArg (q : ℂ))) :
    ∀ q ∈ U, |logRadius (q : ℂ)| < bigonSign s * cosArg (q : ℂ) := by
  intro q hq
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 ((hU.preimage (continuous_radial q)).mem_nhds
    (show radial q (logRadius (q : ℂ)) ∈ U by rwa [radial_self]))
  have hlt : |logRadius (q : ℂ)| < |cosArg (q : ℂ)| := by
    refine (not_lt.1 (hout q hq)).lt_of_ne fun e => ?_
    set u := logRadius (q : ℂ)
    have hmem : ∀ t : ℝ, |t - u| < δ → ¬ |cosArg (q : ℂ)| < |t| := fun t ht => by
      have h := hout (radial q t) (hball (by rwa [Metric.mem_ball, Real.dist_eq]))
      rwa [logRadius_radial, cosArg_radial] at h
    rcases le_total 0 u with hu | hu
    · refine hmem (u + δ / 2) ?_ ?_
      · rw [add_sub_cancel_left, abs_of_pos (by linarith)]; linarith
      · rw [← e, abs_of_nonneg hu, abs_of_pos (by linarith)]; linarith
    · refine hmem (u - δ / 2) ?_ ?_
      · rw [sub_sub_cancel_left, abs_neg, abs_of_pos (by linarith)]; linarith
      · rw [← e, abs_of_nonpos hu, abs_of_neg (by linarith)]; linarith
  rcases le_total 0 (bigonSign s * cosArg (q : ℂ)) with h | h
  · refine hlt.trans_le ?_
    rw [← abs_of_nonneg h, abs_mul]
    cases s <;> simp [bigonSign]
  · refine absurd (hlt.trans_le ?_) (hother q hq)
    rw [← abs_of_nonpos h, abs_mul]
    cases s <;> simp [bigonSign]

end FloerTheory.SuturedShellSigns.RoundedRegions
