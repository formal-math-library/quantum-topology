/-
The radial profile of the graph of a resolved intersection point.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Real.Sqrt

/-!
# The radial profile of a resolved intersection point

The function `ω ↦ profile ‖ω‖ * conj ω / ‖ω‖` of the punctured plane is `ω⁻¹` near the circles of
radius between `2/3` and `5/2` and zero off the ball of radius `3`.  Its graph, shifted by `u` and
cut at the unit circle, is the set of `ω` with `‖ω‖` at least `edgeRadius` of the direction and `u`;
a radial change of variable carries this set to the plane without the unit ball.

## Main definitions

* `FarTopology.Rank.Base.profile`, `reach`, `edgeRadius`, `radialShift`.

## Main results

* `FarTopology.Rank.Base.norm_graph_le_one_iff`: the shifted graph inside the unit disc.
-/

open Metric Set
open scoped ComplexConjugate

noncomputable section

namespace FarTopology.Rank.Base

/-- The height of the graph over a point at distance `r`. -/
def profile (r : ℝ) : ℝ := max 0 (min r⁻¹ (3 - r))

/-- The profile is not negative. -/
theorem profile_nonneg (r : ℝ) : 0 ≤ profile r := le_max_left _ _

/-- The profile vanishes from radius three on. -/
theorem profile_of_three_le {r : ℝ} (hr : 3 ≤ r) : profile r = 0 :=
  max_eq_left ((min_le_right _ _).trans (by linarith))

/-- Between `2/5` and `5/2` the profile is the inverse. -/
theorem profile_eq_inv {r : ℝ} (h₁ : 2 / 5 ≤ r) (h₂ : r ≤ 5 / 2) : profile r = r⁻¹ := by
  have h : r⁻¹ ≤ 3 - r := by
    rw [inv_eq_one_div, div_le_iff₀ (by linarith)]
    nlinarith
  rw [profile, min_eq_left h, max_eq_right (by positivity)]

/-- The profile is continuous off zero. -/
theorem continuousOn_profile : ContinuousOn profile {r | r ≠ 0} :=
  continuous_max.comp_continuousOn (continuousOn_const.prodMk (continuous_min.comp_continuousOn
    (continuousOn_inv₀.prodMk (continuousOn_const.sub continuousOn_id))))

/-- A positive value `t` is exceeded exactly below the radius where it is taken. -/
theorem profile_le_iff {r t : ℝ} (hr : 0 < r) (ht₁ : 2 / 5 ≤ t) (ht₂ : t ≤ 5 / 2) :
    profile r ≤ t ↔ t⁻¹ ≤ r := by
  have ht : 0 < t := by linarith
  constructor
  · intro h
    by_contra hlt
    rw [not_le] at hlt
    have h₃ : t⁻¹ ≤ 3 - t := by
      rw [inv_eq_one_div, div_le_iff₀ ht]
      nlinarith
    have : t < min r⁻¹ (3 - r) := lt_min ((lt_inv_comm₀ ht hr).2 hlt) (by linarith)
    exact absurd h (not_le.2 (this.trans_le (le_max_right _ _)))
  · intro h
    refine max_le ht.le ((min_le_left _ _).trans ?_)
    rwa [inv_le_comm₀ hr ht]

/-- A positive value `t` is taken exactly at the radius `t⁻¹`. -/
theorem profile_eq_iff {r t : ℝ} (hr : 0 < r) (ht₁ : 2 / 5 ≤ t) (ht₂ : t ≤ 5 / 2) :
    profile r = t ↔ r = t⁻¹ := by
  have ht : 0 < t := by linarith
  constructor
  · intro h
    refine le_antisymm ?_ ((profile_le_iff hr ht₁ ht₂).1 h.le)
    have h' : t ≤ min r⁻¹ (3 - r) := by
      rcases le_total (0 : ℝ) (min r⁻¹ (3 - r)) with h0 | h0
      · rw [profile, max_eq_right h0] at h; exact h.ge
      · rw [profile, max_eq_left h0] at h; linarith
    exact (le_inv_comm₀ ht hr).1 (h'.trans (min_le_left _ _))
  · rintro rfl
    rw [profile_eq_inv ((le_inv_comm₀ (by norm_num) ht).2 (by norm_num; linarith))
      ((inv_le_comm₀ ht (by norm_num)).2 (by norm_num; linarith)), inv_inv]

/-- The graph over the punctured plane. -/
def graphFun (ω : ℂ) : ℂ := ((profile ‖ω‖ / ‖ω‖ : ℝ) : ℂ) * conj ω

/-- The graph is zero from radius three on. -/
theorem graphFun_of_three_le {ω : ℂ} (h : 3 ≤ ‖ω‖) : graphFun ω = 0 := by
  simp [graphFun, profile_of_three_le h]

/-- The graph is continuous off the origin. -/
theorem continuousOn_graphFun : ContinuousOn graphFun {ω | ω ≠ 0} := by
  refine (Complex.continuous_ofReal.comp_continuousOn ?_).mul Complex.continuous_conj.continuousOn
  exact (continuousOn_profile.comp continuous_norm.continuousOn fun ω hω =>
    norm_ne_zero_iff.2 hω).div
    continuous_norm.continuousOn fun ω hω => norm_ne_zero_iff.2 hω

/-- In the middle range the graph is the inversion. -/
theorem graphFun_eq_inv {ω : ℂ} (h₁ : 2 / 5 ≤ ‖ω‖) (h₂ : ‖ω‖ ≤ 5 / 2) : graphFun ω = ω⁻¹ := by
  rw [graphFun, profile_eq_inv h₁ h₂, Complex.inv_def, Complex.normSq_eq_norm_sq]
  push_cast
  field_simp

/-- The positive solution `t` of `‖t + v‖ = 1`. -/
def reach (v : ℂ) : ℝ := √(1 - v.im ^ 2) - v.re

/-- For a small shift the solution lies between two fifths and five halves. -/
theorem reach_mem {v : ℂ} (hv : ‖v‖ < 1 / 2) : reach v ∈ Icc (2 / 5 : ℝ) (5 / 2) := by
  have hre := abs_le.1 ((Complex.abs_re_le_norm v).trans hv.le)
  have him := abs_le.1 ((Complex.abs_im_le_norm v).trans hv.le)
  have hsq : v.re ^ 2 + v.im ^ 2 < 1 / 4 := by
    have h := Complex.normSq_eq_norm_sq v
    rw [Complex.normSq_apply] at h
    nlinarith [norm_nonneg v]
  have h₁ : √(1 - v.im ^ 2) ≤ 1 := Real.sqrt_le_one.2 (by nlinarith)
  have h₂ : v.re + 2 / 5 ≤ √(1 - v.im ^ 2) := Real.le_sqrt_of_sq_le (by nlinarith)
  exact ⟨by rw [reach]; linarith, by rw [reach]; linarith⟩

/-- A nonnegative number plus a small shift is in the unit disc up to the solution. -/
theorem norm_add_le_one_iff {v : ℂ} (hv : ‖v‖ < 1 / 2) {s : ℝ} (hs : 0 ≤ s) :
    ‖(s : ℂ) + v‖ ≤ 1 ↔ s ≤ reach v := by
  have hsq : v.re ^ 2 + v.im ^ 2 < 1 / 4 := by
    have h := Complex.normSq_eq_norm_sq v
    rw [Complex.normSq_apply] at h
    nlinarith [norm_nonneg v]
  have hr := Real.sq_sqrt (show (0 : ℝ) ≤ 1 - v.im ^ 2 by nlinarith)
  have hr0 := Real.sqrt_nonneg (1 - v.im ^ 2)
  rw [← sq_le_one_iff₀ (norm_nonneg _), Complex.sq_norm, Complex.normSq_apply, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, zero_add, reach]
  constructor <;> intro h
  · nlinarith
  · nlinarith [sq_le_sq' (show -√(1 - v.im ^ 2) ≤ s + v.re by
      nlinarith [show v.re ^ 2 ≤ √(1 - v.im ^ 2) ^ 2 by nlinarith])
      (show s + v.re ≤ √(1 - v.im ^ 2) by linarith)]

/-- A nonnegative number plus a small shift is on the unit circle only at the solution. -/
theorem norm_add_eq_one_iff {v : ℂ} (hv : ‖v‖ < 1 / 2) {s : ℝ} (hs : 0 ≤ s) :
    ‖(s : ℂ) + v‖ = 1 ↔ s = reach v := by
  have hsq : v.re ^ 2 + v.im ^ 2 < 1 / 4 := by
    have h := Complex.normSq_eq_norm_sq v
    rw [Complex.normSq_apply] at h
    nlinarith [norm_nonneg v]
  have hr := Real.sq_sqrt (show (0 : ℝ) ≤ 1 - v.im ^ 2 by nlinarith)
  have hr0 := Real.sqrt_nonneg (1 - v.im ^ 2)
  rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, Complex.sq_norm, Complex.normSq_apply,
    Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, zero_add, reach]
  constructor
  · intro h
    rcases eq_or_eq_neg_of_sq_eq_sq (s + v.re) √(1 - v.im ^ 2) (by nlinarith) with e | e
    · linarith
    · nlinarith
  · rintro rfl
    nlinarith

/-- The radius of the edge of the graph shifted by `u` in the direction of `ω`. -/
def edgeRadius (u ω : ℂ) : ℝ := (reach (u * ω / ‖ω‖))⁻¹

/-- Multiplying by a direction keeps the norm. -/
theorem norm_mul_div_norm {u ω : ℂ} (hω : ω ≠ 0) : ‖u * ω / ‖ω‖‖ = ‖u‖ := by
  rw [norm_div, norm_mul, Complex.norm_real, norm_norm,
    mul_div_cancel_right₀ _ (norm_ne_zero_iff.2 hω)]

/-- The radius of the edge lies between two fifths and five halves. -/
theorem edgeRadius_mem {u ω : ℂ} (hu : ‖u‖ < 1 / 2) (hω : ω ≠ 0) :
    edgeRadius u ω ∈ Icc (2 / 5 : ℝ) (5 / 2) := by
  obtain ⟨h₁, h₂⟩ := reach_mem ((norm_mul_div_norm (u := u) hω).trans_lt hu)
  have h0 : 0 < reach (u * ω / ‖ω‖) := by linarith
  exact ⟨(le_inv_comm₀ (by norm_num) h0).2 (by norm_num; linarith),
    (inv_le_comm₀ h0 (by norm_num)).2 (by norm_num; linarith)⟩

/-- The norm of the shifted graph, computed along the direction of the point. -/
theorem norm_graph_eq {u ω : ℂ} (hω : ω ≠ 0) :
    ‖graphFun ω + u‖ = ‖(profile ‖ω‖ : ℂ) + u * ω / ‖ω‖‖ := by
  have hn : (‖ω‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hω)
  have e : (profile ‖ω‖ : ℂ) + u * ω / ‖ω‖ = (graphFun ω + u) * (ω / ‖ω‖) := by
    rw [graphFun, add_mul, mul_div_assoc]
    congr 1
    push_cast
    field_simp
    rw [mul_assoc, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
    push_cast
    ring
  rw [e, norm_mul, norm_div, Complex.norm_real, norm_norm,
    div_self (norm_ne_zero_iff.2 hω), mul_one]

/-- **The shifted graph lies in the disc exactly outside the edge.** -/
theorem norm_graph_le_one_iff {u ω : ℂ} (hu : ‖u‖ < 1 / 2) (hω : ω ≠ 0) :
    ‖graphFun ω + u‖ ≤ 1 ↔ edgeRadius u ω ≤ ‖ω‖ := by
  have hv := (norm_mul_div_norm (u := u) hω).trans_lt hu
  obtain ⟨h₁, h₂⟩ := reach_mem hv
  rw [norm_graph_eq hω, norm_add_le_one_iff hv (profile_nonneg _),
    profile_le_iff (norm_pos_iff.2 hω) h₁ h₂, edgeRadius]

/-- The shifted graph meets the circle exactly on the edge. -/
theorem norm_graph_eq_one_iff {u ω : ℂ} (hu : ‖u‖ < 1 / 2) (hω : ω ≠ 0) :
    ‖graphFun ω + u‖ = 1 ↔ ‖ω‖ = edgeRadius u ω := by
  have hv := (norm_mul_div_norm (u := u) hω).trans_lt hu
  obtain ⟨h₁, h₂⟩ := reach_mem hv
  rw [norm_graph_eq hω, norm_add_eq_one_iff hv (profile_nonneg _),
    profile_eq_iff (norm_pos_iff.2 hω) h₁ h₂, edgeRadius]

/-- The radius of the edge depends on the direction only. -/
theorem edgeRadius_smul {u ω : ℂ} {c : ℝ} (hc : 0 < c) :
    edgeRadius u ((c : ℂ) * ω) = edgeRadius u ω := by
  rw [edgeRadius, edgeRadius]
  congr 2
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc.le]
  push_cast
  rw [show u * ((c : ℂ) * ω) = (c : ℂ) * (u * ω) by ring,
    mul_div_mul_left _ _ (Complex.ofReal_ne_zero.2 hc.ne')]

/-- The radial map that takes the circle of radius `a` to that of radius `b` and fixes the points
of norm at least `3`. -/
def radialShift (a b : ℝ) (ω : ℂ) : ℂ :=
  ((1 + (b - a) * max 0 (3 - ‖ω‖) / ((3 - a) * ‖ω‖) : ℝ) : ℂ) * ω

/-- The radial map fixes the points of norm at least three. -/
theorem radialShift_of_three_le (a b : ℝ) {ω : ℂ} (h : 3 ≤ ‖ω‖) : radialShift a b ω = ω := by
  simp [radialShift, max_eq_left (sub_nonpos.2 h)]

/-- The factor of the radial map is positive. -/
theorem radialShift_factor_pos {a b : ℝ} (ha : a < 3) (hb : 0 < b) {ω : ℂ} (hω : ω ≠ 0)
    (h : a ≤ ‖ω‖) :
    0 < 1 + (b - a) * max 0 (3 - ‖ω‖) / ((3 - a) * ‖ω‖) := by
  have hn := norm_pos_iff.2 hω
  have hd : 0 < (3 - a) * ‖ω‖ := mul_pos (by linarith) hn
  rw [← mul_pos_iff_of_pos_right hd, add_mul, one_mul, div_mul_cancel₀ _ hd.ne']
  rcases le_total 0 (3 - ‖ω‖) with hm | hm
  · rw [max_eq_right hm]
    rcases h.eq_or_lt with rfl | h'
    · nlinarith [mul_pos hb (show 0 < 3 - ‖ω‖ by linarith)]
    · nlinarith [mul_nonneg hb.le hm]
  · rw [max_eq_left hm]; simpa using hd

/-- The norm of the image under the radial map. -/
theorem norm_radialShift {a b : ℝ} (ha : a < 3) (hb : 0 < b) {ω : ℂ} (hω : ω ≠ 0) (h : a ≤ ‖ω‖) :
    ‖radialShift a b ω‖ = ‖ω‖ + (b - a) * max 0 (3 - ‖ω‖) / (3 - a) := by
  rw [radialShift, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (radialShift_factor_pos ha hb hω h).le]
  have hn := (norm_pos_iff.2 hω).ne'
  have : 3 - a ≠ 0 := by linarith
  field_simp

/-- The radial map lands outside the target circle. -/
theorem le_norm_radialShift {a b : ℝ} (ha : a < 3) (hb : 0 < b) (hb3 : b < 3) {ω : ℂ}
    (hω : ω ≠ 0) (h : a ≤ ‖ω‖) : b ≤ ‖radialShift a b ω‖ := by
  rw [norm_radialShift ha hb hω h]
  rcases le_total 0 (3 - ‖ω‖) with hm | hm
  · rw [max_eq_right hm, ← sub_nonneg]
    have : 0 < 3 - a := by linarith
    rw [show ‖ω‖ + (b - a) * (3 - ‖ω‖) / (3 - a) - b =
      (‖ω‖ - a) * (3 - b) / (3 - a) by field_simp; ring]
    exact div_nonneg (mul_nonneg (by linarith) (by linarith)) this.le
  · rw [max_eq_left hm]; simp; linarith

/-- Shifting back. -/
theorem radialShift_radialShift {a b : ℝ} (ha : a < 3) (hb : 0 < b) (hb3 : b < 3) {ω : ℂ}
    (hω : ω ≠ 0) (h : a ≤ ‖ω‖) : radialShift b a (radialShift a b ω) = ω := by
  have hn := norm_radialShift ha hb hω h
  have hpos := radialShift_factor_pos ha hb hω h
  have hw := (norm_pos_iff.2 hω).ne'
  have hd : 3 - a ≠ 0 := by linarith
  have hd' : 3 - b ≠ 0 := by linarith
  rw [radialShift, radialShift, ← mul_assoc, ← Complex.ofReal_mul]
  conv_rhs => rw [← one_mul ω, ← Complex.ofReal_one]
  congr 2
  rw [show ((1 + (b - a) * max 0 (3 - ‖ω‖) / ((3 - a) * ‖ω‖) : ℝ) : ℂ) * ω =
    radialShift a b ω from rfl, hn]
  rcases le_total 0 (3 - ‖ω‖) with hm | hm
  · rw [max_eq_right hm]
    have e : 3 - (‖ω‖ + (b - a) * (3 - ‖ω‖) / (3 - a)) = (3 - b) * (3 - ‖ω‖) / (3 - a) := by
      field_simp
      ring
    have hne : ‖ω‖ + (b - a) * (3 - ‖ω‖) / (3 - a) ≠ 0 := by
      rw [show ‖ω‖ + (b - a) * (3 - ‖ω‖) / (3 - a) =
        (1 + (b - a) * (3 - ‖ω‖) / ((3 - a) * ‖ω‖)) * ‖ω‖ by field_simp]
      exact mul_ne_zero (by rw [max_eq_right hm] at hpos; exact hpos.ne') hw
    rw [max_eq_right (by rw [e]; exact div_nonneg (mul_nonneg (by linarith) hm) (by linarith)), e]
    set n := ‖ω‖ + (b - a) * (3 - ‖ω‖) / (3 - a) with hndef
    have h1 : 1 + (b - a) * (3 - ‖ω‖) / ((3 - a) * ‖ω‖) = n / ‖ω‖ := by
      rw [hndef]; field_simp
    have h2 : 1 + (a - b) * ((3 - b) * (3 - ‖ω‖) / (3 - a)) / ((3 - b) * n) = ‖ω‖ / n := by
      field_simp
      rw [hndef]
      field_simp
      ring
    rw [h1, h2]
    field_simp
  · rw [max_eq_left hm]
    simp [max_eq_left hm]

/-- The radial map keeps the radius of the edge. -/
theorem radialShift_edge {u ω : ℂ} {a b : ℝ} (ha : a < 3) (hb : 0 < b) (hω : ω ≠ 0)
    (h : a ≤ ‖ω‖) : edgeRadius u (radialShift a b ω) = edgeRadius u ω :=
  edgeRadius_smul (radialShift_factor_pos ha hb hω h)

/-- The radius of the edge is continuous in shift and point. -/
theorem continuousOn_edgeRadius :
    ContinuousOn (fun p : ℂ × ℂ => edgeRadius p.1 p.2) {p | ‖p.1‖ < 1 / 2 ∧ p.2 ≠ 0} := by
  refine ContinuousOn.inv₀ ?_ fun p hp =>
    (lt_of_lt_of_le (by norm_num) (reach_mem ((norm_mul_div_norm hp.2).trans_lt hp.1)).1).ne'
  have : Continuous reach := by unfold reach; fun_prop
  exact this.comp_continuousOn ((continuous_fst.mul continuous_snd).continuousOn.div
    (Complex.continuous_ofReal.comp continuous_snd.norm).continuousOn
    fun p hp => Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hp.2))

/-- The radial map is continuous in radii and point. -/
theorem continuousOn_radialShift :
    ContinuousOn (fun p : (ℝ × ℝ) × ℂ => radialShift p.1.1 p.1.2 p.2)
      {p | p.1.1 < 3 ∧ p.2 ≠ 0} := by
  refine (Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.add ?_)).mul
    continuous_snd.continuousOn
  refine ContinuousOn.div ?_ ?_ fun p hp =>
    mul_ne_zero (sub_ne_zero.2 hp.1.ne') (norm_ne_zero_iff.2 hp.2)
  · exact (by fun_prop : Continuous fun p : (ℝ × ℝ) × ℂ =>
      (p.1.2 - p.1.1) * max 0 (3 - ‖p.2‖)).continuousOn
  · exact (by fun_prop : Continuous fun p : (ℝ × ℝ) × ℂ => (3 - p.1.1) * ‖p.2‖).continuousOn

end FarTopology.Rank.Base

end
