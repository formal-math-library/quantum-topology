/-
Staircases of the plane: the lifts of the merged bands of the two smoothings of a crossing.
-/
import Canon.Lemmas.Skein.ChebyshevFrobenius.PlaneModel
import Canon.Lemmas.Skein.GridAnalysis
import Canon.Lemmas.Skein.Punctured.Cover
import Canon.Lemmas.Skein.StripSurgery
import Canon.Lemmas.Skein.CoverBand

/-!
# Staircases of the plane

In the plane model of a crossing (`Skein.KCF.planeModel`) the first band lies along the lines
`y ∈ ℤ + 1/2` and the second along the lines `x ∈ ℤ + 1/2`.  The merged band of the `0`-smoothing
of the crossing is the image of a staircase: a band which follows a horizontal line to a crossing
point, turns there into the vertical line, follows it to the next crossing point, and turns back
into a horizontal line.  In the coordinates `u = x + y`, `v = y - x` it is a band around the graph
`v = K u` of a function `K` of period `2`, with values in `(0, 1)`, which is `|u - k|` near an odd
integer `k` and `1 - |u - k|` near an even integer `k`, with the corners rounded.

* `Skein.KCF.roundAbs ν`: the absolute value rounded at the scale `1/ν`, by `Skein.smoothAbs`.
* `Skein.KCF.stairProfile ν`: the profile `K` with the corners rounded at the scale `1/ν`.  For
  `ν = 8` the corners are the arcs of the standard smoothing, seen in the window of the model.
* `Skein.KCF.stairMix ν θ`: the profile `(1 - θ) K_ν + θ K_8` between the sharp and the standard
  profile.
* `Skein.KCF.stair ν θ h`: the staircase ribbon `(s, t) ↦` the point with `u = 2 s + 1` and
  `v = K u + h t`; `Skein.KCF.stairBand` is the same with the transverse variable cut off by
  `Skein.StripSurgery.clamp`, so that all its values lie near the staircase.
-/

open scoped ContDiff Topology
open Set

noncomputable section

namespace Skein.KCF

open Skein.Punctured Skein.StripSurgery

/-! ### The signed distance from the half-integers -/

/-- The signed distance from the nearest half-integer of a number at distance less than `1/2`
from the half-integer `m + 1/2`. -/
theorem offHalf_eq (m : ℤ) {x a : ℝ} (hx : x = m + 1 / 2 + a) (ha : |a| < 1 / 2) :
    offHalf x = a := by
  have h := abs_lt.1 ha
  have hr : round (x - 1 / 2) = m := by
    rw [round_eq_iff]
    constructor <;> linarith [h.1, h.2]
  rw [offHalf, hr, hx]
  ring

/-- The signed distance from the nearest half-integer is at most `1/2` in absolute value. -/
theorem abs_offHalf_le (x : ℝ) : |offHalf x| ≤ 1 / 2 :=
  abs_sub_round (x - 1 / 2)

/-- The signed distance from the nearest half-integer has period `1`. -/
theorem offHalf_add_int (x : ℝ) (m : ℤ) : offHalf (x + m) = offHalf x := by
  have h : x + m - 1 / 2 = x - 1 / 2 + m := by ring
  rw [offHalf, offHalf, h, round_add_intCast]
  push_cast
  ring

/-! ### The rounded absolute value -/

/-- The absolute value with its corner rounded at the scale `1/ν`: `w ↦ smoothAbs (ν w) / ν`. -/
def roundAbs (ν w : ℝ) : ℝ :=
  smoothAbs (ν * w) / ν

/-- The rounded absolute value is smooth. -/
theorem contDiff_roundAbs (ν : ℝ) : ContDiff ℝ ∞ (roundAbs ν) :=
  (contDiff_smoothAbs.comp (contDiff_const.mul contDiff_id)).div_const ν

/-- Away from the corner the rounded absolute value is the absolute value. -/
theorem roundAbs_eq_abs {ν w : ℝ} (hν : 0 < ν) (h : 3 / 2 ≤ ν * |w|) : roundAbs ν w = |w| := by
  have h' : 3 / 2 ≤ |ν * w| := by rwa [abs_mul, abs_of_pos hν]
  rw [roundAbs, smoothAbs_eq_abs_of_le h', abs_mul, abs_of_pos hν]
  field_simp

/-- The rounded absolute value is at least the absolute value. -/
theorem abs_le_roundAbs {ν : ℝ} (hν : 0 < ν) (w : ℝ) : |w| ≤ roundAbs ν w := by
  rw [roundAbs, le_div_iff₀ hν]
  calc |w| * ν = |ν * w| := by rw [abs_mul, abs_of_pos hν]; ring
    _ ≤ smoothAbs (ν * w) := abs_le_smoothAbs _

/-- The rounded absolute value exceeds the absolute value by at most `1/ν`. -/
theorem roundAbs_le {ν : ℝ} (hν : 0 < ν) (w : ℝ) : roundAbs ν w ≤ |w| + 1 / ν := by
  rw [roundAbs, div_le_iff₀ hν]
  calc smoothAbs (ν * w) ≤ |ν * w| + 1 := smoothAbs_le _
    _ = (|w| + 1 / ν) * ν := by rw [abs_mul, abs_of_pos hν]; field_simp

/-- The rounded absolute value is at least `1/ν`. -/
theorem one_div_le_roundAbs {ν : ℝ} (hν : 0 < ν) (w : ℝ) : 1 / ν ≤ roundAbs ν w :=
  div_le_div_of_nonneg_right (one_le_smoothAbs _) hν.le

/-! ### The profile of a staircase -/

/-- One period of the profile of a staircase, centred at its lower corner:
`2 + roundAbs ν τ - roundAbs ν (τ - 1) - roundAbs ν (τ + 1)`. -/
def stairArch (ν τ : ℝ) : ℝ :=
  2 + roundAbs ν τ - roundAbs ν (τ - 1) - roundAbs ν (τ + 1)

/-- The arch is smooth. -/
theorem contDiff_stairArch (ν : ℝ) : ContDiff ℝ ∞ (stairArch ν) := by
  unfold stairArch
  exact ((contDiff_const.add (contDiff_roundAbs ν)).sub
    ((contDiff_roundAbs ν).comp (contDiff_id.sub contDiff_const))).sub
    ((contDiff_roundAbs ν).comp (contDiff_id.add contDiff_const))

/-- Near its lower corner the arch is the rounded absolute value. -/
theorem stairArch_of_abs_le {ν τ : ℝ} (hν : 6 ≤ ν) (h : |τ| ≤ 3 / 4) :
    stairArch ν τ = roundAbs ν τ := by
  have hν0 : 0 < ν := by linarith
  have h' := abs_le.1 h
  have h1 : roundAbs ν (τ - 1) = 1 - τ := by
    rw [roundAbs_eq_abs hν0, abs_of_nonpos (by linarith)]
    · ring
    · rw [abs_of_nonpos (by linarith)]
      nlinarith
  have h2 : roundAbs ν (τ + 1) = τ + 1 := by
    rw [roundAbs_eq_abs hν0, abs_of_nonneg (by linarith)]
    rw [abs_of_nonneg (by linarith)]
    nlinarith
  rw [stairArch, h1, h2]
  ring

/-- To the right of its lower corner the arch is one minus the rounded absolute value centred at
the upper corner `1`. -/
theorem stairArch_of_pos {ν τ : ℝ} (hν : 6 ≤ ν) (h1 : 1 / 4 ≤ τ) :
    stairArch ν τ = 1 - roundAbs ν (τ - 1) := by
  have hν0 : 0 < ν := by linarith
  have e1 : roundAbs ν τ = τ := by
    rw [roundAbs_eq_abs hν0, abs_of_nonneg (by linarith)]
    rw [abs_of_nonneg (by linarith)]
    nlinarith
  have e2 : roundAbs ν (τ + 1) = τ + 1 := by
    rw [roundAbs_eq_abs hν0, abs_of_nonneg (by linarith)]
    rw [abs_of_nonneg (by linarith)]
    nlinarith
  rw [stairArch, e1, e2]
  ring

/-- To the left of its lower corner the arch is one minus the rounded absolute value centred at
the upper corner `-1`. -/
theorem stairArch_of_neg {ν τ : ℝ} (hν : 6 ≤ ν) (h2 : τ ≤ -(1 / 4)) :
    stairArch ν τ = 1 - roundAbs ν (τ + 1) := by
  have hν0 : 0 < ν := by linarith
  have e1 : roundAbs ν τ = -τ := by
    rw [roundAbs_eq_abs hν0, abs_of_nonpos (by linarith)]
    rw [abs_of_nonpos (by linarith)]
    nlinarith
  have e2 : roundAbs ν (τ - 1) = 1 - τ := by
    rw [roundAbs_eq_abs hν0, abs_of_nonpos (by linarith)]
    · ring
    · rw [abs_of_nonpos (by linarith)]
      nlinarith
  rw [stairArch, e1, e2]
  ring

/-- The arch continues itself with the period `2`. -/
theorem stairArch_add_two {ν τ : ℝ} (hν : 6 ≤ ν) (h1 : -(7 / 4) ≤ τ) (h2 : τ ≤ -(1 / 4)) :
    stairArch ν (τ + 2) = stairArch ν τ := by
  rw [stairArch_of_neg hν h2, stairArch_of_pos hν (by linarith)]
  congr 2
  ring

/-- The profile of a staircase with corners rounded at the scale `1/ν`: the function of period
`2` which is the arch `Skein.KCF.stairArch ν` of `u - 1` for `|u - 1| ≤ 1`. -/
def stairProfile (ν u : ℝ) : ℝ :=
  stairArch ν (u - 1 - 2 * round ((u - 1) / 2))

/-- The profile has the period `2`. -/
theorem stairProfile_add_int (ν u : ℝ) (k : ℤ) :
    stairProfile ν (u + 2 * k) = stairProfile ν u := by
  have h : (u + 2 * k - 1) / 2 = (u - 1) / 2 + k := by ring
  rw [stairProfile, stairProfile, h, round_add_intCast]
  congr 1
  push_cast
  ring

/-- The profile is the arch on every window of half-length `7/4` about an odd integer. -/
theorem stairProfile_eq {ν u : ℝ} (hν : 6 ≤ ν) (n : ℤ) (h : |u - 1 - 2 * n| ≤ 7 / 4) :
    stairProfile ν u = stairArch ν (u - 1 - 2 * n) := by
  have h' := abs_le.1 h
  set τ : ℝ := u - 1 - 2 * n with hτ
  have hu : u = τ + 1 + 2 * n := by rw [hτ]; ring
  have hprof : stairProfile ν u = stairProfile ν (τ + 1) := by
    rw [hu]
    exact stairProfile_add_int ν (τ + 1) n
  rw [hprof, stairProfile]
  have e : τ + 1 - 1 = τ := by ring
  rw [e]
  set m : ℤ := round (τ / 2) with hm
  have hr := abs_le.1 (abs_sub_round (τ / 2))
  rw [← hm] at hr
  have hm1 : (-2 : ℝ) < m := by linarith [hr.1, hr.2, h'.1, h'.2]
  have hm2 : (m : ℝ) < 2 := by linarith [hr.1, hr.2, h'.1, h'.2]
  have hm1' : (-2 : ℤ) < m := by exact_mod_cast hm1
  have hm2' : m < 2 := by exact_mod_cast hm2
  have hcases : m = -1 ∨ m = 0 ∨ m = 1 := by omega
  rcases hcases with h0 | h0 | h0
  · rw [h0] at hr ⊢
    push_cast at hr ⊢
    have e' : τ - 2 * -1 = τ + 2 := by ring
    rw [e']
    exact stairArch_add_two hν h'.1 (by linarith [hr.1, hr.2])
  · rw [h0]
    simp
  · rw [h0] at hr ⊢
    push_cast at hr ⊢
    have e' : τ = (τ - 2 * 1) + 2 := by ring
    nth_rewrite 2 [e']
    exact (stairArch_add_two hν (by linarith [hr.1, hr.2]) (by linarith [h'.2])).symm

/-- The profile is smooth. -/
theorem contDiff_stairProfile {ν : ℝ} (hν : 6 ≤ ν) : ContDiff ℝ ∞ (stairProfile ν) := by
  rw [contDiff_iff_contDiffAt]
  intro u₀
  set n : ℤ := round ((u₀ - 1) / 2) with hn
  have hr := abs_le.1 (abs_sub_round ((u₀ - 1) / 2))
  rw [← hn] at hr
  have h1 : ContDiff ℝ ∞ fun u : ℝ => stairArch ν (u - 1 - 2 * n) :=
    (contDiff_stairArch ν).comp ((contDiff_id.sub contDiff_const).sub contDiff_const)
  refine h1.contDiffAt.congr_of_eventuallyEq ?_
  have hopen : Metric.ball u₀ (3 / 4) ∈ 𝓝 u₀ := Metric.ball_mem_nhds _ (by norm_num)
  filter_upwards [hopen] with u hu
  rw [Metric.mem_ball, Real.dist_eq] at hu
  have hu' := abs_lt.1 hu
  exact stairProfile_eq hν n (abs_le.2 ⟨by linarith [hr.1, hr.2, hu'.1], by
    linarith [hr.1, hr.2, hu'.2]⟩)

/-- Near an odd integer the profile is the rounded absolute value. -/
theorem stairProfile_of_odd {ν u : ℝ} (hν : 6 ≤ ν) (n : ℤ) (h : |u - (2 * n + 1)| ≤ 3 / 4) :
    stairProfile ν u = roundAbs ν (u - (2 * n + 1)) := by
  have e : u - 1 - 2 * n = u - (2 * n + 1) := by ring
  have h' : |u - 1 - 2 * n| ≤ 3 / 4 := by rwa [e]
  rw [stairProfile_eq hν n (h'.trans (by norm_num)), stairArch_of_abs_le hν h', e]

/-- Near an even integer the profile is one minus the rounded absolute value. -/
theorem stairProfile_of_even {ν u : ℝ} (hν : 6 ≤ ν) (n : ℤ) (h : |u - 2 * n| ≤ 3 / 4) :
    stairProfile ν u = 1 - roundAbs ν (u - 2 * n) := by
  have h' := abs_le.1 h
  have e : u - 1 - 2 * ((n - 1 : ℤ) : ℝ) = u - 2 * n + 1 := by push_cast; ring
  have hle : |u - 1 - 2 * ((n - 1 : ℤ) : ℝ)| ≤ 7 / 4 := by
    rw [e]
    exact abs_le.2 ⟨by linarith [h'.1], by linarith [h'.2]⟩
  rw [stairProfile_eq hν (n - 1) hle, e,
    stairArch_of_pos hν (by linarith [h'.1])]
  congr 2
  ring

/-! ### The profiles between the sharp and the standard one -/

/-- The profile between the sharp profile `stairProfile ν` (at `θ = 0`) and the standard profile
`stairProfile 8` (at `θ = 1`). -/
def stairMix (ν θ u : ℝ) : ℝ :=
  (1 - θ) * stairProfile ν u + θ * stairProfile 8 u

/-- At `θ = 0` the mixed profile is the sharp one. -/
theorem stairMix_zero (ν u : ℝ) : stairMix ν 0 u = stairProfile ν u := by
  simp [stairMix]

/-- At `θ = 1` the mixed profile is the standard one. -/
theorem stairMix_one (ν u : ℝ) : stairMix ν 1 u = stairProfile 8 u := by
  simp [stairMix]

/-- The mixed profiles have the period `2`. -/
theorem stairMix_add_int (ν θ u : ℝ) (k : ℤ) : stairMix ν θ (u + 2 * k) = stairMix ν θ u := by
  rw [stairMix, stairMix, stairProfile_add_int, stairProfile_add_int]

/-- The mixed profiles are smooth, jointly in `θ` and `u`. -/
theorem contDiff_stairMix {ν : ℝ} (hν : 6 ≤ ν) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => stairMix ν p.1 p.2 := by
  unfold stairMix
  exact ((contDiff_const.sub contDiff_fst).mul ((contDiff_stairProfile hν).comp contDiff_snd)).add
    (contDiff_fst.mul ((contDiff_stairProfile (by norm_num)).comp contDiff_snd))

/-- Near an odd integer `k` a mixed profile lies between `|u - k|` and `|u - k| + 1/8`, is at
least `1/ν`, and is `|u - k|` at distance at least `3/16` from `k`. -/
theorem stairMix_of_odd {ν θ u : ℝ} (hν : 8 ≤ ν) (hθ : θ ∈ Icc (0 : ℝ) 1) (n : ℤ)
    (h : |u - (2 * n + 1)| ≤ 3 / 4) :
    |u - (2 * n + 1)| ≤ stairMix ν θ u ∧ 1 / ν ≤ stairMix ν θ u ∧
      stairMix ν θ u ≤ |u - (2 * n + 1)| + 1 / 8 ∧
      (3 / 16 ≤ |u - (2 * n + 1)| → stairMix ν θ u = |u - (2 * n + 1)|) := by
  have hν0 : 0 < ν := by linarith
  have h8 : (0 : ℝ) < 8 := by norm_num
  have hθ0 := hθ.1
  have hθ1 : 0 ≤ 1 - θ := by linarith [hθ.2]
  set w : ℝ := u - (2 * n + 1) with hw
  rw [stairMix, stairProfile_of_odd (by linarith) n h, stairProfile_of_odd (by norm_num) n h,
    ← hw]
  have a1 := abs_le_roundAbs hν0 w
  have a2 := abs_le_roundAbs h8 w
  have b1 := roundAbs_le hν0 w
  have b2 := roundAbs_le h8 w
  have c1 := one_div_le_roundAbs hν0 w
  have c2 := one_div_le_roundAbs h8 w
  have hν8 : 1 / ν ≤ 1 / 8 := one_div_le_one_div_of_le h8 hν
  refine ⟨by nlinarith, by nlinarith, by nlinarith, fun h3 => ?_⟩
  have e1 : roundAbs ν w = |w| := roundAbs_eq_abs hν0 (by nlinarith)
  have e2 : roundAbs 8 w = |w| := roundAbs_eq_abs h8 (by linarith)
  rw [e1, e2]
  ring

/-- Near an even integer `k` one minus a mixed profile lies between `|u - k|` and
`|u - k| + 1/8`, is at least `1/ν`, and is `|u - k|` at distance at least `3/16` from `k`. -/
theorem stairMix_of_even {ν θ u : ℝ} (hν : 8 ≤ ν) (hθ : θ ∈ Icc (0 : ℝ) 1) (n : ℤ)
    (h : |u - 2 * n| ≤ 3 / 4) :
    |u - 2 * n| ≤ 1 - stairMix ν θ u ∧ 1 / ν ≤ 1 - stairMix ν θ u ∧
      1 - stairMix ν θ u ≤ |u - 2 * n| + 1 / 8 ∧
      (3 / 16 ≤ |u - 2 * n| → 1 - stairMix ν θ u = |u - 2 * n|) := by
  have hν0 : 0 < ν := by linarith
  have h8 : (0 : ℝ) < 8 := by norm_num
  have hθ0 := hθ.1
  have hθ1 : 0 ≤ 1 - θ := by linarith [hθ.2]
  set w : ℝ := u - 2 * n with hw
  rw [stairMix, stairProfile_of_even (by linarith) n h, stairProfile_of_even (by norm_num) n h,
    ← hw]
  have a1 := abs_le_roundAbs hν0 w
  have a2 := abs_le_roundAbs h8 w
  have b1 := roundAbs_le hν0 w
  have b2 := roundAbs_le h8 w
  have c1 := one_div_le_roundAbs hν0 w
  have c2 := one_div_le_roundAbs h8 w
  have hν8 : 1 / ν ≤ 1 / 8 := one_div_le_one_div_of_le h8 hν
  refine ⟨by nlinarith, by nlinarith, by nlinarith, fun h3 => ?_⟩
  have e1 : roundAbs ν w = |w| := roundAbs_eq_abs hν0 (by nlinarith)
  have e2 : roundAbs 8 w = |w| := roundAbs_eq_abs h8 (by linarith)
  rw [e1, e2]
  ring

/-- Every real number is at distance at most `1/2` from an odd or from an even integer. -/
theorem exists_odd_or_even (u : ℝ) :
    (∃ n : ℤ, |u - (2 * n + 1)| ≤ 1 / 2) ∨ ∃ n : ℤ, |u - 2 * n| ≤ 1 / 2 := by
  have hr := abs_sub_round u
  rcases Int.even_or_odd' (round u) with ⟨n, hn | hn⟩
  · refine Or.inr ⟨n, ?_⟩
    rw [hn] at hr
    push_cast at hr
    exact hr
  · refine Or.inl ⟨n, ?_⟩
    rw [hn] at hr
    push_cast at hr
    exact hr

/-- The mixed profiles take their values in `[1/ν, 1 - 1/ν]`. -/
theorem stairMix_mem_Icc {ν θ : ℝ} (hν : 8 ≤ ν) (hθ : θ ∈ Icc (0 : ℝ) 1) (u : ℝ) :
    stairMix ν θ u ∈ Icc (1 / ν) (1 - 1 / ν) := by
  have h8 : (0 : ℝ) < 8 := by norm_num
  have hν8 : 1 / ν ≤ 1 / 8 := one_div_le_one_div_of_le h8 hν
  rcases exists_odd_or_even u with ⟨n, hn⟩ | ⟨n, hn⟩
  · obtain ⟨-, h2, h3, -⟩ := stairMix_of_odd hν hθ n (hn.trans (by norm_num))
    exact ⟨h2, by linarith⟩
  · obtain ⟨-, h2, h3, -⟩ := stairMix_of_even hν hθ n (hn.trans (by norm_num))
    exact ⟨by linarith, by linarith⟩

/-! ### The staircase ribbon -/

/-- The staircase ribbon with the profile `stairMix ν θ` and the half-width `h`: the point of
parameters `(s, t)` has the coordinates `u = x + y = 2 s + 1` and
`v = y - x = stairMix ν θ u + h t`. -/
def stair (ν θ h : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  ((2 * p.1 + 1 - (stairMix ν θ (2 * p.1 + 1) + h * p.2)) / 2,
    (2 * p.1 + 1 + (stairMix ν θ (2 * p.1 + 1) + h * p.2)) / 2)

/-- The coordinate `u = x + y` of a point of the staircase ribbon. -/
theorem stair_fst_add_snd (ν θ h : ℝ) (p : ℝ × ℝ) :
    (stair ν θ h p).1 + (stair ν θ h p).2 = 2 * p.1 + 1 := by
  simp only [stair]
  ring

/-- The coordinate `v = y - x` of a point of the staircase ribbon. -/
theorem stair_snd_sub_fst (ν θ h : ℝ) (p : ℝ × ℝ) :
    (stair ν θ h p).2 - (stair ν θ h p).1 = stairMix ν θ (2 * p.1 + 1) + h * p.2 := by
  simp only [stair]
  ring

/-- One turn of the lengthwise variable moves the staircase ribbon by the vector `(1, 1)`. -/
theorem stair_add_one (ν θ h s t : ℝ) : stair ν θ h (s + 1, t) = stair ν θ h (s, t) + (1, 1) := by
  have e : 2 * (s + 1) + 1 = 2 * s + 1 + 2 * ((1 : ℤ) : ℝ) := by push_cast; ring
  simp only [stair, e, stairMix_add_int, Prod.mk_add_mk, Prod.mk.injEq]
  constructor <;> push_cast <;> ring

/-- Changing the half-width of a staircase ribbon rescales its transverse variable. -/
theorem stair_mul (ν θ h w s t : ℝ) : stair ν θ (w * h) (s, t) = stair ν θ h (s, w * t) := by
  have e : w * h * t = h * (w * t) := by ring
  simp only [stair, e]

/-- The staircase ribbons are smooth, jointly in `θ` and the two variables. -/
theorem contDiff_stair_family {ν : ℝ} (hν : 6 ≤ ν) (h : ℝ) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => stair ν p.1 h p.2 := by
  have hu : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => 2 * p.2.1 + 1 :=
    (contDiff_const.mul contDiff_snd.fst).add contDiff_const
  have hK : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => stairMix ν p.1 (2 * p.2.1 + 1) :=
    (contDiff_stairMix hν).comp (contDiff_fst.prodMk hu)
  have hv : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => stairMix ν p.1 (2 * p.2.1 + 1) + h * p.2.2 :=
    hK.add (contDiff_const.mul contDiff_snd.snd)
  unfold stair
  exact ((hu.sub hv).div_const 2).prodMk ((hu.add hv).div_const 2)

/-- A staircase ribbon is smooth. -/
theorem contDiff_stair {ν : ℝ} (hν : 6 ≤ ν) (θ h : ℝ) : ContDiff ℝ ∞ (stair ν θ h) :=
  (contDiff_stair_family hν h).comp (contDiff_const.prodMk contDiff_id)

/-- A staircase ribbon of nonzero half-width has injective derivative at every point: the
coordinates `u`, `v` recover the parameters. -/
theorem injective_fderiv_stair {ν : ℝ} (hν : 6 ≤ ν) (θ : ℝ) {h : ℝ} (hh : h ≠ 0) (p : ℝ × ℝ) :
    Function.Injective (fderiv ℝ (stair ν θ h) p) := by
  set g : ℝ × ℝ → ℝ × ℝ := fun q =>
    ((q.1 + q.2 - 1) / 2, (q.2 - q.1 - stairMix ν θ (q.1 + q.2)) / h) with hg
  have hgc : ContDiff ℝ ∞ g := by
    have hK : ContDiff ℝ ∞ fun q : ℝ × ℝ => stairMix ν θ (q.1 + q.2) :=
      (contDiff_stairMix hν).comp (contDiff_const.prodMk (contDiff_fst.add contDiff_snd))
    exact (((contDiff_fst.add contDiff_snd).sub contDiff_const).div_const 2).prodMk
      (((contDiff_snd.sub contDiff_fst).sub hK).div_const h)
  have hgf : g ∘ stair ν θ h = id := by
    funext q
    simp only [hg, Function.comp_apply, id_eq, stair_fst_add_snd]
    have e := stair_snd_sub_fst ν θ h q
    refine Prod.ext ?_ ?_
    · simp
    · show ((stair ν θ h q).2 - (stair ν θ h q).1 - stairMix ν θ (2 * q.1 + 1)) / h = q.2
      rw [e]
      field_simp
      ring
  have hd : (fderiv ℝ g (stair ν θ h p)).comp (fderiv ℝ (stair ν θ h) p) =
      ContinuousLinearMap.id ℝ (ℝ × ℝ) := by
    rw [← fderiv_comp p ((hgc.differentiable (by simp)) _)
      ((contDiff_stair hν θ h).differentiable (by simp) p), hgf]
    exact fderiv_id
  intro w w' hww
  have := congrArg (fderiv ℝ g (stair ν θ h p)) hww
  rwa [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply, hd] at this

/-- The staircase ribbon lies between the diagonals `y - x = 0` and `y - x = 1`, as long as its
half-width is less than the height `1/ν` of the corners. -/
theorem stair_snd_sub_fst_mem_Ioo {ν θ h : ℝ} (hν : 8 ≤ ν) (hθ : θ ∈ Icc (0 : ℝ) 1)
    {p : ℝ × ℝ} (hp : |h * p.2| < 1 / ν) :
    (stair ν θ h p).2 - (stair ν θ h p).1 ∈ Ioo (0 : ℝ) 1 := by
  have hK := stairMix_mem_Icc hν hθ (2 * p.1 + 1)
  have hp' := abs_lt.1 hp
  rw [stair_snd_sub_fst]
  exact ⟨by linarith [hK.1, hp'.1], by linarith [hK.2, hp'.2]⟩

/-- The staircase ribbon avoids the lattice. -/
theorem stair_notMem_lattice {ν θ h : ℝ} (hν : 8 ≤ ν) (hθ : θ ∈ Icc (0 : ℝ) 1) {p : ℝ × ℝ}
    (hp : |h * p.2| < 1 / ν) : stair ν θ h p ∉ lattice := by
  intro hl
  obtain ⟨m, n, h1, h2⟩ := Cover.mem_lattice_iff_exists.1 hl
  have hv := stair_snd_sub_fst_mem_Ioo hν hθ hp
  rw [h1, h2] at hv
  have h3 : (0 : ℤ) < n - m := by exact_mod_cast hv.1
  have h4 : n - m < (1 : ℤ) := by exact_mod_cast hv.2
  omega

/-- Two points of a staircase ribbon which differ by a lattice vector have the same transverse
parameter, and lengthwise parameters which differ by an integer. -/
theorem stair_sub_mem_lattice {ν θ h : ℝ} (hν : 8 ≤ ν) (hθ : θ ∈ Icc (0 : ℝ) 1) {p p' : ℝ × ℝ}
    (hp : |h * p.2| < 1 / ν) (hp' : |h * p'.2| < 1 / ν)
    (hl : stair ν θ h p - stair ν θ h p' ∈ lattice) :
    h * p.2 = h * p'.2 ∧ ∃ k : ℤ, p'.1 = p.1 + k := by
  obtain ⟨m, n, h1, h2⟩ := Cover.mem_lattice_iff_exists.1 hl
  simp only [Prod.fst_sub, Prod.snd_sub] at h1 h2
  have hv := stair_snd_sub_fst_mem_Ioo hν hθ hp
  have hv' := stair_snd_sub_fst_mem_Ioo hν hθ hp'
  have hnm : n = m := by
    have h3 : ((n - m : ℤ) : ℝ) < 1 := by push_cast; linarith [hv.1, hv.2, hv'.1, hv'.2]
    have h4 : (-1 : ℝ) < ((n - m : ℤ) : ℝ) := by push_cast; linarith [hv.1, hv.2, hv'.1, hv'.2]
    have h3' : n - m < 1 := by exact_mod_cast h3
    have h4' : -1 < n - m := by exact_mod_cast h4
    omega
  subst hnm
  have hu := stair_fst_add_snd ν θ h p
  have hu' := stair_fst_add_snd ν θ h p'
  have hs : p'.1 = p.1 + ((-n : ℤ) : ℝ) := by push_cast; linarith
  refine ⟨?_, -n, hs⟩
  have e : 2 * p.1 + 1 = 2 * p'.1 + 1 + 2 * ((n : ℤ) : ℝ) := by rw [hs]; push_cast; ring
  have hvv := stair_snd_sub_fst ν θ h p
  have hvv' := stair_snd_sub_fst ν θ h p'
  rw [e, stairMix_add_int] at hvv
  linarith

/-- The centre line of a staircase ribbon is the lift of a simple closed curve of slope `(1, 1)`
of the punctured torus. -/
theorem isPLoop_stair {ν θ : ℝ} (hν : 8 ≤ ν) (hθ : θ ∈ Icc (0 : ℝ) 1) (h : ℝ) :
    IsPLoop (fun s => stair ν θ h (s, 0)) (1, 1) := by
  have hν0 : (0 : ℝ) < 1 / ν := by
    have : (0 : ℝ) < ν := by linarith
    positivity
  have h0 : ∀ s : ℝ, |h * ((s, (0 : ℝ)) : ℝ × ℝ).2| < 1 / ν := fun s => by simpa using hν0
  have hc : ContDiff ℝ ∞ fun s : ℝ => stair ν θ h (s, 0) :=
    (contDiff_stair (by linarith) θ h).comp (contDiff_id.prodMk contDiff_const)
  refine ⟨hc, fun s => ?_, fun s hd => ?_, fun s => stair_notMem_lattice hν hθ (h0 s),
    fun s s' hl => (stair_sub_mem_lattice hν hθ (h0 s) (h0 s') hl).2⟩
  · show stair ν θ h (s + 1, 0) = stair ν θ h (s, 0) + _
    rw [stair_add_one]
    simp
  · set L : ℝ × ℝ →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ
      with hL
    have hsum : (fun s : ℝ => L (stair ν θ h (s, 0))) = fun s : ℝ => 2 * s + 1 :=
      funext fun s => stair_fst_add_snd ν θ h (s, 0)
    have hda : HasDerivAt (fun s : ℝ => stair ν θ h (s, 0)) 0 s := by
      rw [← hd]
      exact (hc.differentiable (by simp) s).hasDerivAt
    have h1 : HasDerivAt (fun s : ℝ => L (stair ν θ h (s, 0))) (L 0) s :=
      L.hasFDerivAt.comp_hasDerivAt s hda
    rw [hsum, map_zero] at h1
    have h2 : HasDerivAt (fun s : ℝ => 2 * s + 1) 2 s := by
      simpa using ((hasDerivAt_id s).const_mul 2).add_const 1
    have := h1.unique h2
    norm_num at this

/-! ### The region of the staircase ribbons -/

/-- The position of a point of a staircase ribbon of half-width at most `1/16`: either it lies
near a corner, inside the square of half-side `9/32` about the centre of a window, or it lies on
a straight part of the ribbon, at the signed distance `h t / 2` from a line `y ∈ ℤ + 1/2` or
`-(h t) / 2` from a line `x ∈ ℤ + 1/2`. -/
theorem stair_offHalf_cases {ν θ h : ℝ} (hν : 8 ≤ ν) (hθ : θ ∈ Icc (0 : ℝ) 1) {p : ℝ × ℝ}
    (hp : |h * p.2| ≤ 1 / 16) :
    (|offHalf (stair ν θ h p).1| ≤ 9 / 32 ∧ |offHalf (stair ν θ h p).2| ≤ 9 / 32) ∨
      offHalf (stair ν θ h p).2 = h * p.2 / 2 ∨ offHalf (stair ν θ h p).1 = -(h * p.2) / 2 := by
  have hp' := abs_le.1 hp
  set u : ℝ := 2 * p.1 + 1 with hu
  set η : ℝ := h * p.2 with hη
  set K : ℝ := stairMix ν θ u with hK
  have hx : (stair ν θ h p).1 = (u - (K + η)) / 2 := rfl
  have hy : (stair ν θ h p).2 = (u + (K + η)) / 2 := rfl
  rcases exists_odd_or_even u with ⟨n, hn⟩ | ⟨n, hn⟩
  · obtain ⟨a, -, c, d⟩ := stairMix_of_odd hν hθ n (hn.trans (by norm_num))
    rw [← hK] at a c d
    set w : ℝ := u - (2 * n + 1) with hw
    have ex : (stair ν θ h p).1 = n + 1 / 2 + (w - K - η) / 2 := by rw [hx, hw]; ring
    have ey : (stair ν θ h p).2 = n + 1 / 2 + (w + K + η) / 2 := by rw [hy, hw]; ring
    rcases le_or_gt (3 / 16) |w| with h3 | h3
    · have hKw := d h3
      rcases abs_cases w with ⟨e, -⟩ | ⟨e, -⟩
      · have e2 : (w - K - η) / 2 = -η / 2 := by rw [hKw, e]; ring
        rw [e2] at ex
        exact Or.inr (Or.inr (offHalf_eq n ex (by rw [abs_lt]; constructor <;> linarith)))
      · have e2 : (w + K + η) / 2 = η / 2 := by rw [hKw, e]; ring
        rw [e2] at ey
        exact Or.inr (Or.inl (offHalf_eq n ey (by rw [abs_lt]; constructor <;> linarith)))
    · have hw' := abs_lt.1 h3
      have hK0 : 0 ≤ K := (abs_nonneg _).trans a
      have hK1 : K ≤ 5 / 16 := by linarith
      have hoffx := offHalf_eq n ex (by rw [abs_lt]; constructor <;> linarith)
      have hoffy := offHalf_eq n ey (by rw [abs_lt]; constructor <;> linarith)
      refine Or.inl ⟨?_, ?_⟩
      · rw [hoffx, abs_le]
        constructor <;> linarith
      · rw [hoffy, abs_le]
        constructor <;> linarith
  · obtain ⟨a, -, c, d⟩ := stairMix_of_even hν hθ n (hn.trans (by norm_num))
    rw [← hK] at a c d
    set w : ℝ := u - 2 * n with hw
    have ex : (stair ν θ h p).1 = ((n - 1 : ℤ) : ℝ) + 1 / 2 + (w + (1 - K) - η) / 2 := by
      rw [hx, hw]
      push_cast
      ring
    have ey : (stair ν θ h p).2 = n + 1 / 2 + (w - (1 - K) + η) / 2 := by rw [hy, hw]; ring
    rcases le_or_gt (3 / 16) |w| with h3 | h3
    · have hKw := d h3
      rcases abs_cases w with ⟨e, -⟩ | ⟨e, -⟩
      · have e2 : (w - (1 - K) + η) / 2 = η / 2 := by rw [hKw, e]; ring
        rw [e2] at ey
        exact Or.inr (Or.inl (offHalf_eq n ey (by rw [abs_lt]; constructor <;> linarith)))
      · have e2 : (w + (1 - K) - η) / 2 = -η / 2 := by rw [hKw, e]; ring
        rw [e2] at ex
        exact Or.inr (Or.inr (offHalf_eq (n - 1) ex (by rw [abs_lt]; constructor <;> linarith)))
    · have hw' := abs_lt.1 h3
      have hK0 : 0 ≤ 1 - K := (abs_nonneg _).trans a
      have hK1 : 1 - K ≤ 5 / 16 := by linarith
      have hoffx := offHalf_eq (n - 1) ex (by rw [abs_lt]; constructor <;> linarith)
      have hoffy := offHalf_eq n ey (by rw [abs_lt]; constructor <;> linarith)
      refine Or.inl ⟨?_, ?_⟩
      · rw [hoffx, abs_le]
        constructor <;> linarith
      · rw [hoffy, abs_le]
        constructor <;> linarith

/-- A staircase ribbon of half-width at most `1/16` lies in the closed region of the plane
model. -/
theorem stair_mem_planeDomain {ν θ h : ℝ} (hν : 8 ≤ ν) (hθ : θ ∈ Icc (0 : ℝ) 1) {p : ℝ × ℝ}
    (hp : |h * p.2| ≤ 1 / 16) : stair ν θ h p ∈ planeDomain := by
  have hp' := abs_le.1 hp
  rcases stair_offHalf_cases hν hθ hp with ⟨h1, h2⟩ | h1 | h1
  · exact Or.inl ⟨h1.trans (by norm_num), h2.trans (by norm_num)⟩
  · refine Or.inr (Or.inl ?_)
    rw [h1, abs_le]
    constructor <;> linarith
  · refine Or.inr (Or.inr ?_)
    rw [h1, abs_le]
    constructor <;> linarith

/-- A staircase ribbon of half-width less than `1/16` lies in the region of the plane model: near
a corner it lies in the open window, and elsewhere in the open strip along one of the lines. -/
theorem stair_mem_planeRegion {ν θ h : ℝ} (hν : 8 ≤ ν) (hθ : θ ∈ Icc (0 : ℝ) 1) {p : ℝ × ℝ}
    (hp : |h * p.2| < 1 / 16) : stair ν θ h p ∈ planeRegion := by
  have hp' := abs_lt.1 hp
  rcases stair_offHalf_cases hν hθ hp.le with ⟨h1, h2⟩ | h1 | h1
  · exact Or.inl ⟨lt_of_le_of_lt h1 (by norm_num), lt_of_le_of_lt h2 (by norm_num)⟩
  · refine Or.inr (Or.inl ?_)
    rw [h1, abs_lt]
    constructor <;> linarith
  · refine Or.inr (Or.inr ?_)
    rw [h1, abs_lt]
    constructor <;> linarith

/-- The sharp staircase ribbon of half-width at most `ρ`, with corners rounded at a scale
`1/ν ≤ ρ/4`, lies in the cross of half-width `ρ` about the lines `x ∈ ℤ + 1/2` and
`y ∈ ℤ + 1/2`. -/
theorem stair_zero_mem_thin {ν h ρ : ℝ} (hν : 8 ≤ ν) (hρ : 4 / ν ≤ ρ) {p : ℝ × ℝ}
    (hp : |h * p.2| ≤ ρ) :
    |offHalf (stair ν 0 h p).1| ≤ ρ ∨ |offHalf (stair ν 0 h p).2| ≤ ρ := by
  rcases le_or_gt (1 / 2) ρ with hρ2 | hρ2
  · exact Or.inl ((abs_offHalf_le _).trans hρ2)
  have hν0 : 0 < ν := by linarith
  have hp' := abs_le.1 hp
  set a : ℝ := 1 / ν with ha
  have ha0 : 0 < a := by positivity
  have hρa : 4 * a ≤ ρ := by
    have : 4 / ν = 4 * a := by rw [ha]; ring
    rwa [this] at hρ
  set u : ℝ := 2 * p.1 + 1 with hu
  set η : ℝ := h * p.2 with hη
  set K : ℝ := stairMix ν 0 u with hK
  have hx : (stair ν 0 h p).1 = (u - (K + η)) / 2 := rfl
  have hy : (stair ν 0 h p).2 = (u + (K + η)) / 2 := rfl
  have key : ∀ w : ℝ, ν * |w| < 3 / 2 → |w| < 3 / 2 * a := fun w hw => by
    rw [ha]
    have : |w| = ν * |w| / ν := by field_simp
    rw [this, show (3 : ℝ) / 2 * (1 / ν) = 3 / 2 / ν by ring]
    exact div_lt_div_of_pos_right hw hν0
  rcases exists_odd_or_even u with ⟨n, hn⟩ | ⟨n, hn⟩
  · set w : ℝ := u - (2 * n + 1) with hw
    have hKw : K = roundAbs ν w := by
      rw [hK, stairMix_zero]
      exact stairProfile_of_odd (by linarith) n (hn.trans (by norm_num))
    have ex : (stair ν 0 h p).1 = n + 1 / 2 + (w - K - η) / 2 := by rw [hx, hw]; ring
    have ey : (stair ν 0 h p).2 = n + 1 / 2 + (w + K + η) / 2 := by rw [hy, hw]; ring
    rcases le_or_gt (3 / 2) (ν * |w|) with h3 | h3
    · rw [roundAbs_eq_abs hν0 h3] at hKw
      rcases abs_cases w with ⟨e, -⟩ | ⟨e, -⟩
      · have e2 : (w - K - η) / 2 = -η / 2 := by rw [hKw, e]; ring
        rw [e2] at ex
        have hoff := offHalf_eq n ex (by rw [abs_lt]; constructor <;> linarith)
        refine Or.inl ?_
        rw [hoff, abs_le]
        constructor <;> linarith
      · have e2 : (w + K + η) / 2 = η / 2 := by rw [hKw, e]; ring
        rw [e2] at ey
        have hoff := offHalf_eq n ey (by rw [abs_lt]; constructor <;> linarith)
        refine Or.inr ?_
        rw [hoff, abs_le]
        constructor <;> linarith
    · have hw' := abs_lt.1 (key w h3)
      have hK0 : 0 ≤ K := by rw [hKw]; exact (abs_nonneg _).trans (abs_le_roundAbs hν0 w)
      have hK1 : K ≤ 3 / 2 * a + a := by
        rw [hKw]
        exact (roundAbs_le hν0 w).trans (by linarith [key w h3])
      have hoffx := offHalf_eq n ex (by rw [abs_lt]; constructor <;> linarith)
      refine Or.inl ?_
      rw [hoffx, abs_le]
      constructor <;> linarith
  · set w : ℝ := u - 2 * n with hw
    have hKw : 1 - K = roundAbs ν w := by
      rw [hK, stairMix_zero, stairProfile_of_even (by linarith) n (hn.trans (by norm_num))]
      ring
    have ex : (stair ν 0 h p).1 = ((n - 1 : ℤ) : ℝ) + 1 / 2 + (w + (1 - K) - η) / 2 := by
      rw [hx, hw]
      push_cast
      ring
    have ey : (stair ν 0 h p).2 = n + 1 / 2 + (w - (1 - K) + η) / 2 := by rw [hy, hw]; ring
    rcases le_or_gt (3 / 2) (ν * |w|) with h3 | h3
    · rw [roundAbs_eq_abs hν0 h3] at hKw
      rcases abs_cases w with ⟨e, -⟩ | ⟨e, -⟩
      · have e2 : (w - (1 - K) + η) / 2 = η / 2 := by rw [hKw, e]; ring
        rw [e2] at ey
        have hoff := offHalf_eq n ey (by rw [abs_lt]; constructor <;> linarith)
        refine Or.inr ?_
        rw [hoff, abs_le]
        constructor <;> linarith
      · have e2 : (w + (1 - K) - η) / 2 = -η / 2 := by rw [hKw, e]; ring
        rw [e2] at ex
        have hoff := offHalf_eq (n - 1) ex (by rw [abs_lt]; constructor <;> linarith)
        refine Or.inl ?_
        rw [hoff, abs_le]
        constructor <;> linarith
    · have hw' := abs_lt.1 (key w h3)
      have hK0 : 0 ≤ 1 - K := by rw [hKw]; exact (abs_nonneg _).trans (abs_le_roundAbs hν0 w)
      have hK1 : 1 - K ≤ 3 / 2 * a + a := by
        rw [hKw]
        exact (roundAbs_le hν0 w).trans (by linarith [key w h3])
      have hoffx := offHalf_eq (n - 1) ex (by rw [abs_lt]; constructor <;> linarith)
      refine Or.inl ?_
      rw [hoffx, abs_le]
      constructor <;> linarith

/-! ### The staircase band -/

/-- The staircase band: the staircase ribbon with its transverse variable cut off, so that all
its points lie within `2 h` of the staircase.  On the strip `|t| ≤ 3/2` it is the ribbon. -/
def stairBand (ν θ h : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  stair ν θ h (p.1, clamp p.2)

/-- On the strip `|t| ≤ 3/2` the staircase band is the staircase ribbon. -/
theorem stairBand_of_abs_le (ν θ h : ℝ) {p : ℝ × ℝ} (hp : |p.2| ≤ 3 / 2) :
    stairBand ν θ h p = stair ν θ h p := by
  rw [stairBand, clamp_of_abs_le hp]

/-- One turn of the lengthwise variable moves the staircase band by the vector `(1, 1)`. -/
theorem stairBand_add_one (ν θ h s t : ℝ) :
    stairBand ν θ h (s + 1, t) = stairBand ν θ h (s, t) + (1, 1) :=
  stair_add_one ν θ h s (clamp t)

/-- The staircase bands are smooth, jointly in `θ` and the two variables. -/
theorem contDiff_stairBand_family {ν : ℝ} (hν : 6 ≤ ν) (h : ℝ) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => stairBand ν p.1 h p.2 :=
  (contDiff_stair_family hν h).comp
    (contDiff_fst.prodMk (contDiff_snd.fst.prodMk (contDiff_clamp.comp contDiff_snd.snd)))

/-- A staircase band is smooth. -/
theorem contDiff_stairBand {ν : ℝ} (hν : 6 ≤ ν) (θ h : ℝ) : ContDiff ℝ ∞ (stairBand ν θ h) :=
  (contDiff_stairBand_family hν h).comp (contDiff_const.prodMk contDiff_id)

/-- A staircase band of nonzero half-width has injective derivative on the strip `|t| ≤ 1`. -/
theorem injective_fderiv_stairBand {ν : ℝ} (hν : 6 ≤ ν) (θ : ℝ) {h : ℝ} (hh : h ≠ 0)
    {p : ℝ × ℝ} (hp : |p.2| ≤ 1) : Function.Injective (fderiv ℝ (stairBand ν θ h) p) := by
  have hev : stairBand ν θ h =ᶠ[𝓝 p] stair ν θ h := by
    have hopen : IsOpen {q : ℝ × ℝ | |q.2| < 3 / 2} :=
      isOpen_lt (continuous_abs.comp continuous_snd) continuous_const
    filter_upwards [hopen.mem_nhds (show |p.2| < 3 / 2 by linarith)] with q hq
    exact stairBand_of_abs_le ν θ h (le_of_lt hq)
  rw [hev.fderiv_eq]
  exact injective_fderiv_stair hν θ hh p

/-- A staircase band of half-width less than `1/32` lies in the region of the plane model. -/
theorem stairBand_mem_planeRegion {ν θ h : ℝ} (hν : 8 ≤ ν) (hθ : θ ∈ Icc (0 : ℝ) 1)
    (hh : |h| < 1 / 32) (p : ℝ × ℝ) : stairBand ν θ h p ∈ planeRegion := by
  refine stair_mem_planeRegion hν hθ ?_
  have h2 := abs_clamp_le p.2
  rw [abs_mul]
  nlinarith [abs_nonneg h, abs_nonneg (clamp p.2)]

/-- A thin staircase band avoids the lattice. -/
theorem stairBand_notMem_lattice {ν θ h : ℝ} (hν : 8 ≤ ν) (hθ : θ ∈ Icc (0 : ℝ) 1)
    (hh : 2 * |h| < 1 / ν) (p : ℝ × ℝ) : stairBand ν θ h p ∉ lattice := by
  refine stair_notMem_lattice hν hθ ?_
  have h2 := abs_clamp_le p.2
  rw [abs_mul]
  nlinarith [abs_nonneg h, abs_nonneg (clamp p.2)]

/-- Two points of the strip `|t| ≤ 1` which a thin staircase band sends to points differing by a
lattice vector have the same transverse parameter, and lengthwise parameters which differ by an
integer. -/
theorem stairBand_sub_mem_lattice {ν θ h : ℝ} (hν : 8 ≤ ν) (hθ : θ ∈ Icc (0 : ℝ) 1) (hh0 : h ≠ 0)
    (hh : 2 * |h| < 1 / ν) {p p' : ℝ × ℝ} (hp : |p.2| ≤ 1) (hp' : |p'.2| ≤ 1)
    (hl : stairBand ν θ h p - stairBand ν θ h p' ∈ lattice) :
    p.2 = p'.2 ∧ ∃ k : ℤ, p'.1 = p.1 + k := by
  rw [stairBand_of_abs_le ν θ h (hp.trans (by norm_num)),
    stairBand_of_abs_le ν θ h (hp'.trans (by norm_num))] at hl
  have hb : ∀ q : ℝ × ℝ, |q.2| ≤ 1 → |h * q.2| < 1 / ν := fun q hq => by
    rw [abs_mul]
    nlinarith [abs_nonneg h, abs_nonneg q.2]
  obtain ⟨h1, h2⟩ := stair_sub_mem_lattice hν hθ (hb p hp) (hb p' hp') hl
  exact ⟨mul_left_cancel₀ hh0 h1, h2⟩

/-! ### The reflection in the line `x = 1/2` -/

/-- The reflection of the plane in the line `x = 1/2`.  It exchanges the staircases of the
`0`-smoothing, of slope `(1, 1)`, with those of the `∞`-smoothing, of slope `(-1, 1)`; in the
window of the plane model it is the reflection `Skein.crossingMirror` of the ball. -/
def flip (p : ℝ × ℝ) : ℝ × ℝ :=
  (1 - p.1, p.2)

/-- The reflection is smooth. -/
theorem contDiff_flip : ContDiff ℝ ∞ flip :=
  (contDiff_const.sub contDiff_fst).prodMk contDiff_snd

/-- The distance from the nearest half-integer is invariant under `x ↦ 1 - x`. -/
theorem abs_offHalf_one_sub (x : ℝ) : |offHalf (1 - x)| = |offHalf x| := by
  have e : 1 - x - 1 / 2 = -(x - 1 / 2) := by ring
  rw [offHalf, offHalf, e, abs_sub_round_eq_min, abs_sub_round_eq_min]
  by_cases hz : Int.fract (x - 1 / 2) = 0
  · rw [Int.fract_neg_eq_zero.2 hz, hz]
  · rw [Int.fract_neg hz, min_comm]
    congr 1
    ring

/-- Off the half-integers' midpoints, the signed distance from the nearest half-integer changes
sign under `x ↦ 1 - x`. -/
theorem offHalf_one_sub {x : ℝ} (h : |offHalf x| < 1 / 2) : offHalf (1 - x) = -offHalf x := by
  have e : 1 - x = ((-round (x - 1 / 2) : ℤ) : ℝ) + 1 / 2 + -offHalf x := by
    rw [offHalf]
    push_cast
    ring
  exact offHalf_eq _ e (by rwa [abs_neg])

/-- The lattice is invariant under the reflection. -/
theorem flip_mem_lattice_iff (p : ℝ × ℝ) : flip p ∈ lattice ↔ p ∈ lattice := by
  simp only [Cover.mem_lattice_iff_exists, flip]
  constructor
  · rintro ⟨m, k, h1, h2⟩
    exact ⟨1 - m, k, by push_cast; linarith, h2⟩
  · rintro ⟨m, k, h1, h2⟩
    exact ⟨1 - m, k, by push_cast; linarith, h2⟩

/-- Two points differ by a lattice vector exactly when their reflections do. -/
theorem flip_sub_flip_mem_lattice_iff (p p' : ℝ × ℝ) :
    flip p - flip p' ∈ lattice ↔ p - p' ∈ lattice := by
  simp only [Cover.mem_lattice_iff_exists, flip, Prod.fst_sub, Prod.snd_sub]
  constructor
  · rintro ⟨m, k, h1, h2⟩
    exact ⟨-m, k, by push_cast; linarith, h2⟩
  · rintro ⟨m, k, h1, h2⟩
    exact ⟨-m, k, by push_cast; linarith, h2⟩

/-- The linear part `(x, y) ↦ (-x, y)` of the reflection. -/
def flipLinear : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  (-ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)

/-- The linear part of the reflection is injective. -/
theorem injective_flipLinear : Function.Injective flipLinear := by
  intro a b hab
  have h1 := congrArg Prod.fst hab
  have h2 := congrArg Prod.snd hab
  simp only [flipLinear, ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst',
    neg_apply, ContinuousLinearMap.coe_snd', neg_inj] at h1 h2
  exact Prod.ext h1 h2

/-- The reflection is its linear part followed by a translation. -/
theorem flip_eq (p : ℝ × ℝ) : flip p = (1, 0) + flipLinear p := by
  simp [flip, flipLinear, sub_eq_add_neg]

/-- The derivative of the reflection of a map. -/
theorem hasFDerivAt_flip_comp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : F → ℝ × ℝ} {f' : F →L[ℝ] ℝ × ℝ} {x : F} (hf : HasFDerivAt f f' x) :
    HasFDerivAt (fun y => flip (f y)) (flipLinear.comp f') x := by
  have h1 : HasFDerivAt (fun y => (1, 0) + flipLinear (f y)) (flipLinear.comp f') x :=
    (flipLinear.hasFDerivAt.comp x hf).const_add _
  exact h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => flip_eq (f y))

/-- The reflection of a lift of a simple closed curve of slope `w` of the punctured torus is a
lift of a simple closed curve of slope `(-w.1, w.2)`. -/
theorem isPLoop_flip {c : ℝ → ℝ × ℝ} {w : ℤ × ℤ} (hc : IsPLoop c w) :
    IsPLoop (fun s => flip (c s)) (-w.1, w.2) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hc
  refine ⟨contDiff_flip.comp h1, fun s => ?_, fun s hd => h3 s ?_,
    fun s => fun h => h4 s ((flip_mem_lattice_iff _).1 h),
    fun s s' h => h5 s s' ((flip_sub_flip_mem_lattice_iff _ _).1 h)⟩
  · show flip (c (s + 1)) = flip (c s) + _
    rw [h2 s]
    simp only [flip, Prod.fst_add, Prod.snd_add, Prod.mk_add_mk, Int.cast_neg]
    refine Prod.ext ?_ rfl
    show 1 - ((c s).1 + (w.1 : ℝ)) = 1 - (c s).1 + -(w.1 : ℝ)
    ring
  · have hda : HasDerivAt c (deriv c s) s := (h1.differentiable (by simp) s).hasDerivAt
    have h6 : HasDerivAt (fun s => flip (c s)) (flipLinear (deriv c s)) s := by
      have := (hasFDerivAt_flip_comp hda.hasFDerivAt).hasDerivAt
      simpa using this
    have h7 : flipLinear (deriv c s) = 0 := by rw [← hd]; exact (h6.deriv).symm
    exact injective_flipLinear (h7.trans (map_zero _).symm)

/-! ### The staircase bands as bands of the plane modulo the lattice -/

/-- A thin staircase band is a band of the plane modulo the lattice. -/
theorem isBandFamilyMod_stairBand {ν θ h : ℝ} (hν : 8 ≤ ν) (hθ : θ ∈ Icc (0 : ℝ) 1) (hh0 : h ≠ 0)
    (hh : 2 * |h| < 1 / ν) : IsBandFamilyMod lattice (fun _ : Fin 1 => stairBand ν θ h) := by
  refine ⟨fun _ => contDiff_stairBand (by linarith) θ h, fun _ s t => ?_,
    fun _ s t ht => injective_fderiv_stairBand (by linarith) θ hh0 ht,
    fun i j s t s' t' ht ht' hl => ?_⟩
  · show stairBand ν θ h (s + 1, t) - stairBand ν θ h (s, t) ∈ lattice
    rw [stairBand_add_one, add_sub_cancel_left]
    exact Cover.mem_lattice_iff_exists.2 ⟨1, 1, by simp, by simp⟩
  · obtain ⟨h1, h2⟩ := stairBand_sub_mem_lattice hν hθ hh0 hh (p := (s, t)) (p' := (s', t'))
      ht ht' (by exact hl)
    exact ⟨Subsingleton.elim i j, h1, h2⟩

/-- The reflection of a family of bands of the plane modulo the lattice is a family of bands of
the plane modulo the lattice. -/
theorem isBandFamilyMod_flip {n : ℕ} {B : Fin n → ℝ × ℝ → ℝ × ℝ}
    (hB : IsBandFamilyMod lattice B) : IsBandFamilyMod lattice fun i p => flip (B i p) := by
  obtain ⟨h1, h2, h3, h4⟩ := hB
  refine ⟨fun i => contDiff_flip.comp (h1 i), fun i s t => ?_, fun i s t ht => ?_,
    fun i j s t s' t' ht ht' hl => h4 i j s t s' t' ht ht'
      ((flip_sub_flip_mem_lattice_iff _ _).1 hl)⟩
  · exact (flip_sub_flip_mem_lattice_iff _ _).2 (h2 i s t)
  · have hd : HasFDerivAt (B i) (fderiv ℝ (B i) (s, t)) (s, t) :=
      ((h1 i).differentiable (by simp) _).hasFDerivAt
    rw [(hasFDerivAt_flip_comp hd).fderiv]
    exact injective_flipLinear.comp (h3 i s t ht)

end Skein.KCF
