/-
The knot of two half twists in the torus chart.
-/
import Canon.Lemmas.Skein.FiveHalves.TwistProfile

/-!
# Two half twists in the torus chart

The knot `L₀` of `Canon.Lemmas.Skein.HopfTriple` is, in the cube `[-3, 3]³` of the torus chart,
the standard `0`-smoothing.  Here its two arcs in the cube are turned about each other by a full
turn, in one direction or the other: the band `Skein.HopfTriple.twistBands e` is the band of
`L₀` moved by the displacement `Skein.HopfTriple.twist`, with heights multiplied by `e`.  For
`e = 1` it shows in the cube the two positive half twists, for `e = -1` their mirror image, and
outside the cube it is the band of `L₀`.

## Main definitions and results

* `Skein.HopfTriple.twistCore`, `Skein.HopfTriple.twistBands`: the band before and after the
  chart; `Skein.HopfTriple.isBandFamily_twistBands`: it is an embedded annulus, for `e ≠ 0`.
* `Skein.HopfTriple.torusChart_mem_bandSet_twistBands`: its periodic picture.
-/

open scoped ContDiff Manifold

noncomputable section

namespace Skein.HopfTriple

open Skein.TorusChart

/-- A number `r c` with `1 ≤ r ≤ 6` and `c = ±1` stays at distance at least `1` from the
multiples of `10`. -/
theorem one_le_abs_mul_sub {r c : ℝ} (h1 : 1 ≤ r) (h6 : r ≤ 6) (hc : c = 1 ∨ c = -1) (k : ℤ) :
    1 ≤ |r * c - 10 * k| := by
  rcases lt_trichotomy k 0 with hk | hk | hk
  · have hk' : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hk
    rw [le_abs]
    left
    rcases hc with rfl | rfl <;> linarith
  · rw [hk]
    rcases hc with rfl | rfl <;> simp <;> rw [abs_of_nonneg (by linarith)] <;> linarith
  · have hk' : (1 : ℝ) ≤ k := by exact_mod_cast Int.add_one_le_of_lt hk
    rw [le_abs]
    right
    rcases hc with rfl | rfl <;> linarith

/-- Every real number is a number of absolute value at most `5` plus a multiple of `10`. -/
theorem exists_int_abs_sub_le (u : ℝ) : ∃ j : ℤ, |u - 10 * j| ≤ 5 := by
  refine ⟨round (u / 10), ?_⟩
  have := abs_sub_round (u / 10)
  rw [abs_le] at this ⊢
  constructor <;> linarith [this.1, this.2]

/-- Where the twist does not lift the zigzag, the twisted zigzag stays at distance at least `1`
from the multiples of `10`. -/
theorem one_le_abs_zig_add_twist_sub {u : ℝ} (h : (twist u).2 = 0) (k : ℤ) :
    1 ≤ |zig u + (twist u).1 - 10 * k| := by
  obtain ⟨j, hj⟩ := exists_int_abs_sub_le u
  set w := u - 10 * j with hw
  have hu : u = w + 10 * j := by rw [hw]; ring
  have hw' : |w| ≤ 17 / 2 := by linarith
  have hz : zig w = smoothAbs w := zig_of_abs_le hw'
  have ht : twist w = twistArc w := twist_of_abs_le hw'
  have hr1 := one_le_smoothAbs w
  have hr6 : smoothAbs w ≤ 6 := by linarith [smoothAbs_le w]
  have hcs := Real.sin_sq_add_cos_sq (twistAngle w)
  rw [hu, twist_add_ten_mul] at h
  rw [hu, twist_add_ten_mul, zig_add_ten_mul]
  by_cases hev : Even j
  · rw [if_pos hev, ht] at h
    rw [if_pos hev, if_pos hev, ht, hz]
    have hs : Real.sin (twistAngle w) = 0 := by
      have h' : smoothAbs w * Real.sin (twistAngle w) = 0 := h
      rcases mul_eq_zero.1 h' with h0 | h0
      · linarith
      · exact h0
    have hc : Real.cos (twistAngle w) = 1 ∨ Real.cos (twistAngle w) = -1 := by
      rw [hs] at hcs
      have : (Real.cos (twistAngle w) - 1) * (Real.cos (twistAngle w) + 1) = 0 := by nlinarith
      rcases mul_eq_zero.1 this with h0 | h0
      · left; linarith
      · right; linarith
    have e : smoothAbs w + (twistArc w).1 - 10 * (k : ℝ) =
        smoothAbs w * Real.cos (twistAngle w) - 10 * k := by
      show smoothAbs w + smoothAbs w * (Real.cos (twistAngle w) - 1) - 10 * (k : ℝ) = _
      ring
    rw [e]
    exact one_le_abs_mul_sub hr1 hr6 hc k
  · rw [if_neg hev, ht] at h
    rw [if_neg hev, if_neg hev, ht, hz]
    have hs : Real.sin (twistAngle w) = 0 := by
      have h' : -(smoothAbs w * Real.sin (twistAngle w)) = 0 := h
      rcases mul_eq_zero.1 (neg_eq_zero.1 h') with h0 | h0
      · linarith
      · exact h0
    have hc : Real.cos (twistAngle w) = 1 ∨ Real.cos (twistAngle w) = -1 := by
      rw [hs] at hcs
      have : (Real.cos (twistAngle w) - 1) * (Real.cos (twistAngle w) + 1) = 0 := by nlinarith
      rcases mul_eq_zero.1 this with h0 | h0
      · left; linarith
      · right; linarith
    have e : 10 - smoothAbs w + (-twistArc w).1 - 10 * (k : ℝ) =
        -(smoothAbs w * Real.cos (twistAngle w) - 10 * ((1 - k : ℤ) : ℝ)) := by
      show 10 - smoothAbs w + -(smoothAbs w * (Real.cos (twistAngle w) - 1)) - 10 * (k : ℝ) = _
      push_cast
      ring
    rw [e, abs_neg]
    exact one_le_abs_mul_sub hr1 hr6 hc (1 - k)

/-! ### The twisted band before the chart -/

/-- The band of the knot `L₀` before the chart, moved by the twist: the band around the curve
`y - x = zig (x + y) + (twist (x + y)).1`, `z = e (twist (x + y)).2`, parametrised by
`x + y = 20 τ + 5` and by `s / 2` across the band, in the direction of `y - x`. -/
def twistCore (e : ℝ) (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[(20 * p.1 + 5 - (zig (20 * p.1 + 5) + (twist (20 * p.1 + 5)).1 + p.2 / 2)) / 2,
    (20 * p.1 + 5 + (zig (20 * p.1 + 5) + (twist (20 * p.1 + 5)).1 + p.2 / 2)) / 2,
    e * (twist (20 * p.1 + 5)).2]

/-- The first coordinate of a point of the twisted band. -/
@[simp] theorem twistCore_apply_zero (e : ℝ) (p : ℝ × ℝ) : twistCore e p 0 =
    (20 * p.1 + 5 - (zig (20 * p.1 + 5) + (twist (20 * p.1 + 5)).1 + p.2 / 2)) / 2 := rfl

/-- The second coordinate of a point of the twisted band. -/
@[simp] theorem twistCore_apply_one (e : ℝ) (p : ℝ × ℝ) : twistCore e p 1 =
    (20 * p.1 + 5 + (zig (20 * p.1 + 5) + (twist (20 * p.1 + 5)).1 + p.2 / 2)) / 2 := rfl

/-- The third coordinate of a point of the twisted band: `e` times the lift of the twist. -/
@[simp] theorem twistCore_apply_two (e : ℝ) (p : ℝ × ℝ) :
    twistCore e p 2 = e * (twist (20 * p.1 + 5)).2 := rfl

/-- The twisted band is smooth. -/
theorem contDiff_twistCore (e : ℝ) : ContDiff ℝ ∞ (twistCore e) := by
  have hu : ContDiff ℝ ∞ fun p : ℝ × ℝ => 20 * p.1 + 5 :=
    (contDiff_const.mul contDiff_fst).add contDiff_const
  have ht : ContDiff ℝ ∞ fun p : ℝ × ℝ => twist (20 * p.1 + 5) := contDiff_twist.comp hu
  have hv : ContDiff ℝ ∞ fun p : ℝ × ℝ =>
      zig (20 * p.1 + 5) + (twist (20 * p.1 + 5)).1 + p.2 / 2 :=
    ((contDiff_zig.comp hu).add (contDiff_fst.comp ht)).add (contDiff_snd.div_const 2)
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i
  · exact (hu.sub hv).div_const 2
  · exact (hu.add hv).div_const 2
  · exact contDiff_const.mul (contDiff_snd.comp ht)

/-- The twisted band is an immersion. -/
theorem injective_fderiv_twistCore (e : ℝ) (p : ℝ × ℝ) :
    Function.Injective (fderiv ℝ (twistCore e) p) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  have hd : DifferentiableAt ℝ (twistCore e) p := (contDiff_twistCore e).differentiable (by simp) p
  have h0 := hasDerivAt_line_apply hd v 0
  have h1 := hasDerivAt_line_apply hd v 1
  simp only [hv, twistCore_apply_zero, twistCore_apply_one, Prod.fst_add, Prod.snd_add,
    Prod.smul_fst, Prod.smul_snd, smul_eq_mul, PiLp.zero_apply] at h0 h1
  have hsum := h0.add h1
  have e0 : HasDerivAt (fun t : ℝ => 20 * (p.1 + t * v.1) + 5) (20 * v.1) 0 := by
    simpa using ((((hasDerivAt_id (0 : ℝ)).mul_const v.1).const_add p.1).const_mul 20).add_const 5
  have hsum' : HasDerivAt (fun t : ℝ => 20 * (p.1 + t * v.1) + 5) (0 + 0) 0 := by
    refine hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
    simp only [Pi.add_apply]
    ring
  have a0 : v.1 = 0 := by
    have := hsum'.unique e0
    linarith
  have hdiff := h1.sub h0
  have e1 : HasDerivAt (fun t : ℝ => zig (20 * p.1 + 5) + (twist (20 * p.1 + 5)).1 +
      (p.2 + t * v.2) / 2) (v.2 / 2) 0 := by
    simpa using ((((hasDerivAt_id (0 : ℝ)).mul_const v.2).const_add p.2).div_const 2).const_add
      (zig (20 * p.1 + 5) + (twist (20 * p.1 + 5)).1)
  have hdiff' : HasDerivAt (fun t : ℝ => zig (20 * p.1 + 5) + (twist (20 * p.1 + 5)).1 +
      (p.2 + t * v.2) / 2) (0 - 0) 0 := by
    refine hdiff.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
    simp only [Pi.sub_apply, a0, mul_zero, add_zero]
    ring
  have a1 : v.2 = 0 := by
    have := hdiff'.unique e1
    linarith
  ext <;> simp [a0, a1]

/-- Two points of the twisted band with the same image under the torus chart have the same
transverse parameter, and their lengthwise parameters differ by an integer. -/
theorem torusChart_twistCore_eq {e : ℝ} (he : e ≠ 0) {τ s τ' s' : ℝ} (hs : |s| ≤ 1)
    (hs' : |s'| ≤ 1) (h : torusChart (twistCore e (τ, s)) = torusChart (twistCore e (τ', s'))) :
    s = s' ∧ ∃ k : ℤ, τ' = τ + k := by
  obtain ⟨⟨m, hm⟩, ⟨n, hn⟩, h2⟩ := torusChart_eq_iff.1 h
  simp only [twistCore_apply_zero, twistCore_apply_one, twistCore_apply_two] at hm hn h2
  rw [abs_le] at hs hs'
  have hu : 20 * τ' + 5 = 20 * τ + 5 + 10 * ((m + n : ℤ) : ℝ) := by push_cast; linarith
  have hv : zig (20 * τ' + 5) + (twist (20 * τ' + 5)).1 + s' / 2 =
      zig (20 * τ + 5) + (twist (20 * τ + 5)).1 + s / 2 + 10 * ((n - m : ℤ) : ℝ) := by
    push_cast; linarith
  rw [hu, zig_add_ten_mul, twist_add_ten_mul] at hv
  rw [hu, twist_add_ten_mul] at h2
  by_cases hev : Even (m + n)
  · rw [if_pos hev, if_pos hev] at hv
    have hnm : n - m = 0 := int_eq_zero (by linarith) (by linarith)
    have hnm' : n = m := by omega
    refine ⟨by rw [hnm] at hv; simp at hv; linarith, m, ?_⟩
    rw [hnm'] at hu
    push_cast at hu
    linarith
  · exfalso
    rw [if_neg hev, if_neg hev] at hv
    rw [if_neg hev] at h2
    have hq : (twist (20 * τ + 5)).2 = 0 := by
      have : e * (twist (20 * τ + 5)).2 = 0 := by
        have h2' : e * -(twist (20 * τ + 5)).2 = e * (twist (20 * τ + 5)).2 := h2
        linarith
      rcases mul_eq_zero.1 this with h0 | h0
      · exact absurd h0 he
      · exact h0
    obtain ⟨j, hj⟩ := Int.not_even_iff_odd.1 hev
    have hkey := one_le_abs_zig_add_twist_sub hq (j - n + 1)
    have hval : zig (20 * τ + 5) + (twist (20 * τ + 5)).1 - 10 * ((j - n + 1 : ℤ) : ℝ) =
        (s' - s) / 4 := by
      have hmj : (m : ℝ) = 2 * j + 1 - n := by
        have : m = 2 * j + 1 - n := by omega
        exact_mod_cast this
      have hv' : (10 : ℝ) - zig (20 * τ + 5) + (-twist (20 * τ + 5)).1 + s' / 2 =
          zig (20 * τ + 5) + (twist (20 * τ + 5)).1 + s / 2 + 10 * ((n : ℝ) - m) := by
        have := hv
        push_cast at this
        exact this
      have hneg : (-twist (20 * τ + 5)).1 = -(twist (20 * τ + 5)).1 := rfl
      rw [hneg, hmj] at hv'
      push_cast
      linarith
    rw [hval] at hkey
    rcases le_abs.1 hkey with h' | h' <;> linarith [hs.1, hs.2, hs'.1, hs'.2]
