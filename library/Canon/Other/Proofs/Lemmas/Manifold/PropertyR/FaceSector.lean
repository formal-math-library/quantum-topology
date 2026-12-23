import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Data.ZMod.Basic

/-!
# Sectors of the plane about the rays of roots of unity

The rays through the `p`-th roots of unity cut the plane into `p` sectors, numbered modulo `p`.
The number of the sector is locally constant off the rays and goes up by one where a ray is
crossed anticlockwise, which is where the imaginary part of the `p`-th power turns nonnegative.

## Main results

* `Canon.raySector_rayRoot`, `Canon.rayRoot_pow_eq_one`: a root lies on a ray, in the sector
  of its number.
* `Canon.eventually_raySector_eq`: the sector is locally constant off the rays.
* `Canon.exists_eventually_raySector_eq_ite`: the sector near a ray.
-/

noncomputable section

open Filter Topology Real

namespace Canon

/-- The number of the sector of `w` between the rays of the `p`-th roots of unity. -/
def raySector (p : ℕ) (w : ℂ) : ZMod p := ((⌊(p : ℝ) * w.arg / (2 * π)⌋ : ℤ) : ZMod p)

/-- The `p`-th root of unity with number `j`. -/
def rayRoot (p : ℕ) (j : ZMod p) : ℂ :=
  Complex.exp (((2 * π * j.val / p : ℝ) : ℂ) * Complex.I)

variable {p : ℕ}

/-- The sector can be read from any real argument. -/
lemma raySector_eq_floor {w : ℂ} {θ : ℝ} (h : (w.arg : Real.Angle) = θ) :
    raySector p w = ((⌊(p : ℝ) * θ / (2 * π)⌋ : ℤ) : ZMod p) := by
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 h
  have e : (p : ℝ) * w.arg / (2 * π) = (p : ℝ) * θ / (2 * π) + ((p * k : ℤ) : ℝ) := by
    have hw : w.arg = θ + 2 * π * k := by linarith
    rw [hw]; push_cast; field_simp
  rw [raySector, e, Int.floor_add_intCast]
  simp

/-- The `p`-th power read from any real argument. -/
lemma pow_re_im {w : ℂ} {θ : ℝ} (h : (w.arg : Real.Angle) = θ) :
    (w ^ p).re = ‖w‖ ^ p * cos (p * θ) ∧ (w ^ p).im = ‖w‖ ^ p * sin (p * θ) := by
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 h
  have e : (p : ℝ) * w.arg = p * θ + ((p * k : ℤ) : ℝ) * (2 * π) := by
    have hw : w.arg = θ + 2 * π * k := by linarith
    rw [hw]; push_cast; ring
  have hp : w ^ p = ((‖w‖ ^ p : ℝ) : ℂ) * Complex.exp ((((p : ℝ) * w.arg : ℝ)) * Complex.I) := by
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I w]
    rw [mul_pow, ← Complex.exp_nat_mul]
    push_cast; ring_nf
  rw [hp, Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im, e, cos_add_int_mul_two_pi, sin_add_int_mul_two_pi]
  exact ⟨rfl, rfl⟩

/-- Near a nonzero point the argument has a continuous choice, modulo a full turn. -/
lemma exists_continuous_arg {w : ℂ} (hw : w ≠ 0) :
    ∃ θ : ℂ → ℝ, θ w = w.arg ∧ ContinuousAt θ w ∧
      ∀ᶠ v in 𝓝 w, v ≠ 0 ∧ (v.arg : Real.Angle) = θ v := by
  refine ⟨fun v => w.arg + (v / w).arg, by simp [div_self hw],
    continuousAt_const.add ((Complex.continuousAt_arg (by simp [div_self hw])).comp
      (continuousAt_id.div_const w)), ?_⟩
  filter_upwards [isOpen_ne.mem_nhds hw] with v hv
  refine ⟨hv, ?_⟩
  rw [Real.Angle.coe_add, ← Complex.arg_mul_coe_angle hw (div_ne_zero hv hw),
    mul_div_cancel₀ v hw]

/-- The sector is locally constant off the closed rays. -/
theorem eventually_raySector_eq [NeZero p] {w : ℂ} (hw : ¬ ((w ^ p).im = 0 ∧ 0 ≤ (w ^ p).re)) :
    ∀ᶠ v in 𝓝 w, raySector p v = raySector p w := by
  have hw0 : w ≠ 0 := by
    rintro rfl
    exact hw (by simp [zero_pow (NeZero.ne p)])
  obtain ⟨θ, hθw, hθc, hθ⟩ := exists_continuous_arg hw0
  set x : ℂ → ℝ := fun v => (p : ℝ) * θ v / (2 * π) with hx
  have hxc : ContinuousAt x w := (continuousAt_const.mul hθc).div_const _
  have hnot : ∀ n : ℤ, x w ≠ n := fun n hn => by
    have hpθ : (p : ℝ) * w.arg = n * (2 * π) := by
      rw [← hn, hx]; simp only [hθw]; field_simp
    obtain ⟨hre, him⟩ := pow_re_im (p := p) (w := w) rfl
    rw [hpθ, cos_int_mul_two_pi] at hre
    rw [hpθ, show sin (n * (2 * π)) = 0 by simpa using sin_add_int_mul_two_pi 0 n] at him
    exact hw ⟨by simp [him], by rw [hre]; positivity⟩
  have h₁ : (⌊x w⌋ : ℝ) < x w := lt_of_le_of_ne (Int.floor_le _) (Ne.symm (hnot _))
  filter_upwards [hθ, hxc.eventually (lt_mem_nhds h₁),
    hxc.eventually (gt_mem_nhds (Int.lt_floor_add_one (x w)))] with v hv h₂ h₃
  rw [raySector_eq_floor hv.2]
  show ((⌊x v⌋ : ℤ) : ZMod p) = _
  rw [show ⌊x v⌋ = ⌊x w⌋ from Int.floor_eq_iff.2 ⟨h₂.le, h₃⟩, hx]
  simp only [hθw, raySector]

/-- Next to a ray the sector is that of the ray on the side where the imaginary part of the
`p`-th power is nonnegative, and one less on the other side. -/
theorem exists_eventually_raySector_eq_ite [NeZero p] {w : ℂ} (him : (w ^ p).im = 0)
    (hre : 0 < (w ^ p).re) :
    ∀ᶠ v in 𝓝 w, raySector p v = if 0 ≤ (v ^ p).im then raySector p w else raySector p w - 1 := by
  have hw0 : w ≠ 0 := by
    rintro rfl
    simp [zero_pow (NeZero.ne p)] at hre
  obtain ⟨θ, hθw, hθc, hθ⟩ := exists_continuous_arg hw0
  set x : ℂ → ℝ := fun v => (p : ℝ) * θ v / (2 * π) with hx
  have hxc : ContinuousAt x w := (continuousAt_const.mul hθc).div_const _
  obtain ⟨n, hn⟩ : ∃ n : ℤ, x w = n := by
    obtain ⟨hre', him'⟩ := pow_re_im (p := p) (w := w) rfl
    have hpos : 0 < ‖w‖ ^ p := by positivity
    have hs : sin (p * w.arg) = 0 := by
      rw [him'] at him; exact (mul_eq_zero.1 him).resolve_left hpos.ne'
    have hc : 0 < cos (p * w.arg) := by
      rw [hre'] at hre; exact pos_of_mul_pos_right hre hpos.le
    obtain ⟨k, hk⟩ := (cos_eq_one_iff _).1 (((sin_eq_zero_iff_cos_eq.1 hs).resolve_right
      fun h => by linarith))
    exact ⟨k, by rw [hx]; simp only [hθw, ← hk]; field_simp⟩
  have hsw : raySector p w = (n : ZMod p) := by
    rw [raySector, show (p : ℝ) * w.arg / (2 * π) = (n : ℝ) by rw [← hn, hx]; simp [hθw],
      Int.floor_intCast]
  filter_upwards [hθ, hxc.eventually (lt_mem_nhds (show (n : ℝ) - 1 / 2 < x w by linarith)),
    hxc.eventually (gt_mem_nhds (show x w < (n : ℝ) + 1 / 2 by linarith))] with v hv h₁ h₂
  have hpos : 0 < ‖v‖ ^ p := by have := hv.1; positivity
  have hang : (p : ℝ) * θ v = 2 * π * (x v - n) + n * (2 * π) := by
    rw [hx]; field_simp; ring
  have hs : sin ((p : ℝ) * θ v) = sin (2 * π * (x v - n)) := by rw [hang, sin_add_int_mul_two_pi]
  rw [raySector_eq_floor hv.2, (pow_re_im hv.2).2, hs, hsw]
  show ((⌊x v⌋ : ℤ) : ZMod p) = _
  rcases le_or_gt (n : ℝ) (x v) with h | h
  · have hsin : 0 ≤ sin (2 * π * (x v - n)) :=
      sin_nonneg_of_nonneg_of_le_pi (by nlinarith [pi_pos]) (by nlinarith [pi_pos])
    rw [if_pos (mul_nonneg hpos.le hsin), show ⌊x v⌋ = n from
      Int.floor_eq_iff.2 ⟨h, by linarith⟩]
  · have hsin : sin (2 * π * (x v - n)) < 0 :=
      sin_neg_of_neg_of_neg_pi_lt (by nlinarith [pi_pos]) (by nlinarith [pi_pos])
    rw [if_neg (not_le.2 (mul_neg_of_pos_of_neg hpos hsin)), show ⌊x v⌋ = n - 1 from
      Int.floor_eq_iff.2 ⟨by push_cast; linarith, by push_cast; linarith⟩]
    push_cast; ring

/-- The argument of a root is its angle. -/
lemma arg_rayRoot (j : ZMod p) : ((rayRoot p j).arg : Real.Angle) = (2 * π * j.val / p : ℝ) := by
  rw [rayRoot, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    ← Real.Angle.cos_coe, ← Real.Angle.sin_coe, Complex.arg_cos_add_sin_mul_I_coe_angle]

/-- A root lies in its own sector. -/
theorem raySector_rayRoot [NeZero p] (j : ZMod p) : raySector p (rayRoot p j) = j := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne p)
  rw [raySector_eq_floor (arg_rayRoot j),
    show (p : ℝ) * (2 * π * j.val / p) / (2 * π) = ((j.val : ℤ) : ℝ) by push_cast; field_simp,
    Int.floor_intCast, Int.cast_natCast, ZMod.natCast_rightInverse j]

/-- A root is a root of unity, so it lies on a ray. -/
theorem rayRoot_pow_eq_one [NeZero p] (j : ZMod p) : rayRoot p j ^ p = 1 := by
  rw [rayRoot, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul_two_pi_mul_I j.val]
  congr 1
  have : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne p)
  push_cast
  field_simp

end Canon
