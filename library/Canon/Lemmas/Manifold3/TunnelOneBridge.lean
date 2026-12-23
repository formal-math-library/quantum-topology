/-
A curve of the planar domain of the great circle with one tunnel which winds twice.
-/
import Canon.Lemmas.Manifold3.TunnelOne
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# A curve winding twice in the planar domain of one tunnel

With `x = -cos t` the point `bridgeRadius x * exp (2 i t)` of the disc with two holes goes twice
around the centred hole and touches the boundary six times: at three parameters it touches the
centred hole, at two the rim and at one the right hole, on its outer side.  At these parameters,
the zeros of `sin 3t`, and only there, the product of the three boundary functions vanishes, and
to the second order, so its square root with alternating sign is smooth.  Over this height the
curve lies on the boundary of the exterior of the tube with the tunnel.

## Main results

* `Manifold3.TunnelOne.bridge_product`: the product of the three boundary functions is
  `sin² 3t` times a positive factor.
* `Manifold3.TunnelOne.bridgeHeightSq_spec`: the square of the height of the curve is the height
  left by the tunnel.
-/

open Set Complex Manifold3.TunnelFilling
open scoped ContDiff

noncomputable section

namespace Manifold3.TunnelOne

/-- The outer envelope of the radius: it is the upper end of the right hole at `x = 1` and `1`
at `x = -1/2`. -/
def bridgeEnvelope (x : ℝ) : ℝ := 1 - (1 - highEnd) * (1 + 2 * x) ^ 2 / 9

/-- The radius of the curve, as a function of `x = -cos t`. -/
def bridgeRadius (x : ℝ) : ℝ :=
  innerRadius + (bridgeEnvelope x - innerRadius) * ((1 + x) * (2 * x - 1) ^ 2) / 2

/-- The cofactor of the rim. -/
def rimCofactor (x : ℝ) : ℝ :=
  (1 - highEnd) / 9 + (bridgeEnvelope x - innerRadius) * (1 - x) / 2

/-- The cofactor of the upper end of the right hole. -/
def endCofactor (x : ℝ) : ℝ :=
  4 * (1 - highEnd) * (2 + x) / 9 - (1 + 2 * x) ^ 2 * (bridgeEnvelope x - innerRadius) / 2

/-- The cofactor of the right hole. -/
def holeCofactor (x : ℝ) : ℝ :=
  endCofactor x * (bridgeRadius x - lowEnd) + 4 * holeCentre * bridgeRadius x * (1 + x)

/-- The envelope lies between the upper end of the right hole and the rim. -/
theorem bridgeEnvelope_mem {x : ℝ} (h0 : -1 ≤ x) (h1 : x ≤ 1) :
    highEnd ≤ bridgeEnvelope x ∧ bridgeEnvelope x ≤ 1 := by
  obtain ⟨a, b⟩ := highEnd_bounds
  have hsq : (1 + 2 * x) ^ 2 ≤ 9 := by nlinarith
  have h : 0 ≤ (1 - highEnd) * (1 + 2 * x) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
  have h' : (1 - highEnd) * (1 + 2 * x) ^ 2 ≤ (1 - highEnd) * 9 :=
    mul_le_mul_of_nonneg_left hsq (by linarith)
  unfold bridgeEnvelope
  constructor <;> linarith

/-- The rim in factors. -/
theorem one_sub_bridgeRadius (x : ℝ) :
    1 - bridgeRadius x = (1 + 2 * x) ^ 2 * rimCofactor x := by
  unfold bridgeRadius rimCofactor bridgeEnvelope
  ring

/-- The upper end of the right hole in factors. -/
theorem bridgeRadius_sub_highEnd (x : ℝ) :
    bridgeRadius x - highEnd = (1 - x) * endCofactor x := by
  unfold bridgeRadius endCofactor bridgeEnvelope
  ring

/-- The radius lies between the centred hole and the rim. -/
theorem bridgeRadius_mem {x : ℝ} (h0 : -1 ≤ x) (h1 : x ≤ 1) :
    innerRadius ≤ bridgeRadius x ∧ bridgeRadius x ≤ 1 := by
  obtain ⟨hm, -⟩ := bridgeEnvelope_mem h0 h1
  obtain ⟨⟨-, a⟩, b, -⟩ := innerRadius_bounds, highEnd_bounds
  have hg : 0 ≤ bridgeEnvelope x - innerRadius := by linarith
  refine ⟨le_add_of_nonneg_right ?_, ?_⟩
  · exact div_nonneg (mul_nonneg hg (mul_nonneg (by linarith) (sq_nonneg _))) (by norm_num)
  · have h : 0 ≤ (1 + 2 * x) ^ 2 * rimCofactor x :=
      mul_nonneg (sq_nonneg _) (add_nonneg (div_nonneg (by linarith [highEnd_bounds.2])
        (by norm_num)) (div_nonneg (mul_nonneg hg (by linarith)) (by norm_num)))
    linarith [one_sub_bridgeRadius x]

/-- The cofactor of the rim is positive. -/
theorem rimCofactor_pos {x : ℝ} (h0 : -1 ≤ x) (h1 : x ≤ 1) : 0 < rimCofactor x := by
  obtain ⟨hm, -⟩ := bridgeEnvelope_mem h0 h1
  obtain ⟨⟨-, a⟩, b, b'⟩ := innerRadius_bounds, highEnd_bounds
  exact add_pos_of_pos_of_nonneg (div_pos (by linarith) (by norm_num))
    (div_nonneg (mul_nonneg (by linarith) (by linarith)) (by norm_num))

/-- The bound outside the circle through the lower end of the right hole. -/
theorem bridge_outer_bound {x E d : ℝ} (h : 139 / 1000 ≤ 1 + x) (h1 : x ≤ 1)
    (hE : -((1 + 2 * x) ^ 2 * (39 / 100)) ≤ E) (hd : 0 ≤ d) (hd' : d ≤ 28 / 100) :
    0 < E * d + 228 / 100 * (1 + x) := by
  have hbd : -((1 + 2 * x) ^ 2 * (39 / 100) * (28 / 100)) ≤ E * d := by
    have h1 := mul_le_mul_of_nonneg_right hE hd
    have h2 := mul_le_mul_of_nonneg_left hd'
      (show 0 ≤ (1 + 2 * x) ^ 2 * (39 / 100) by positivity)
    linarith
  rcases le_or_gt x 0 with hx | hx
  · have : (1 + 2 * x) ^ 2 ≤ 1 := by nlinarith
    linarith
  · have : (1 + 2 * x) ^ 2 ≤ 9 := by nlinarith
    linarith

/-- The bound inside that circle. -/
theorem bridge_inner_bound {x E d : ℝ} (h0 : -1 ≤ x) (hE : 0 < E)
    (hE' : E ≤ 58 / 1000 * (2 + x) - (1 + 2 * x) ^ 2 * (32 / 100)) (hd : -(51 / 100) ≤ d) :
    0 < E * d + 69 / 100 * (1 + x) := by
  have hx : 1 / 10 < 1 + x := by
    by_contra hc
    have : 64 / 100 ≤ (1 + 2 * x) ^ 2 := by nlinarith
    linarith
  have := mul_le_mul_of_nonneg_left hd hE.le
  linarith [sq_nonneg (1 + 2 * x)]

/-- The cofactor of the right hole is positive. -/
theorem holeCofactor_pos {x : ℝ} (h0 : -1 ≤ x) (h1 : x ≤ 1) : 0 < holeCofactor x := by
  obtain ⟨hm, hm'⟩ := bridgeEnvelope_mem h0 h1
  obtain ⟨hr, hr'⟩ := bridgeRadius_mem h0 h1
  obtain ⟨a, a'⟩ := innerRadius_bounds
  obtain ⟨b, b'⟩ := highEnd_bounds
  obtain ⟨c, -⟩ := holeCentre_bounds
  obtain ⟨l, l'⟩ := lowEnd_bounds
  have hx0 : 0 ≤ 1 + x := by linarith
  have hlo := mul_le_mul_of_nonneg_left (show 64 / 100 ≤ bridgeEnvelope x - innerRadius by linarith)
    (sq_nonneg (1 + 2 * x))
  have hhi := mul_le_mul_of_nonneg_left (show bridgeEnvelope x - innerRadius ≤ 78 / 100 by linarith)
    (sq_nonneg (1 + 2 * x))
  have hp : (1 + x) * (2 * x - 1) ^ 2 * (bridgeEnvelope x - innerRadius) / 2 =
      bridgeRadius x - innerRadius := by
    unfold bridgeRadius; ring
  have hE : endCofactor x = 4 * (1 - highEnd) * (2 + x) / 9 -
      (1 + 2 * x) ^ 2 * (bridgeEnvelope x - innerRadius) / 2 := rfl
  have hk : ∀ k r : ℝ, k ≤ 4 * (795 / 1000) * r → r ≤ bridgeRadius x → 0 ≤ r →
      k * (1 + x) ≤ 4 * holeCentre * bridgeRadius x * (1 + x) := fun k r hk hle hr0 => by
    refine mul_le_mul_of_nonneg_right (hk.trans ?_) hx0
    exact mul_le_mul (by linarith) hle hr0 (by linarith)
  rw [holeCofactor]
  rcases le_or_gt lowEnd (bridgeRadius x) with hl | hl
  · have h4 := hk (228 / 100) (72 / 100) (by norm_num) (by linarith) (by norm_num)
    have hx : 139 / 1000 ≤ 1 + x := by
      have hsq : (2 * x - 1) ^ 2 ≤ 9 := by nlinarith
      have h := mul_le_mul hsq (show bridgeEnvelope x - innerRadius ≤ 78 / 100 by linarith)
        (by linarith) (by norm_num)
      nlinarith [mul_le_mul_of_nonneg_left h hx0]
    have := mul_nonneg (show (0 : ℝ) ≤ 1 - highEnd by linarith) (show 0 ≤ 2 + x by linarith)
    linarith [bridge_outer_bound (E := endCofactor x) (d := bridgeRadius x - lowEnd) hx h1
      (by linarith) (by linarith) (by linarith)]
  · have h4 := hk (69 / 100) (22 / 100) (by norm_num) (by linarith) (by norm_num)
    rcases lt_trichotomy (endCofactor x) 0 with h | h | h
    · linarith [mul_pos_of_neg_of_neg h (sub_neg.2 hl),
        mul_nonneg (show (0 : ℝ) ≤ 69 / 100 by norm_num) hx0]
    · have hx1 : -1 < x := by
        refine lt_of_le_of_ne h0 fun hx => ?_
        rw [hE, ← hx] at h
        rw [← hx] at hm
        norm_num at h
        linarith
      rw [h, zero_mul, zero_add]
      linarith
    · have := mul_le_mul_of_nonneg_right (show 1 - highEnd ≤ 13 / 100 by linarith)
        (show 0 ≤ 2 + x by linarith)
      linarith [bridge_inner_bound (d := bridgeRadius x - lowEnd) h0 h (by linarith) (by linarith)]

/-- The triple angle of `sin` in `x = -cos t`. -/
theorem sin_three_mul_sq (t : ℝ) :
    Real.sin (3 * t) ^ 2 = (1 + -Real.cos t) * (2 * -Real.cos t - 1) ^ 2 *
      ((1 - -Real.cos t) * (1 + 2 * -Real.cos t) ^ 2) := by
  rw [Real.sin_sq, Real.cos_three_mul]
  ring

/-- The radius is the envelope where `cos 3t = -1` and the inner radius where `cos 3t = 1`. -/
theorem bridgeRadius_eq (t : ℝ) :
    bridgeRadius (-Real.cos t) = innerRadius +
      (bridgeEnvelope (-Real.cos t) - innerRadius) * (1 - Real.cos (3 * t)) / 2 := by
  rw [bridgeRadius, Real.cos_three_mul]
  ring

/-- The point of the disc with two holes at parameter `t`. -/
def bridgePoint (t : ℝ) : ℂ :=
  (bridgeRadius (-Real.cos t) : ℂ) * Complex.exp ((2 * t : ℝ) * Complex.I)

theorem normSq_bridgePoint (t : ℝ) :
    normSq (bridgePoint t) = bridgeRadius (-Real.cos t) ^ 2 := by
  rw [bridgePoint, map_mul, normSq_ofReal, normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I]
  ring

/-- The radius stays inside the domain of the radial map. -/
theorem bridgePoint_dom (t : ℝ) :
    0 < bridgeRadius (-Real.cos t) ∧ bridgeRadius (-Real.cos t) ^ 2 ≤ 1 ∧
      0 < denom (bridgeRadius (-Real.cos t) ^ 2) := by
  obtain ⟨hr, hr'⟩ := bridgeRadius_mem (x := -Real.cos t) (by linarith [Real.cos_le_one t])
    (by linarith [Real.neg_one_le_cos t])
  have h0 : 0 < bridgeRadius (-Real.cos t) := by linarith [innerRadius_bounds.1]
  have h1 : bridgeRadius (-Real.cos t) ^ 2 ≤ 1 := pow_le_one₀ h0.le hr'
  exact ⟨h0, h1, denom_pos_of_le_one h1⟩

/-- The positive factor left by the six contacts. -/
def contactCofactor (x : ℝ) : ℝ :=
  (1 + bridgeRadius x) * rimCofactor x *
    ((bridgeRadius x + innerRadius) * (bridgeEnvelope x - innerRadius) / 2) * holeCofactor x

/-- **The three boundary functions along the curve.** -/
theorem bridge_product (t : ℝ) :
    (1 - normSq (bridgePoint t)) * (normSq (bridgePoint t) - innerRadius ^ 2) *
        circleFn lowEnd highEnd (bridgePoint t) =
      Real.sin (3 * t) ^ 2 * contactCofactor (-Real.cos t) := by
  set x := -Real.cos t with hx
  have hre : (bridgePoint t).re = bridgeRadius x * (2 * x ^ 2 - 1) := by
    rw [bridgePoint, re_ofReal_mul, Complex.exp_ofReal_mul_I_re, Real.cos_two_mul, hx]
    ring
  have e2 : bridgeRadius x - innerRadius =
      (bridgeEnvelope x - innerRadius) * ((1 + x) * (2 * x - 1) ^ 2) / 2 := by
    unfold bridgeRadius; ring
  have e3 : circleFn lowEnd highEnd (bridgePoint t) = (1 - x) * holeCofactor x := by
    rw [circleFn, hre, normSq_bridgePoint, holeCofactor, mul_add, ← mul_assoc (1 - x),
      ← bridgeRadius_sub_highEnd, holeCentre, ← hx]
    ring
  rw [e3, normSq_bridgePoint, ← hx, sin_three_mul_sq, ← hx, contactCofactor,
    show 1 - bridgeRadius x ^ 2 = (1 + bridgeRadius x) * (1 - bridgeRadius x) by ring,
    show bridgeRadius x ^ 2 - innerRadius ^ 2 =
      (bridgeRadius x + innerRadius) * (bridgeRadius x - innerRadius) by ring,
    one_sub_bridgeRadius, e2]
  ring

/-- The positive factor in `1 - 2 cover d`. -/
def tunnelFactor : ℝ → ℝ := exists_tunnelFactor.choose

/-- The square of the height over `81/16 sin² 3t`. -/
def bridgeHeightSq (t : ℝ) : ℝ :=
  (1 - slope ^ 2) * tunnelFactor (holeDist (bridgePoint t)) * contactCofactor (-Real.cos t) /
    (denom (bridgeRadius (-Real.cos t) ^ 2) ^ 2 * chartRadius ^ 2)

theorem bridgeHeightSq_pos (t : ℝ) : 0 < bridgeHeightSq t := by
  have hx0 : -1 ≤ -Real.cos t := by linarith [Real.cos_le_one t]
  have hx1 : -Real.cos t ≤ 1 := by linarith [Real.neg_one_le_cos t]
  obtain ⟨hm, -⟩ := bridgeEnvelope_mem hx0 hx1
  obtain ⟨hR, -, hd⟩ := bridgePoint_dom t
  obtain ⟨s1, s2⟩ := slope_bounds
  obtain ⟨a1, a2⟩ := innerRadius_bounds
  have hc : 0 < contactCofactor (-Real.cos t) := by
    refine mul_pos (mul_pos (mul_pos (by linarith) (rimCofactor_pos hx0 hx1))
      (div_pos (mul_pos (by linarith) ?_) (by norm_num))) (holeCofactor_pos hx0 hx1)
    linarith [highEnd_bounds.1]
  exact div_pos (mul_pos (mul_pos (by nlinarith) (exists_tunnelFactor.choose_spec.2.1 _)) hc)
    (mul_pos (pow_pos hd 2) (pow_pos chartRadius_spec.1 2))

/-- **The square of the height of the curve is the height left by the tunnel.** -/
theorem bridgeHeightSq_spec (t : ℝ) :
    thickness (radial (bridgePoint t)) * tunnelHeight (bridgePoint t) =
      16 / 81 * (Real.sin (3 * t) ^ 2 * bridgeHeightSq t) := by
  obtain ⟨hR, -, hd⟩ := bridgePoint_dom t
  rw [← normSq_bridgePoint] at hd
  rw [thickness_radial (by rw [normSq_bridgePoint]; positivity) hd, tunnelHeight,
    exists_tunnelFactor.choose_spec.2.2, holeDist_sub, bridgeHeightSq, tunnelFactor,
    ← normSq_bridgePoint]
  linear_combination (16 * (1 - slope ^ 2) / 81 *
    exists_tunnelFactor.choose (holeDist (bridgePoint t)) /
    (denom (normSq (bridgePoint t)) ^ 2 * chartRadius ^ 2)) * bridge_product t

theorem contDiff_bridgeRadius : ContDiff ℝ ∞ fun t => bridgeRadius (-Real.cos t) := by
  unfold bridgeRadius bridgeEnvelope
  fun_prop

theorem contDiff_bridgePoint : ContDiff ℝ ∞ bridgePoint :=
  (ofRealCLM.contDiff.comp contDiff_bridgeRadius).mul
    (Complex.contDiff_exp.comp ((ofRealCLM.contDiff.comp
      (contDiff_const.mul contDiff_id : ContDiff ℝ ∞ fun t : ℝ => 2 * t)).mul contDiff_const))

theorem contDiff_bridgeHeightSq : ContDiff ℝ ∞ bridgeHeightSq := by
  have hk : ContDiff ℝ ∞ tunnelFactor := exists_tunnelFactor.choose_spec.1
  have hd : ContDiff ℝ ∞ fun t => holeDist (bridgePoint t) :=
    (contDiff_normSq.comp (contDiff_bridgePoint.sub contDiff_const)).div_const _
  have hc : ContDiff ℝ ∞ fun t => contactCofactor (-Real.cos t) := by
    unfold contactCofactor holeCofactor endCofactor rimCofactor bridgeRadius bridgeEnvelope
    fun_prop
  exact ((contDiff_const.mul (hk.comp hd)).mul hc).div
    (((contDiff_const.mul (contDiff_bridgeRadius.pow 2)).add contDiff_const).pow 2
      |>.mul contDiff_const)
    fun t => (mul_pos (pow_pos (bridgePoint_dom t).2.2 2) (pow_pos chartRadius_spec.1 2)).ne'

theorem periodic_bridgePoint : Function.Periodic bridgePoint (2 * Real.pi) := fun t => by
  rw [bridgePoint, bridgePoint, Real.cos_add_two_pi]
  congr 1
  rw [show (2 * (t + 2 * Real.pi) : ℝ) = 2 * t + (2 : ℕ) * (2 * Real.pi) by push_cast; ring]
  apply Complex.ext <;>
    simp only [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
      Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi]

theorem periodic_bridgeHeightSq : Function.Periodic bridgeHeightSq (2 * Real.pi) := fun t => by
  rw [bridgeHeightSq, bridgeHeightSq, periodic_bridgePoint t, Real.cos_add_two_pi]

end Manifold3.TunnelOne

end
