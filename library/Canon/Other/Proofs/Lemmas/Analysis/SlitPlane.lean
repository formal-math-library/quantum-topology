/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.RCLike.Sqrt
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The unit disc as the plane with two slits

The rational map `u ↦ 2 u / (1 + u²)` carries the open unit disc biholomorphically onto the plane
without the two slits `{w | w.im = 0, 1 ≤ |w.re|}`; the inverse is `w ↦ w / (1 + √(1 - w²))`.

Straight rays leaving the plane at one of the three ends `-1`, `1`, `∞` come back to arcs which
run into the circle monotonically: along a ray at `-1` in a direction within `π / 3` of the
positive real axis the modulus of the preimage decreases to `1` as the ray approaches `-1`, and
symmetrically at `1`; along every ray from the origin off the real axis it increases to `1` as
the ray goes to `∞`.

## Main declarations

* `slitMap`: the map as an open partial homeomorphism of the plane;
* `contDiffOn_slitMap`, `contDiffOn_slitMap_symm`: it is a diffeomorphism;
* `exists_hasDerivAt_norm_slitMap_symm`, `exists_hasDerivAt_norm_slitMap_symm_one`,
  `exists_hasDerivAt_norm_slitMap_symm_ray`: monotonicity at the three ends;
* `norm_slitMap_symm_add_one_le`, `norm_slitMap_symm_sub_one_le`,
  `norm_slitMap_symm_sub_I_le`: the limits at the three ends.
-/

open Metric Set
open scoped ContDiff ComplexConjugate

namespace Complex

/-- The plane without the two slits `{w | w.im = 0, 1 ≤ |w.re|}`. -/
def doubleSlitPlane : Set ℂ := {w | w.im ≠ 0 ∨ |w.re| < 1}

theorem mem_doubleSlitPlane {w : ℂ} : w ∈ doubleSlitPlane ↔ w.im ≠ 0 ∨ |w.re| < 1 :=
  Iff.rfl

theorem neg_mem_doubleSlitPlane {w : ℂ} : -w ∈ doubleSlitPlane ↔ w ∈ doubleSlitPlane := by
  simp [mem_doubleSlitPlane]

theorem isOpen_doubleSlitPlane : IsOpen doubleSlitPlane :=
  (isOpen_ne.preimage continuous_im).union
    (isOpen_Iio.preimage (continuous_abs.comp continuous_re))

private theorem one_sub_sq_mem_slitPlane {w : ℂ} (hw : w ∈ doubleSlitPlane) :
    1 - w ^ 2 ∈ slitPlane := by
  rw [mem_slitPlane_iff]
  rcases hw with h | h
  · by_cases hr : w.re = 0
    · exact Or.inl (by simp [pow_two, hr]; nlinarith [sq_nonneg w.im])
    · exact Or.inr (by simp [pow_two]; intro h'; exact mul_ne_zero hr h (by linarith))
  · refine Or.inl ?_
    simp [pow_two]
    nlinarith [abs_nonneg w.re, sq_abs w.re, sq_nonneg w.im]

private theorem re_sqrt_pos {a : ℂ} (ha : a ∈ slitPlane) : 0 < a.sqrt.re := by
  rw [Complex.sqrt, cpow_inv_two_re]
  refine Real.sqrt_pos.2 (half_pos ?_)
  rcases mem_slitPlane_iff.1 ha with h | h
  · positivity
  · have : |a.re| < ‖a‖ := abs_re_lt_norm.2 h
    linarith [neg_abs_le a.re]

private theorem sqrt_sq_self (a : ℂ) : a.sqrt ^ 2 = a := by
  rw [Complex.sqrt, cpow_ofNat_inv_pow]

private theorem eq_of_sq_eq_of_re_pos {s t : ℂ} (h : s ^ 2 = t ^ 2) (hs : 0 < s.re)
    (ht : 0 < t.re) : s = t := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 h with h | h
  · exact h
  · simp [h] at hs; linarith

private theorem one_add_sq_ne_zero {u : ℂ} (hu : u ∈ ball (0 : ℂ) 1) : 1 + u ^ 2 ≠ 0 := by
  intro h
  have h1 : ‖u‖ ^ 2 = 1 := by
    rw [← norm_pow, eq_neg_of_add_eq_zero_right h, norm_neg, norm_one]
  have := mem_ball_zero_iff.1 hu
  nlinarith [norm_nonneg u]

private theorem im_slit (u : ℂ) :
    (2 * u / (1 + u ^ 2)).im = 2 * u.im * (1 - normSq u) / normSq (1 + u ^ 2) := by
  simp only [div_im, normSq_apply]
  simp [pow_two]
  ring

private theorem slit_mem {u : ℂ} (hu : u ∈ ball (0 : ℂ) 1) :
    2 * u / (1 + u ^ 2) ∈ doubleSlitPlane := by
  have hn : normSq u < 1 := by
    rw [normSq_eq_norm_sq]
    nlinarith [mem_ball_zero_iff.1 hu, norm_nonneg u]
  by_cases hi : u.im = 0
  · refine Or.inr ?_
    obtain ⟨x, rfl⟩ : ∃ x : ℝ, u = x := ⟨u.re, Complex.ext rfl (by simp [hi])⟩
    have hx : x ^ 2 < 1 := by simpa [pow_two] using hn
    have : (2 * (x : ℂ) / (1 + (x : ℂ) ^ 2)).re = 2 * x / (1 + x ^ 2) := by
      rw [show (2 * (x : ℂ) / (1 + (x : ℂ) ^ 2)) = ((2 * x / (1 + x ^ 2) : ℝ) : ℂ) by
          push_cast; rfl,
        ofReal_re]
    rw [this, abs_lt]
    have h0 : 0 < 1 + x ^ 2 := by positivity
    rw [lt_div_iff₀ h0, div_lt_iff₀ h0]
    constructor <;> nlinarith [sq_nonneg (x - 1), sq_nonneg (x + 1)]
  · refine Or.inl ?_
    rw [im_slit]
    have : normSq (1 + u ^ 2) ≠ 0 := by
      simpa [map_eq_zero] using one_add_sq_ne_zero hu
    simp [hi, this, sub_ne_zero, hn.ne']

private theorem one_add_sqrt_ne_zero {w : ℂ} (hw : w ∈ doubleSlitPlane) :
    1 + (1 - w ^ 2).sqrt ≠ 0 := by
  intro h
  have := congrArg re h
  simp at this
  linarith [re_sqrt_pos (one_sub_sq_mem_slitPlane hw)]

private theorem unslit_mem {w : ℂ} (hw : w ∈ doubleSlitPlane) :
    w / (1 + (1 - w ^ 2).sqrt) ∈ ball (0 : ℂ) 1 := by
  have hs := re_sqrt_pos (one_sub_sq_mem_slitPlane hw)
  have h1 := one_add_sqrt_ne_zero hw
  have hq := sqrt_sq_self (1 - w ^ 2)
  generalize (1 - w ^ 2).sqrt = s at hs h1 hq ⊢
  have hsq : (w / (1 + s)) ^ 2 = (1 - s) / (1 + s) := by
    field_simp
    linear_combination hq
  have hlt : ‖1 - s‖ < ‖1 + s‖ := by
    rw [← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), ← normSq_eq_norm_sq, ← normSq_eq_norm_sq]
    simp [normSq_apply]
    nlinarith
  have h2 : ‖w / (1 + s)‖ ^ 2 < 1 ^ 2 := by
    rw [← norm_pow, hsq, norm_div, one_pow, div_lt_one (norm_pos_iff.2 h1)]
    exact hlt
  rw [mem_ball_zero_iff]
  exact (sq_lt_sq₀ (norm_nonneg _) zero_le_one).1 h2

private theorem sqrt_slit {u : ℂ} (hu : u ∈ ball (0 : ℂ) 1) :
    (1 - (2 * u / (1 + u ^ 2)) ^ 2).sqrt = (1 - u ^ 2) / (1 + u ^ 2) := by
  have h0 := one_add_sq_ne_zero hu
  refine eq_of_sq_eq_of_re_pos ?_ (re_sqrt_pos (one_sub_sq_mem_slitPlane (slit_mem hu))) ?_
  · rw [sqrt_sq_self]
    field_simp
    ring
  · have hn : normSq u < 1 := by
      rw [normSq_eq_norm_sq]
      nlinarith [mem_ball_zero_iff.1 hu, norm_nonneg u]
    have hp : 0 < normSq (1 + u ^ 2) := normSq_pos.2 h0
    rw [div_re, ← add_div]
    refine div_pos ?_ hp
    simp [pow_two]
    simp [normSq_apply] at hn
    nlinarith [mul_self_nonneg u.re, mul_self_nonneg u.im]

private theorem unslit_slit {u : ℂ} (hu : u ∈ ball (0 : ℂ) 1) :
    2 * u / (1 + u ^ 2) / (1 + (1 - (2 * u / (1 + u ^ 2)) ^ 2).sqrt) = u := by
  have h0 := one_add_sq_ne_zero hu
  rw [sqrt_slit hu, one_add_div h0]
  field_simp
  ring

private theorem slit_unslit {w : ℂ} (hw : w ∈ doubleSlitPlane) :
    2 * (w / (1 + (1 - w ^ 2).sqrt)) / (1 + (w / (1 + (1 - w ^ 2).sqrt)) ^ 2) = w := by
  have h1 := one_add_sqrt_ne_zero hw
  have h0 := one_add_sq_ne_zero (unslit_mem hw)
  have hq := sqrt_sq_self (1 - w ^ 2)
  generalize (1 - w ^ 2).sqrt = s at h1 h0 hq ⊢
  rw [div_eq_iff h0]
  field_simp
  linear_combination (-w) * hq

private theorem continuousOn_slit :
    ContinuousOn (fun u : ℂ => 2 * u / (1 + u ^ 2)) (ball 0 1) :=
  (by fun_prop : Continuous fun u : ℂ => 2 * u).continuousOn.div₀
    (by fun_prop : Continuous fun u : ℂ => 1 + u ^ 2).continuousOn
    fun _ hu => one_add_sq_ne_zero hu

private theorem continuousOn_unslit :
    ContinuousOn (fun w : ℂ => w / (1 + (1 - w ^ 2).sqrt)) doubleSlitPlane :=
  fun _ hw => (continuousAt_id.div₀ (continuousAt_const.add
    ((continuousAt_const.sub (continuousAt_id.pow 2)).cpow continuousAt_const
      (one_sub_sq_mem_slitPlane hw))) (one_add_sqrt_ne_zero hw)).continuousWithinAt

private noncomputable def slitEquiv : PartialEquiv ℂ ℂ where
  toFun u := 2 * u / (1 + u ^ 2)
  invFun w := w / (1 + (1 - w ^ 2).sqrt)
  source := ball 0 1
  target := doubleSlitPlane
  map_source' _ hu := by exact slit_mem hu
  map_target' _ hw := by exact unslit_mem hw
  left_inv' _ hu := by exact unslit_slit hu
  right_inv' _ hw := by exact slit_unslit hw

/-- The map `u ↦ 2 u / (1 + u²)` of the open unit disc onto the plane without the slits
`{w | w.im = 0, 1 ≤ |w.re|}`, with inverse `w ↦ w / (1 + √(1 - w²))`. -/
noncomputable def slitMap : OpenPartialHomeomorph ℂ ℂ where
  toPartialEquiv := slitEquiv
  open_source := isOpen_ball
  open_target := isOpen_doubleSlitPlane
  continuousOn_toFun := continuousOn_slit
  continuousOn_invFun := continuousOn_unslit

theorem slitMap_apply (u : ℂ) : slitMap u = 2 * u / (1 + u ^ 2) :=
  rfl

theorem slitMap_symm_apply (w : ℂ) : slitMap.symm w = w / (1 + (1 - w ^ 2).sqrt) :=
  rfl

theorem slitMap_source : slitMap.source = ball 0 1 :=
  rfl

theorem differentiableOn_slitMap : DifferentiableOn ℂ slitMap (ball 0 1) :=
  DifferentiableOn.div (by fun_prop) (by fun_prop) fun _ hu => one_add_sq_ne_zero hu

theorem differentiableOn_slitMap_symm : DifferentiableOn ℂ slitMap.symm doubleSlitPlane := by
  refine DifferentiableOn.div differentiableOn_id ((differentiableOn_const _).add ?_)
    fun w hw => one_add_sqrt_ne_zero hw
  intro w hw
  exact (DifferentiableAt.cpow (f := fun w : ℂ => 1 - w ^ 2) (g := fun _ => (2⁻¹ : ℂ))
    (by fun_prop) (differentiableAt_const _) (one_sub_sq_mem_slitPlane hw)).differentiableWithinAt

theorem contDiffOn_slitMap : ContDiffOn ℝ ∞ slitMap (ball 0 1) :=
  (differentiableOn_slitMap.contDiffOn isOpen_ball).restrict_scalars ℝ

theorem contDiffOn_slitMap_symm : ContDiffOn ℝ ∞ slitMap.symm doubleSlitPlane :=
  (differentiableOn_slitMap_symm.contDiffOn isOpen_doubleSlitPlane).restrict_scalars ℝ

/-- The map preserves the two open half planes. -/
theorem slitMap_im_pos_iff {u : ℂ} (hu : u ∈ ball (0 : ℂ) 1) :
    0 < (slitMap u).im ↔ 0 < u.im := by
  have hn : 0 < 1 - normSq u := by
    rw [normSq_eq_norm_sq]
    nlinarith [mem_ball_zero_iff.1 hu, norm_nonneg u]
  have hp : 0 < normSq (1 + u ^ 2) := normSq_pos.2 (one_add_sq_ne_zero hu)
  rw [slitMap_apply, im_slit, div_pos_iff_of_pos_right hp, mul_pos_iff_of_pos_right hn]
  simp

theorem slitMap_symm_neg (w : ℂ) : slitMap.symm (-w) = -slitMap.symm w := by
  simp [slitMap_symm_apply, neg_div]

/-! ### The three ends -/

private theorem one_add_sq_symm_mul {w : ℂ} (hw : w ∈ doubleSlitPlane) :
    2 * slitMap.symm w = w * (1 + slitMap.symm w ^ 2) := by
  have := slitMap.right_inv hw
  rw [slitMap_apply, div_eq_iff (one_add_sq_ne_zero (slitMap.map_target hw))] at this
  exact this

private theorem symm_ne_zero {w : ℂ} (hw : w ∈ doubleSlitPlane) (h : w ≠ 0) :
    slitMap.symm w ≠ 0 :=
  div_ne_zero h (one_add_sqrt_ne_zero hw)

private theorem hasDerivAt_symm {w : ℂ} (hw : w ∈ doubleSlitPlane) :
    HasDerivAt slitMap.symm ((1 + slitMap.symm w ^ 2) ^ 2 / (2 * (1 - slitMap.symm w ^ 2))) w := by
  have hu : slitMap.symm w ∈ ball (0 : ℂ) 1 := slitMap.map_target hw
  have h0 := one_add_sq_ne_zero hu
  have h1 : 1 - slitMap.symm w ^ 2 ≠ 0 := by
    rw [sub_ne_zero]
    intro h
    have := congrArg (‖·‖) h
    simp only [norm_one, norm_pow] at this
    nlinarith [mem_ball_zero_iff.1 hu, norm_nonneg (slitMap.symm w)]
  have hd : HasDerivAt slitMap (2 * (1 - slitMap.symm w ^ 2) / (1 + slitMap.symm w ^ 2) ^ 2)
      (slitMap.symm w) := by
    have := ((hasDerivAt_id (slitMap.symm w)).const_mul (2 : ℂ)).div
      ((hasDerivAt_pow 2 (slitMap.symm w)).const_add 1) h0
    refine (this.congr_deriv ?_).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun u => by simp [slitMap_apply])
    simp only [id]
    norm_num
    ring
  have := slitMap.hasDerivAt_symm hw
    (div_ne_zero (mul_ne_zero two_ne_zero h1) (pow_ne_zero 2 h0)) hd
  rwa [inv_div] at this

/-- The derivative of the modulus of the preimage along a line. -/
private theorem hasDerivAt_norm_symm_line {a b : ℂ} {x : ℝ}
    (hw : a + x * b ∈ doubleSlitPlane) (h : a + x * b ≠ 0) :
    let u := slitMap.symm (a + x * b)
    HasDerivAt (fun y : ℝ => ‖slitMap.symm (a + y * b)‖)
      ((conj u * b * (1 + u ^ 2) ^ 2 / (2 * (1 - u ^ 2))).re / ‖u‖) x := by
  intro u
  have hl : HasDerivAt (fun y : ℝ => a + y * b) b x := by
    simpa using (ofRealCLM.hasDerivAt.mul_const b).const_add a
  have hf := (hasDerivAt_symm hw).comp x hl
  have h2 := hf.norm_sq
  have hne : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 (symm_ne_zero hw h))
  have h3 := h2.sqrt hne
  convert h3 using 1
  · funext y
    simp [Real.sqrt_sq (norm_nonneg _)]
  · rw [Function.comp_apply, Real.sqrt_sq (norm_nonneg _), Complex.inner]
    rw [div_eq_div_iff (norm_ne_zero_iff.2 (symm_ne_zero hw h))
      (by simpa using symm_ne_zero hw h)]
    simp only [u]
    ring_nf

/-- A ray at `-1` in a direction of positive real part starts in the slit plane. -/
theorem neg_one_add_ray_mem {r θ : ℝ} (hθ : |θ| ≤ Real.pi / 3) (hr : 0 < r) (hr2 : r < 2) :
    (-1 + r * exp (θ * I) : ℂ) ∈ doubleSlitPlane := by
  rw [mem_doubleSlitPlane, or_iff_not_imp_left, not_not]
  intro him
  simp [exp_ofReal_mul_I_re, exp_ofReal_mul_I_im] at him ⊢
  rcases him with h | h
  · exact absurd h hr.ne'
  have hc : Real.cos θ = 1 := by
    have h1 := Real.sin_sq_add_cos_sq θ
    have h2 : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo
      ⟨by linarith [(abs_le.1 hθ).1, Real.pi_pos], by linarith [(abs_le.1 hθ).2, Real.pi_pos]⟩
    rw [h] at h1
    nlinarith
  rw [hc, mul_one, abs_lt]
  constructor <;> linarith

/-- The preimages of the rays at `-1` tend to `-1`, uniformly in the direction. -/
theorem norm_slitMap_symm_add_one_le {r θ : ℝ} (hθ : |θ| ≤ Real.pi / 3) (hr : 0 < r)
    (hr2 : r < 2) : ‖slitMap.symm (-1 + r * exp (θ * I)) + 1‖ ≤ √(2 * r) := by
  have hw := neg_one_add_ray_mem hθ hr hr2
  have hu := slitMap.map_target hw
  have hm := one_add_sq_symm_mul hw
  rw [slitMap_source, mem_ball_zero_iff] at hu
  generalize slitMap.symm (-1 + r * exp (θ * I)) = u at hu hm ⊢
  refine Real.le_sqrt_of_sq_le ?_
  rw [← norm_pow, show (u + 1) ^ 2 = (r * exp (θ * I)) * (1 + u ^ 2) by linear_combination hm,
    norm_mul, norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_of_nonneg hr.le]
  have : ‖1 + u ^ 2‖ ≤ 2 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_one, norm_pow]
    nlinarith [norm_nonneg u]
  nlinarith

/-- The preimages of the rays at `1` tend to `1`, uniformly in the direction. -/
theorem norm_slitMap_symm_sub_one_le {r θ : ℝ} (hθ : |θ| ≤ Real.pi / 3) (hr : 0 < r)
    (hr2 : r < 2) : ‖slitMap.symm (1 - r * exp (θ * I)) - 1‖ ≤ √(2 * r) := by
  rw [show (1 - r * exp (θ * I) : ℂ) = -(-1 + r * exp (θ * I)) by ring, slitMap_symm_neg,
    show ∀ z : ℂ, -z - 1 = -(z + 1) from fun z => by ring, norm_neg]
  exact norm_slitMap_symm_add_one_le hθ hr hr2

/-- Along a ray at `-1` the modulus of the preimage decreases with the distance from `-1`. -/
theorem exists_hasDerivAt_norm_slitMap_symm {r θ : ℝ} (hθ : |θ| ≤ Real.pi / 3) (hr : 0 < r)
    (hr2 : r ≤ 1 / 200) :
    ∃ d < 0, HasDerivAt (fun x : ℝ => ‖slitMap.symm (-1 + x * exp (θ * I))‖) d r := by
  have hw := neg_one_add_ray_mem hθ hr (by linarith)
  have hne : (-1 + r * exp (θ * I) : ℂ) ≠ 0 := by
    intro h
    have h1 : ‖(r : ℂ) * exp (θ * I)‖ = 1 := by
      rw [eq_neg_of_add_eq_zero_right h, neg_neg, norm_one]
    rw [norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_of_nonneg hr.le] at h1
    linarith
  refine ⟨_, ?_, hasDerivAt_norm_symm_line hw hne⟩
  refine div_neg_of_neg_of_pos ?_ (norm_pos_iff.2 (symm_ne_zero hw hne))
  have hu := slitMap.map_target hw
  have h0 := one_add_sq_ne_zero hu
  have hm := one_add_sq_symm_mul hw
  have hv : ‖slitMap.symm (-1 + r * exp (θ * I)) + 1‖ ≤ 1 / 10 := by
    refine (norm_slitMap_symm_add_one_le hθ hr (by linarith)).trans ?_
    rw [Real.sqrt_le_left (by norm_num)]
    linarith
  rw [slitMap_source, mem_ball_zero_iff] at hu
  have hcos : 1 / 2 ≤ (exp (θ * I)).re := by
    rw [exp_ofReal_mul_I_re, ← Real.cos_abs, ← Real.cos_pi_div_three]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg θ) (by linarith [Real.pi_pos]) hθ
  have he : ‖exp (θ * I)‖ = 1 := norm_exp_ofReal_mul_I θ
  generalize exp (θ * I) = e at hcos he hm hw hne hu h0 hv ⊢
  generalize slitMap.symm (-1 + r * e) = u at hu h0 hm hv ⊢
  set v := u + 1 with hvdef
  have hsq : v ^ 2 = r * (e * (1 + u ^ 2)) := by rw [hvdef]; linear_combination hm
  -- the square of `v` points into the right half plane, so `v.re` dominates `v.im`
  have h12 : ‖(1 + u ^ 2) - 2‖ ≤ 21 / 100 := by
    rw [show (1 + u ^ 2) - 2 = v ^ 2 - 2 * v by rw [hvdef]; ring]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_pow, norm_mul, RCLike.norm_ofNat]
    nlinarith [norm_nonneg v]
  have hpos : 0 < (v ^ 2).re := by
    rw [hsq, re_ofReal_mul]
    refine mul_pos hr ?_
    have h := (abs_le.1 (abs_re_le_norm (e * ((1 + u ^ 2) - 2)))).1
    rw [norm_mul, he, one_mul] at h
    have : (e * (1 + u ^ 2)).re = (e * ((1 + u ^ 2) - 2)).re + 2 * e.re := by
      simp [mul_sub]; ring
    linarith
  have hk : ‖conj u * (1 + u ^ 2) / (1 - u) + 1‖ < 1 / 2 := by
    have h1u : 19 / 10 ≤ ‖1 - u‖ := by
      have := norm_sub_norm_le (2 : ℂ) v
      rw [show (2 : ℂ) - v = 1 - u by rw [hvdef]; ring, RCLike.norm_ofNat] at this
      linarith
    have h1u0 : (1 - u) ≠ 0 := norm_pos_iff.1 (by linarith)
    rw [div_add_one h1u0, norm_div, div_lt_iff₀ (by linarith)]
    have : conj u * (1 + u ^ 2) + (1 - u) = conj v + u * (conj u * u - 1) := by
      rw [hvdef, map_add, map_one]; ring
    rw [this]
    refine (norm_add_le _ _).trans_lt ?_
    rw [RCLike.norm_conj, norm_mul]
    have h2 : ‖conj u * u - 1‖ ≤ 2 * ‖v‖ := by
      rw [show conj u * u - 1 = (conj v) * u - v by rw [hvdef, map_add, map_one]; ring]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, RCLike.norm_conj]
      nlinarith [norm_nonneg v]
    nlinarith [norm_nonneg u, norm_nonneg (conj u * u - 1)]
  have hkey : conj u * e * (1 + u ^ 2) ^ 2 / (2 * (1 - u ^ 2)) =
      ((1 / (2 * r) : ℝ) : ℂ) * ((conj u * (1 + u ^ 2) / (1 - u) + 1) * v - v) := by
    have hr0 : (r : ℂ) ≠ 0 := ofReal_ne_zero.2 hr.ne'
    have h1 : (1 : ℂ) - u ≠ 0 := fun h => by
      rw [← sub_eq_zero.1 h, norm_one] at hu; exact lt_irrefl _ hu
    have h2 : (1 : ℂ) + u ≠ 0 := fun h => by
      rw [eq_neg_of_add_eq_zero_right h, norm_neg, norm_one] at hu; exact lt_irrefl _ hu
    rw [show (1 : ℂ) - u ^ 2 = (1 - u) * (1 + u) by ring]
    push_cast
    field_simp
    rw [hvdef] at hsq ⊢
    linear_combination (-(conj u) * (1 + u ^ 2)) * hsq
  rw [hkey, re_ofReal_mul]
  refine mul_neg_of_pos_of_neg (by positivity) ?_
  have hv0 : 0 < ‖v‖ := norm_pos_iff.2 fun h => by simp [h] at hpos
  have hvre : 0 < v.re := by
    have h1 : v = u + 1 := hvdef
    have h2 : -1 < u.re := by linarith [(abs_le.1 (abs_re_le_norm u)).1]
    simp [h1]
    linarith
  have hdom : ‖v‖ < 2 * v.re := by
    rw [← sq_lt_sq₀ (norm_nonneg _) (by linarith), ← normSq_eq_norm_sq, normSq_apply]
    simp [pow_two] at hpos
    nlinarith
  have := (abs_le.1 (abs_re_le_norm ((conj u * (1 + u ^ 2) / (1 - u) + 1) * v))).2
  rw [norm_mul] at this
  rw [sub_re]
  nlinarith [mul_lt_mul_of_pos_right hk hv0]

/-- Along a ray at `1` the modulus of the preimage decreases with the distance from `1`. -/
theorem exists_hasDerivAt_norm_slitMap_symm_one {r θ : ℝ} (hθ : |θ| ≤ Real.pi / 3) (hr : 0 < r)
    (hr2 : r ≤ 1 / 200) :
    ∃ d < 0, HasDerivAt (fun x : ℝ => ‖slitMap.symm (1 - x * exp (θ * I))‖) d r := by
  obtain ⟨d, hd, h⟩ := exists_hasDerivAt_norm_slitMap_symm hθ hr hr2
  refine ⟨d, hd, ?_⟩
  convert h using 2 with x
  rw [show (1 - x * exp (θ * I) : ℂ) = -(-1 + x * exp (θ * I)) by ring, slitMap_symm_neg,
    norm_neg]

/-- The preimages of the points going to infinity in the upper half plane tend to `I`. -/
theorem norm_slitMap_symm_sub_I_le {w : ℂ} (hw : 0 < w.im) :
    ‖slitMap.symm w - I‖ ≤ 2 / ‖w‖ := by
  have hmem : w ∈ doubleSlitPlane := Or.inl hw.ne'
  have hu := slitMap.map_target hmem
  have him : 0 < (slitMap.symm w).im := by
    rw [← slitMap_im_pos_iff hu, slitMap.right_inv hmem]
    exact hw
  have hm := one_add_sq_symm_mul hmem
  rw [slitMap_source, mem_ball_zero_iff] at hu
  generalize slitMap.symm w = u at hu hm him ⊢
  have hw0 : (0 : ℝ) < ‖w‖ := norm_pos_iff.2 fun h => by simp [h] at hw
  have h1 : 1 ≤ ‖u + I‖ := by
    refine le_trans ?_ ((le_abs_self _).trans (abs_im_le_norm (u + I)))
    simp
    linarith
  rw [le_div_iff₀ hw0]
  have h2 : (u - I) * w * (u + I) = 2 * u := by
    linear_combination -hm - w * I_sq
  have h3 := congrArg (‖·‖) h2
  simp only [norm_mul, RCLike.norm_ofNat] at h3
  nlinarith [mul_nonneg (norm_nonneg (u - I)) hw0.le]

/-- Along every ray from the origin in the slit plane the modulus of the preimage increases. -/
theorem exists_hasDerivAt_norm_slitMap_symm_ray {R θ : ℝ} (hR : 0 < R)
    (hw : (R * exp (θ * I) : ℂ) ∈ doubleSlitPlane) :
    ∃ d, 0 < d ∧ HasDerivAt (fun x : ℝ => ‖slitMap.symm (x * exp (θ * I))‖) d R := by
  have hne : (R * exp (θ * I) : ℂ) ≠ 0 := mul_ne_zero (ofReal_ne_zero.2 hR.ne') (exp_ne_zero _)
  have h := hasDerivAt_norm_symm_line (a := 0) (b := exp (θ * I)) (x := R)
    (by rwa [zero_add]) (by rwa [zero_add])
  simp only [zero_add] at h
  refine ⟨_, ?_, h⟩
  have hu0 := symm_ne_zero hw hne
  refine div_pos ?_ (norm_pos_iff.2 hu0)
  have hu := slitMap.map_target hw
  have h0 := one_add_sq_ne_zero hu
  have hm := one_add_sq_symm_mul hw
  rw [slitMap_source, mem_ball_zero_iff] at hu
  generalize exp (θ * I) = e at hm hw hne hu hu0 h0 ⊢
  generalize slitMap.symm (R * e) = u at hu h0 hm hu0 ⊢
  have hn : normSq u < 1 := by
    rw [normSq_eq_norm_sq]
    nlinarith [norm_nonneg u]
  have h1 : 1 - u ^ 2 ≠ 0 := by
    rw [sub_ne_zero]
    intro h
    have := congrArg (‖·‖) h
    simp only [norm_one, norm_pow] at this
    nlinarith [norm_nonneg u]
  have hkey : conj u * e * (1 + u ^ 2) ^ 2 / (2 * (1 - u ^ 2)) =
      ((normSq u / R : ℝ) : ℂ) * ((1 + u ^ 2) / (1 - u ^ 2)) := by
    have hR0 : (R : ℂ) ≠ 0 := ofReal_ne_zero.2 hR.ne'
    push_cast
    rw [normSq_eq_conj_mul_self]
    field_simp
    linear_combination (-(conj u)) * hm
  rw [hkey, re_ofReal_mul]
  refine mul_pos (div_pos (normSq_pos.2 hu0) hR) ?_
  rw [div_re, ← add_div]
  refine div_pos ?_ (normSq_pos.2 h1)
  simp [pow_two]
  simp [normSq_apply] at hn
  nlinarith [mul_self_nonneg u.re, mul_self_nonneg u.im]

end Complex
