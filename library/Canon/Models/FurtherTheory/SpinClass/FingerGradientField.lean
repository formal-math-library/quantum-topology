/-
A gradient-like field on the product of the two-sphere and the circle.
-/
import Canon.Lemmas.HeegaardFloer.SphereCircleModel
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# A gradient-like field for the diagram of `S² × S¹` with two crossings

With `z` the height `x₂` on the sphere and `c = exp (i t)` on the circle, the field climbs the
meridians with speed `1 - z²` along the axis and turns the circle with the speed
`a(z) sin t + b(z) x₁`: the cutoff `a` is the sign of `z` near the poles and vanishes for
`|z| ≤ 1/2`, and `b` lives on `1/8 ≤ z ≤ 3/8`, where it turns each meridian back by its value of
`x₁` on the equator.  The function `z - ε a(z) cos t` increases along it.

## Main definitions

* `FurtherTheory.FingerGradient.field`, `FurtherTheory.FingerGradient.height`.

## Main results

* `FurtherTheory.FingerGradient.mfderiv_incl_field`: the velocity in `ℝ³ × ℂ`.
* `FurtherTheory.FingerGradient.field_eq_zero_iff`: the zeros.
* `FurtherTheory.FingerGradient.height_increases`: the function increases.
-/

open scoped Manifold ContDiff Topology
open Set Metric Filter Real Module
open HeegaardFloer
open HeegaardFloer.SphereCircleModel (Space)

noncomputable section

namespace FurtherTheory.FingerGradient

attribute [local instance] SphereCircleModel.fact_finrank SphereCircleModel.chartedSpace
  SphereCircleModel.isManifold

/-- Euclidean space. -/
abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The point of `ℝ³ × ℂ` of a point of the product. -/
def incl (p : Space) : E3 × ℂ := ((p.1 : E3), (p.2 : ℂ))

/-- The inclusion is smooth. -/
theorem contMDiff_incl : ContMDiff (𝓡 3) 𝓘(ℝ, E3 × ℂ) ∞ incl :=
  SphereCircleModel.contMDiff_coe_fst.prodMk_space SphereCircleModel.contMDiff_coe_snd

/-- The squares of the coordinates sum to one. -/
theorem sum_sq (p : Space) : (incl p).1 0 ^ 2 + (incl p).1 1 ^ 2 + (incl p).1 2 ^ 2 = 1 := by
  have h := mem_sphere_zero_iff_norm.1 p.1.2
  rw [EuclideanSpace.norm_eq, sqrt_eq_one] at h
  simpa [Fin.sum_univ_three, sq_abs, incl] using h

/-- The squares of the parts of the point of the circle sum to one. -/
theorem sum_sq_circle (p : Space) : (incl p).2.re ^ 2 + (incl p).2.im ^ 2 = 1 := by
  have h := Complex.sq_norm (p.2 : ℂ)
  rw [Circle.norm_coe, Complex.normSq_apply] at h
  simp only [incl]
  linarith

/-! ### The profiles -/

/-- The cutoff: the sign of `z` near the poles, zero near the equator. -/
def cut (z : ℝ) : ℝ := smoothTransition (4 * z - 2) - smoothTransition (-4 * z - 2)

/-- The turn of a meridian up to the height `z`, per unit of `x₁` on the equator. -/
def turn (z : ℝ) : ℝ := -smoothTransition (4 * z - 1 / 2)

/-- The speed of the turn. -/
def turnSpeed (z : ℝ) : ℝ := deriv turn z * √(1 - z ^ 2)

theorem contDiff_cut : ContDiff ℝ ∞ cut :=
  (smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)).sub
    (smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const))

theorem contDiff_turn : ContDiff ℝ ∞ turn :=
  (smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)).neg

theorem cut_eq_zero {z : ℝ} (h : |z| ≤ 1 / 2) : cut z = 0 := by
  rw [abs_le] at h
  rw [cut, smoothTransition.zero_of_nonpos (by linarith),
    smoothTransition.zero_of_nonpos (by linarith), sub_zero]

theorem cut_eq_one {z : ℝ} (h : 3 / 4 ≤ z) : cut z = 1 := by
  rw [cut, smoothTransition.one_of_one_le (by linarith),
    smoothTransition.zero_of_nonpos (by linarith), sub_zero]

theorem cut_eq_neg_one {z : ℝ} (h : z ≤ -(3 / 4)) : cut z = -1 := by
  rw [cut, smoothTransition.zero_of_nonpos (by linarith),
    smoothTransition.one_of_one_le (by linarith), zero_sub]

theorem abs_cut_le (z : ℝ) : |cut z| ≤ 1 := by
  have := smoothTransition.nonneg (4 * z - 2)
  have := smoothTransition.le_one (4 * z - 2)
  have := smoothTransition.nonneg (-4 * z - 2)
  have := smoothTransition.le_one (-4 * z - 2)
  rw [cut, abs_le]
  constructor <;> linarith

theorem cut_nonpos {z : ℝ} (h : z ≤ 0) : cut z ≤ 0 := by
  rw [cut, smoothTransition.zero_of_nonpos (by linarith), zero_sub]
  linarith [smoothTransition.nonneg (-4 * z - 2)]

theorem cut_nonneg {z : ℝ} (h : 0 ≤ z) : 0 ≤ cut z := by
  rw [cut, smoothTransition.zero_of_nonpos (x := -4 * z - 2) (by linarith), sub_zero]
  exact smoothTransition.nonneg _

theorem turn_eq_zero {z : ℝ} (h : z ≤ 1 / 8) : turn z = 0 := by
  rw [turn, smoothTransition.zero_of_nonpos (by linarith), neg_zero]

theorem turn_eq_neg_one {z : ℝ} (h : 3 / 8 ≤ z) : turn z = -1 := by
  rw [turn, smoothTransition.one_of_one_le (by linarith)]

theorem turnSpeed_eq_zero {z : ℝ} (h : z < 1 / 8 ∨ 3 / 8 < z) : turnSpeed z = 0 := by
  rw [turnSpeed]
  refine mul_eq_zero_of_left ?_ _
  rcases h with h | h
  · have he : turn =ᶠ[𝓝 z] fun _ => 0 :=
      eventually_of_mem (Iio_mem_nhds h) fun y hy => turn_eq_zero (le_of_lt hy)
    rw [he.deriv_eq, deriv_const]
  · have he : turn =ᶠ[𝓝 z] fun _ => (-1 : ℝ) :=
      eventually_of_mem (Ioi_mem_nhds h) fun y hy => turn_eq_neg_one (le_of_lt hy)
    rw [he.deriv_eq, deriv_const]

theorem contDiff_turnSpeed : ContDiff ℝ ∞ turnSpeed := by
  refine contDiff_iff_contDiffAt.2 fun z => ?_
  by_cases hz : |z| < 1
  · have h := abs_lt.1 hz
    exact ((contDiff_infty_iff_deriv.1 contDiff_turn).2.contDiffAt).mul
      ((contDiffAt_sqrt (show 1 - z ^ 2 ≠ 0 by nlinarith)).comp z
        (contDiff_const.sub (contDiff_id.pow 2)).contDiffAt)
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    rcases le_abs.1 (not_lt.1 hz) with h | h
    · exact eventually_of_mem (Ioi_mem_nhds (show 3 / 8 < z by linarith)) fun y hy =>
        turnSpeed_eq_zero (Or.inr hy)
    · exact eventually_of_mem (Iio_mem_nhds (show z < 1 / 8 by linarith)) fun y hy =>
        turnSpeed_eq_zero (Or.inl hy)

theorem cut_mul_turnSpeed (z : ℝ) : cut z * turnSpeed z = 0 := by
  by_cases h : |z| ≤ 1 / 2
  · rw [cut_eq_zero h, zero_mul]
  · rw [turnSpeed_eq_zero, mul_zero]
    rcases lt_abs.1 (not_le.1 h) with h | h
    · exact Or.inr (by linarith)
    · exact Or.inl (by linarith)

/-! ### The field -/

/-- The speed on the circle. -/
def angleSpeed (v : E3 × ℂ) : ℝ := cut (v.1 2) * v.2.im + turnSpeed (v.1 2) * v.1 1

/-- The part along the sphere. -/
def climb (x : E3) : E3 := EuclideanSpace.single 2 (1 : ℝ) - x 2 • x

/-- The coefficients in half the descended constant fields. -/
def coeff (v : E3 × ℂ) : E3 := climb v.1 + angleSpeed v • v.1

/-- The field. -/
def field (p : Space) : TangentSpace (𝓡 3) p :=
  ∑ j, (2 * coeff (incl p) j) • SphereCircleModel.frame j p

theorem contDiff_angleSpeed : ContDiff ℝ ∞ angleSpeed := by
  have hz : ∀ i, ContDiff ℝ ∞ fun v : E3 × ℂ => v.1 i := fun i =>
    (EuclideanSpace.proj i : E3 →L[ℝ] ℝ).contDiff.comp contDiff_fst
  exact ((contDiff_cut.comp (hz 2)).mul (Complex.imCLM.contDiff.comp contDiff_snd)).add
    ((contDiff_turnSpeed.comp (hz 2)).mul (hz 1))

theorem contDiff_coeff : ContDiff ℝ ∞ coeff := by
  have hz : ∀ i, ContDiff ℝ ∞ fun v : E3 × ℂ => v.1 i := fun i =>
    (EuclideanSpace.proj i : E3 →L[ℝ] ℝ).contDiff.comp contDiff_fst
  exact (contDiff_const.sub ((hz 2).smul contDiff_fst)).add
    (contDiff_angleSpeed.smul contDiff_fst)

/-- The field is smooth. -/
theorem contMDiff_field :
    ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun p => (⟨p, field p⟩ : TangentBundle (𝓡 3) Space)) :=
  ContMDiff.sum_section fun j _ =>
    ((contDiff_const.mul ((EuclideanSpace.proj j : E3 →L[ℝ] ℝ).contDiff.comp contDiff_coeff)
      ).contMDiff.comp contMDiff_incl).smul_section (SphereCircleModel.contMDiff_frame j)

/-- The velocity of a descended constant field in `ℝ³ × ℂ`. -/
theorem mfderiv_incl_frame (j : Fin 3) (p : Space) :
    (show E3 × ℂ from mfderiv (𝓡 3) 𝓘(ℝ, E3 × ℂ) incl p (SphereCircleModel.frame j p)) =
      ((1 / 2 : ℝ) • (EuclideanSpace.single j (1 : ℝ) - (incl p).1 j • (incl p).1),
        (((incl p).1 j / 2 : ℝ) : ℂ) * Complex.I * (incl p).2) := by
  set x : E3 := (incl p).1
  have hf : MDifferentiableAt ((𝓡 3).prod 𝓘(ℝ)) (𝓡 3) (SphereCircleModel.flow j) (p, (0 : ℝ)) :=
    (SphereCircleModel.contMDiff_flow j _).mdifferentiableAt (by simp)
  have hγ : HasMFDerivAt 𝓘(ℝ) ((𝓡 3).prod 𝓘(ℝ)) (fun s : ℝ => (p, s)) (0 : ℝ)
      ((0 : ℝ →L[ℝ] E3).prod (ContinuousLinearMap.id ℝ ℝ)) :=
    (hasMFDerivAt_const p (0 : ℝ)).prodMk (hasMFDerivAt_id (0 : ℝ))
  have hi : HasMFDerivAt (𝓡 3) 𝓘(ℝ, E3 × ℂ) incl (SphereCircleModel.flow j (p, (0 : ℝ)))
      (mfderiv (𝓡 3) 𝓘(ℝ, E3 × ℂ) incl p) := by
    rw [SphereCircleModel.flow_zero]
    exact (contMDiff_incl.mdifferentiableAt (by simp)).hasMFDerivAt
  have hc := (hi.comp (0 : ℝ) (hf.hasMFDerivAt.comp (0 : ℝ) hγ))
  -- the curve in space
  have hm : HasDerivAt (fun s : ℝ => SphereCircleModel.moved j (p, s))
      ((1 / 2 : ℝ) • EuclideanSpace.single j (1 : ℝ)) 0 := by
    have := (((Real.hasDerivAt_sin 0).div_const 2).smul_const
      (EuclideanSpace.single j (1 : ℝ))).const_add (p.1 : E3)
    simpa [SphereCircleModel.moved] using this
  have hx : ‖x‖ = 1 := mem_sphere_zero_iff_norm.1 p.1.2
  have hm0 : SphereCircleModel.moved j (p, (0 : ℝ)) = x := by
    simp [SphereCircleModel.moved, x, incl]
  have hn : HasDerivAt (fun s : ℝ => ‖SphereCircleModel.moved j (p, s)‖) (x j / 2) 0 := by
    have h := hm.norm_sq.sqrt (by simp [hm0, hx])
    simp only [sqrt_sq (norm_nonneg _)] at h
    refine h.congr_deriv ?_
    rw [hm0, hx, inner_smul_right, EuclideanSpace.inner_single_right]
    simp
  have h1 : HasDerivAt (fun s : ℝ => ‖SphereCircleModel.moved j (p, s)‖⁻¹ •
      SphereCircleModel.moved j (p, s))
      ((1 / 2 : ℝ) • (EuclideanSpace.single j (1 : ℝ) - x j • x)) 0 := by
    refine ((hn.inv (by simp [hm0, hx])).smul hm).congr_deriv ?_
    rw [hm0, hx, smul_sub, smul_smul]
    simp only [Pi.inv_apply, hm0, hx, inv_one, one_pow, div_one]
    module
  have h2 : HasDerivAt (fun s : ℝ => (p.2 : ℂ) *
      Complex.exp ((Real.log ‖SphereCircleModel.moved j (p, s)‖ : ℂ) * Complex.I))
      (((x j / 2 : ℝ) : ℂ) * Complex.I * (p.2 : ℂ)) 0 := by
    refine (((hn.log (by simp [hm0, hx])).ofReal_comp.mul_const Complex.I).cexp.const_mul
      (p.2 : ℂ)).congr_deriv ?_
    simp [hm0, hx]
    ring
  have he : incl ∘ (SphereCircleModel.flow j ∘ fun s : ℝ => (p, s)) = fun s : ℝ =>
      (‖SphereCircleModel.moved j (p, s)‖⁻¹ • SphereCircleModel.moved j (p, s),
        (p.2 : ℂ) *
          Complex.exp ((Real.log ‖SphereCircleModel.moved j (p, s)‖ : ℂ) * Complex.I)) := by
    funext s
    simp [incl, SphereCircleModel.flow, Circle.coe_exp]
  rw [he] at hc
  have := congrArg (fun A => A (1 : ℝ))
    (hasMFDerivAt_unique hc (h1.hasFDerivAt.prodMk h2.hasFDerivAt).hasMFDerivAt)
  exact this.trans (Prod.ext (one_smul ℝ _) (one_smul ℝ _))

/-- The velocity of the field in `ℝ³ × ℂ`. -/
def velocity (v : E3 × ℂ) : E3 × ℂ := (climb v.1, (angleSpeed v : ℂ) * Complex.I * v.2)

theorem inner_coeff (p : Space) :
    ∑ j, coeff (incl p) j * (incl p).1 j = angleSpeed (incl p) := by
  have h := sum_sq p
  simp [Fin.sum_univ_three, coeff, climb]
  linear_combination ((incl p).1 2 * -1 + angleSpeed (incl p)) * h

theorem mfderiv_incl_field (p : Space) :
    (show E3 × ℂ from mfderiv (𝓡 3) 𝓘(ℝ, E3 × ℂ) incl p (field p)) = velocity (incl p) := by
  let L : TangentSpace (𝓡 3) p →L[ℝ] E3 × ℂ := mfderiv (𝓡 3) 𝓘(ℝ, E3 × ℂ) incl p
  show L (∑ j, (2 * coeff (incl p) j) • SphereCircleModel.frame j p) = _
  have hL : ∀ j, L (SphereCircleModel.frame j p) = _ := fun j => mfderiv_incl_frame j p
  have h := inner_coeff p
  rw [map_sum]
  simp only [Fin.sum_univ_three] at h ⊢
  erw [map_smul, map_smul, map_smul, hL, hL, hL]
  refine Prod.ext ?_ ?_
  · ext i
    fin_cases i <;> simp [velocity, coeff, climb] at h ⊢
    · linear_combination (-((incl p).1 0)) * h
    · linear_combination (-((incl p).1 1)) * h
    · linear_combination (-((incl p).1 2)) * h
  · simp only [velocity, Prod.snd_add, Prod.smul_snd, Complex.real_smul]
    rw [← h]
    push_cast
    ring

/-- The field vanishes at the four points over the poles and `±1` only. -/
theorem field_eq_zero_iff (p : Space) :
    field p = 0 ↔ (incl p).1 2 ^ 2 = 1 ∧ (incl p).2.im = 0 := by
  have hs := sum_sq p
  have hc : field p = 0 ↔ coeff (incl p) = 0 := by
    constructor
    · intro h
      have := Fintype.linearIndependent_iff.1 (SphereCircleModel.linearIndependent_frame p) _ h
      ext j
      simpa using this j
    · intro h
      simp [field, h]
  rw [hc]
  constructor
  · intro h
    have hA : angleSpeed (incl p) = 0 := by
      rw [← inner_coeff, h]
      simp
    have h2 : (incl p).1 2 ^ 2 = 1 := by
      have := congrArg (fun v : E3 => v 2) h
      simp [coeff, climb, hA] at this
      linarith
    refine ⟨h2, ?_⟩
    have hz : turnSpeed ((incl p).1 2) = 0 := turnSpeed_eq_zero (by
      rcases sq_eq_one_iff.1 h2 with h | h <;> rw [h] <;> norm_num)
    rw [angleSpeed, hz, zero_mul, add_zero] at hA
    rcases sq_eq_one_iff.1 h2 with h | h <;> rw [h] at hA
    · rwa [cut_eq_one (by norm_num), one_mul] at hA
    · rwa [cut_eq_neg_one (by norm_num), neg_one_mul, neg_eq_zero] at hA
  · rintro ⟨h2, hi⟩
    have h0 : (incl p).1 0 = 0 := by nlinarith
    have h1 : (incl p).1 1 = 0 := by nlinarith
    have hA : angleSpeed (incl p) = 0 := by simp [angleSpeed, hi, h1]
    ext i
    fin_cases i <;> simp [coeff, climb, hA, h0, h1]
    nlinarith

/-! ### The function -/

/-- A bound of the derivative of the cutoff. -/
theorem exists_bound : ∃ K, ∀ z ∈ Icc (-1 : ℝ) 1, ‖deriv cut z‖ ≤ K :=
  isCompact_Icc.exists_bound_of_continuousOn
    (contDiff_cut.continuous_deriv (by simp)).continuousOn

/-- The weight of the cosine. -/
def weight : ℝ := (2 * (|exists_bound.choose| + 1))⁻¹

theorem weight_pos : 0 < weight := by unfold weight; positivity

theorem weight_le : weight ≤ 1 / 2 := by
  rw [weight, one_div]
  exact inv_anti₀ two_pos (by linarith [abs_nonneg exists_bound.choose])

/-- The function increasing along the field. -/
def heightFun (v : E3 × ℂ) : ℝ := v.1 2 - weight * (cut (v.1 2) * v.2.re)

/-- The function on the product. -/
def height (p : Space) : ℝ := heightFun (incl p)

theorem contDiff_heightFun : ContDiff ℝ ∞ heightFun :=
  ((EuclideanSpace.proj (2 : Fin 3) : E3 →L[ℝ] ℝ).contDiff.comp contDiff_fst).sub
    (contDiff_const.mul ((contDiff_cut.comp
      ((EuclideanSpace.proj (2 : Fin 3) : E3 →L[ℝ] ℝ).contDiff.comp contDiff_fst)).mul
        (Complex.reCLM.contDiff.comp contDiff_snd)))

theorem contMDiff_height : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ height :=
  contDiff_heightFun.contMDiff.comp contMDiff_incl

/-- Along the field the function increases away from its zeros. -/
theorem height_increases (p : Space) (hp : field p ≠ 0) :
    0 < (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) height p (field p)) := by
  rw [show height = heightFun ∘ incl from rfl,
    ((contDiff_heightFun.differentiable (by simp) _).hasFDerivAt.hasMFDerivAt.comp p
      (contMDiff_incl.mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv]
  show 0 < fderiv ℝ heightFun (incl p)
    (show E3 × ℂ from mfderiv (𝓡 3) 𝓘(ℝ, E3 × ℂ) incl p (field p))
  rw [mfderiv_incl_field]
  have hz : HasFDerivAt (fun v : E3 × ℂ => v.1 2)
      ((EuclideanSpace.proj (2 : Fin 3) : E3 →L[ℝ] ℝ).comp (ContinuousLinearMap.fst ℝ E3 ℂ))
      (incl p) := ((EuclideanSpace.proj (2 : Fin 3) : E3 →L[ℝ] ℝ).comp
        (ContinuousLinearMap.fst ℝ E3 ℂ)).hasFDerivAt
  have hr : HasFDerivAt (fun v : E3 × ℂ => v.2.re)
      (Complex.reCLM.comp (ContinuousLinearMap.snd ℝ E3 ℂ)) (incl p) :=
    (Complex.reCLM.comp (ContinuousLinearMap.snd ℝ E3 ℂ)).hasFDerivAt
  have hd := hz.sub ((((contDiff_cut.differentiable (by simp) _).hasDerivAt.comp_hasFDerivAt
    (incl p) hz).mul hr).const_mul weight)
  have hd' : HasFDerivAt heightFun _ (incl p) := hd
  rw [hd'.fderiv]
  set x := (incl p).1 with hx
  set c := (incl p).2 with hc
  have hs := sum_sq p
  have hcs := sum_sq_circle p
  rw [← hx] at hs
  rw [← hc] at hcs
  have hmul : cut (x 2) * angleSpeed (incl p) = cut (x 2) ^ 2 * c.im := by
    rw [angleSpeed, ← hx, ← hc]
    linear_combination x 1 * cut_mul_turnSpeed (x 2)
  simp only [velocity, climb, ← hx, ← hc, sub_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    smul_apply, add_apply, Function.comp_apply, Complex.reCLM_apply, PiLp.proj_apply,
    smul_eq_mul]
  simp
  have hb : |deriv cut (x 2)| * weight ≤ 1 / 2 := by
    have := exists_bound.choose_spec (x 2) ⟨by nlinarith, by nlinarith⟩
    rw [norm_eq_abs] at this
    rw [weight, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    linarith [le_abs_self exists_bound.choose]
  have hre : |c.re| ≤ 1 := by
    rw [abs_le]; constructor <;> nlinarith
  have hE : |weight * deriv cut (x 2) * c.re| ≤ 1 / 2 := by
    rw [abs_mul, abs_mul, abs_of_pos weight_pos]
    nlinarith [abs_nonneg (deriv cut (x 2)), abs_nonneg c.re, weight_pos]
  rw [abs_le] at hE
  have hw := weight_pos
  rw [show cut (x 2) * (angleSpeed (incl p) * c.im) = cut (x 2) ^ 2 * c.im ^ 2 by
    rw [← mul_assoc, hmul]; ring]
  by_cases hlt : x 2 ^ 2 < 1
  · nlinarith [mul_pos (show 0 < 1 - x 2 ^ 2 by linarith)
      (show 0 < 1 - weight * deriv cut (x 2) * c.re by linarith),
      mul_nonneg hw.le (mul_nonneg (sq_nonneg (cut (x 2))) (sq_nonneg c.im))]
  · have h2 : x 2 ^ 2 = 1 := by nlinarith
    have him : c.im ≠ 0 := fun h => hp ((field_eq_zero_iff p).2 ⟨h2, h⟩)
    have hcut : cut (x 2) ^ 2 = 1 := by
      rcases sq_eq_one_iff.1 h2 with h | h <;> rw [h]
      · rw [cut_eq_one (by norm_num)]; norm_num
      · rw [cut_eq_neg_one (by norm_num)]; norm_num
    nlinarith [mul_pos hw (show 0 < c.im ^ 2 by positivity)]

/-- The function vanishes on the torus and has the sign of the height off it. -/
theorem height_sign (p : Space) :
    ((incl p).1 2 = 0 → height p = 0) ∧ ((incl p).1 2 < 0 → height p < 0) ∧
      (0 < (incl p).1 2 → 0 < height p) := by
  have hre : |(incl p).2.re| ≤ 1 := by
    rw [abs_le]; constructor <;> nlinarith [sum_sq_circle p]
  have hsmall : |weight * (cut ((incl p).1 2) * (incl p).2.re)| ≤ 1 / 2 := by
    rw [abs_mul, abs_mul, abs_of_pos weight_pos]
    nlinarith [mul_le_mul (abs_cut_le ((incl p).1 2)) hre (abs_nonneg _) zero_le_one, weight_pos,
      weight_le, mul_nonneg (abs_nonneg (cut ((incl p).1 2))) (abs_nonneg (incl p).2.re)]
  rw [abs_le] at hsmall
  unfold height heightFun
  by_cases h : |(incl p).1 2| ≤ 1 / 2
  · simp [cut_eq_zero h]
  · rcases lt_abs.1 (not_le.1 h) with h | h
    · exact ⟨fun e => by linarith, fun e => by linarith, fun _ => by linarith⟩
    · exact ⟨fun e => by linarith, fun _ => by linarith, fun e => by linarith⟩

end FurtherTheory.FingerGradient

end
