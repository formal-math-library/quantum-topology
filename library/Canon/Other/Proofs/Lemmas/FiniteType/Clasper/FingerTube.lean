import Canon.Other.Proofs.Lemmas.Analysis.SmoothTransition
import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.Oval
import Canon.Other.Proofs.Lemmas.FiniteType.ClasperClasp.Placement
import Canon.Other.Proofs.Lemmas.Manifold.InverseFunction
import Canon.Other.Proofs.Lemmas.Manifold.LocalDiffeomorph
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FramedExistence
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# A fibration of the plane about an oval, for reading off fingers

The left oval is run through by the unit circle. A point of the circle gets a direction in the
plane, horizontal near the right end of the oval, so that the fibre there lies in the vertical
plane of the right oval and the height of a curve read in these coordinates is easy to follow.

## Main results

* `Canon.Clasper.hasDerivAt_ovalHeight`, `Canon.Clasper.re_mul_ovalSpeed`
* `Canon.Clasper.isLocalDiffeomorphAt_fingerMap`, `Canon.Clasper.fingerMap_injOn`
-/

noncomputable section

open Complex Set Topology Filter
open scoped Manifold ContDiff

attribute [local instance] finrank_real_complex_fact'

namespace Canon.Clasper

open UnknotTube (V)

/-! ### The slope of the profile -/

theorem differentiable_hairpinProfile : Differentiable ℝ hairpinProfile := by
  have h : ContDiff ℝ ∞ fun a : ℝ => Real.smoothTransition (2 * a + 2) :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).add contDiff_const)
  exact (((contDiff_const.sub h).mul (contDiff_id.add contDiff_const)).add h).differentiable
    (by simp)

/-- The profile rises up to `-1/2` and is constant beyond. -/
theorem deriv_profile (a : ℝ) :
    0 ≤ deriv hairpinProfile a ∧ (a < -1 / 2 → 0 < deriv hairpinProfile a) ∧
      (-1 / 2 < a → deriv hairpinProfile a = 0) := by
  have hflat : -1 / 2 < a → deriv hairpinProfile a = 0 := fun h => by
    have : hairpinProfile =ᶠ[𝓝 a] fun _ => (1 : ℝ) := by
      filter_upwards [lt_mem_nhds h] with b hb using profile_eq_one hb.le
    rw [this.deriv_eq, deriv_const]
  have hd : deriv hairpinProfile a = 1 - Real.smoothTransition (2 * a + 2) -
      2 * deriv Real.smoothTransition (2 * a + 2) * (a + 1 / 2) := by
    have hs : HasDerivAt (fun b : ℝ => Real.smoothTransition (2 * b + 2))
        (deriv Real.smoothTransition (2 * a + 2) * 2) a := by
      simpa [Function.comp_def] using
        (((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp)
          (2 * a + 2)).hasDerivAt).comp a (((hasDerivAt_id a).const_mul 2).add_const 2)
    rw [show hairpinProfile = fun b => (1 - Real.smoothTransition (2 * b + 2)) * (b + 3 / 2) +
      Real.smoothTransition (2 * b + 2) from funext fun _ => rfl]
    exact ((((hs.const_sub 1).mul ((hasDerivAt_id a).add_const (3 / 2 : ℝ))).add hs).congr_deriv
      (by simp only [id]; ring)).deriv
  have hpos : a < -1 / 2 → 0 < deriv hairpinProfile a := fun h => by
    have := Real.smoothTransition.lt_one_of_lt_one (x := 2 * a + 2) (by linarith)
    have := Real.smoothTransition.monotone.deriv_nonneg (x := 2 * a + 2)
    rw [hd]
    nlinarith
  refine ⟨?_, hpos, hflat⟩
  rcases lt_trichotomy a (-1 / 2) with h | rfl | h
  · exact (hpos h).le
  · rw [hd]
    norm_num [Real.smoothTransition.one]
  · exact (hflat h).ge

/-- The profile is strictly increasing up to `-1/2`. -/
theorem strictMonoOn_hairpinProfile : StrictMonoOn hairpinProfile (Iic (-1 / 2 : ℝ)) :=
  strictMonoOn_of_deriv_pos (convex_Iic _) differentiable_hairpinProfile.continuous.continuousOn
    fun a ha => (deriv_profile a).2.1 (by rwa [interior_Iic] at ha)

/-! ### The oval as a curve -/

/-- The height of the left oval over a point of the unit circle. -/
def ovalHeight (z : ℂ) : ℝ := √(ovalFactor (5 + 13 / 2 * z.re)) * (13 / 2 * z.im)

/-- The derivative of the height along the angle. -/
def ovalSpeed (z : ℂ) : ℝ :=
  (if z.re ≤ 0 then -deriv hairpinProfile (5 + 13 / 2 * z.re)
    else deriv hairpinProfile (5 - 13 / 2 * z.re)) / (2 * √(ovalFactor (5 + 13 / 2 * z.re)))

theorem contDiff_ovalHeight : ContDiff ℝ ∞ ovalHeight :=
  (contDiff_sqrt_ovalFactor.comp
    (contDiff_const.add (contDiff_const.mul reCLM.contDiff))).mul
      (contDiff_const.mul imCLM.contDiff)

/-- Differentiating the equation of the oval. -/
theorem deriv_ovalFactor_mul {a : ℝ} (h : a < 6) :
    deriv ovalFactor a * (169 / 4 - (a - 5) ^ 2) - 2 * (a - 5) * ovalFactor a =
      deriv hairpinProfile a := by
  have hf : DifferentiableAt ℝ ovalFactor a :=
    ((contDiff_profileQuot.mul (contDiff_profileQuot.comp (contDiff_const.sub contDiff_id)))
      |>.differentiable (by simp)) a
  have h' : HasDerivAt (fun b => ovalFactor b * (169 / 4 - (b - 5) ^ 2))
      (deriv ovalFactor a * (169 / 4 - (a - 5) ^ 2) + ovalFactor a * -(2 * (a - 5))) a :=
    (hf.hasDerivAt.mul ((((hasDerivAt_id a).sub_const 5).pow 2).const_sub (169 / 4))).congr_deriv
      (by simp [id])
  have e : hairpinProfile =ᶠ[𝓝 a] fun b => ovalFactor b * (169 / 4 - (b - 5) ^ 2) := by
    filter_upwards [gt_mem_nhds h] with b hb using (ovalFactor_mul hb.le).symm
  rw [e.deriv_eq, h'.deriv]
  ring

/-- Along a curve in the unit circle of angular velocity `ν` the height changes at the rate
`ν` times the speed. -/
theorem hasDerivAt_ovalHeight {z : ℝ → ℂ} {ν t : ℝ} (hz : HasDerivAt z (ν • (I * z t)) t)
    (h1 : normSq (z t) = 1) :
    HasDerivAt (fun s => ovalHeight (z s)) (ν * ovalSpeed (z t)) t := by
  have hre : HasDerivAt (fun s => (z s).re) (ν * -(z t).im) t := by
    simpa [Function.comp_def] using reCLM.hasFDerivAt.comp_hasDerivAt t hz
  have him : HasDerivAt (fun s => (z s).im) (ν * (z t).re) t := by
    simpa [Function.comp_def] using imCLM.hasFDerivAt.comp_hasDerivAt t hz
  set a := 5 + 13 / 2 * (z t).re with ha
  have hf : DifferentiableAt ℝ ovalFactor a :=
    ((contDiff_profileQuot.mul (contDiff_profileQuot.comp (contDiff_const.sub contDiff_id)))
      |>.differentiable (by simp)) a
  have hs : HasDerivAt (fun s => √(ovalFactor (5 + 13 / 2 * (z s).re)))
      (deriv ovalFactor a * (13 / 2 * (ν * -(z t).im)) / (2 * √(ovalFactor a))) t :=
    ((HasDerivAt.comp t (h₂ := ovalFactor) (h := fun s => 5 + 13 / 2 * (z s).re) hf.hasDerivAt
      ((hre.const_mul (13 / 2 : ℝ)).const_add 5))).sqrt (ovalFactor_pos a).ne'
  refine (hs.mul (him.const_mul (13 / 2 : ℝ))).congr_deriv ?_
  have hr := (Real.sqrt_pos.2 (ovalFactor_pos a)).ne'
  have hsq := Real.sq_sqrt (ovalFactor_pos a).le
  rw [normSq_apply] at h1
  simp only [ovalSpeed, ← ha]
  split_ifs with hc
  · rw [← deriv_ovalFactor_mul (a := a) (by rw [ha]; linarith)]
    field_simp
    rw [hsq, ha]
    linear_combination -(676 : ℝ) * deriv ovalFactor (5 + 13 / 2 * (z t).re) * ν * h1
  · have e : deriv ovalFactor a = -deriv ovalFactor (5 - 13 / 2 * (z t).re) := by
      have : ovalFactor = fun b => ovalFactor (10 - b) := funext fun b => (ovalFactor_symm b).symm
      conv_lhs => rw [this, deriv_comp_const_sub]
      rw [ha]; ring_nf
    have e' : ovalFactor (5 - 13 / 2 * (z t).re) = ovalFactor a := by
      rw [← ovalFactor_symm a, ha]; ring_nf
    rw [← deriv_ovalFactor_mul (a := 5 - 13 / 2 * (z t).re) (by linarith), e', e]
    generalize deriv ovalFactor (5 - 13 / 2 * (z t).re) = d
    field_simp
    rw [hsq]
    linear_combination (676 : ℝ) * d * ν * h1

/-- The height runs one way on the right half of the oval and the other way on the left half,
and is constant in the middle. -/
theorem re_mul_ovalSpeed (z : ℂ) :
    0 ≤ z.re * ovalSpeed z ∧ (11 / 13 < |z.re| → 0 < z.re * ovalSpeed z) ∧
      (|z.re| < 11 / 13 → ovalSpeed z = 0) := by
  have hr := Real.sqrt_pos.2 (ovalFactor_pos (5 + 13 / 2 * z.re))
  unfold ovalSpeed
  split_ifs with h
  · obtain ⟨h0, hp, hz⟩ := deriv_profile (5 + 13 / 2 * z.re)
    refine ⟨?_, fun hc => ?_, fun hc => ?_⟩
    · rw [neg_div, mul_neg, ← neg_mul]
      exact mul_nonneg (by linarith) (by positivity)
    · rw [abs_of_nonpos h] at hc
      rw [neg_div, mul_neg, ← neg_mul]
      exact mul_pos (by linarith) (div_pos (hp (by linarith)) (by positivity))
    · rw [abs_of_nonpos h] at hc
      rw [hz (by linarith), neg_zero, zero_div]
  · push Not at h
    obtain ⟨h0, hp, hz⟩ := deriv_profile (5 - 13 / 2 * z.re)
    refine ⟨mul_nonneg h.le (by positivity), fun hc => ?_, fun hc => ?_⟩
    · rw [abs_of_pos h] at hc
      exact mul_pos h (div_pos (hp (by linarith)) (by positivity))
    · rw [abs_of_pos h] at hc
      rw [hz (by linarith), zero_div]

/-- The square of the height is the profile. -/
theorem ovalHeight_sq {z : ℂ} (h1 : normSq z = 1) :
    ovalHeight z ^ 2 = hairpinProfile (5 - 13 / 2 * |z.re|) := by
  have hsym : ovalFactor (5 - 13 / 2 * |z.re|) = ovalFactor (5 + 13 / 2 * z.re) := by
    rcases abs_choice z.re with h | h <;> rw [h]
    · rw [← ovalFactor_symm]; ring_nf
    · ring_nf
  rw [normSq_apply] at h1
  rw [← ovalFactor_mul (a := 5 - 13 / 2 * |z.re|) (by linarith [abs_nonneg z.re]), hsym,
    ovalHeight, mul_pow, Real.sq_sqrt (ovalFactor_pos _).le]
  have := sq_abs z.re
  linear_combination (ovalFactor (5 + 13 / 2 * z.re)) * ((169 / 4 : ℝ) * h1 + (169 / 4 : ℝ) * this)

/-- The height has the sign of the imaginary part. -/
theorem ovalHeight_sign (z : ℂ) :
    0 ≤ z.im * ovalHeight z ∧ (ovalHeight z = 0 ↔ z.im = 0) := by
  have hr := Real.sqrt_pos.2 (ovalFactor_pos (5 + 13 / 2 * z.re))
  refine ⟨?_, by simp [ovalHeight, hr.ne']⟩
  rw [ovalHeight]
  nlinarith [mul_nonneg hr.le (mul_self_nonneg z.im)]

/-! ### The map of the product onto space -/

/-- The direction out of the oval: its height fades out near the right end. -/
def fingerBlend (z : ℂ) : ℝ := (1 - Real.smoothTransition (20 * z.re - 18)) * z.im

/-- A point of the circle and a point of the plane: the first gives the point of the left oval,
the real part of the second moves it out in the plane and the imaginary part lifts it. -/
def fingerMap (p : Circle × ℂ) : V :=
  !₂[-5 + (13 / 2 + p.2.re) * (p.1 : ℂ).re, ovalHeight p.1 + p.2.re * fingerBlend p.1, p.2.im]

theorem contDiff_fingerBlend : ContDiff ℝ ∞ fingerBlend :=
  (contDiff_const.sub (Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul reCLM.contDiff).sub contDiff_const))).mul imCLM.contDiff

theorem fingerMap_one (v : ℂ) : fingerMap (1, v) = !₂[3 / 2 + v.re, 0, v.im] := by
  ext i
  fin_cases i <;> simp [fingerMap, ovalHeight, fingerBlend]
  ring

/-- The circle runs through the left oval. -/
theorem range_fingerMap_zero :
    range (fun z : Circle => fingerMap (z, 0)) = ClaspModel.leftOval := by
  ext x
  rw [ClaspModel.mem_leftOval]
  constructor
  · rintro ⟨z, rfl⟩
    have hz := Circle.normSq_coe z
    rw [normSq_apply] at hz
    refine ⟨by simp [fingerMap], ?_⟩
    simp only [fingerMap, ovalHeight, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      zero_re, add_zero, zero_mul]
    rw [show -5 + 13 / 2 * (z : ℂ).re + 10 = 5 + 13 / 2 * (z : ℂ).re by ring, mul_pow,
      Real.sq_sqrt (ovalFactor_pos _).le, mul_div_cancel_left₀ _ (ovalFactor_pos _).ne']
    linear_combination (169 / 4 : ℝ) * hz
  · rintro ⟨h2, h⟩
    have hf := ovalFactor_pos (x 0 + 10)
    have hr := Real.sqrt_pos.2 hf
    set w : ℂ := ⟨2 / 13 * (x 0 + 5), 2 / 13 * x 1 / √(ovalFactor (x 0 + 10))⟩ with hw
    have hw1 : ‖w‖ = 1 := by
      rw [Complex.norm_def, Real.sqrt_eq_one, hw, normSq_mk]
      have : x 1 ^ 2 / ovalFactor (x 0 + 10) = (x 1 / √(ovalFactor (x 0 + 10))) ^ 2 := by
        rw [div_pow, Real.sq_sqrt hf.le]
      rw [this] at h
      linear_combination (4 / 169 : ℝ) * h
    refine ⟨⟨w, mem_sphere_zero_iff_norm.2 hw1⟩, ?_⟩
    ext i
    fin_cases i <;>
      simp [fingerMap, ovalHeight, hw, show 5 + 13 / 2 * (2 / 13 * (x 0 + 5)) = x 0 + 10 by ring,
        h2]
    · ring
    · field_simp

theorem continuous_fingerMap : Continuous fingerMap := by
  have := contDiff_ovalHeight.continuous
  have := contDiff_fingerBlend.continuous
  unfold fingerMap
  fun_prop

/-- The determinant that makes the map a local diffeomorphism. -/
theorem fingerDet_neg {z : ℂ} (h1 : normSq z = 1) :
    -(13 / 2) * z.im * fingerBlend z - z.re * ovalSpeed z < 0 := by
  obtain ⟨h0, hp, -⟩ := re_mul_ovalSpeed z
  have hb := Real.smoothTransition.le_one (20 * z.re - 18)
  have hnn : 0 ≤ z.im * fingerBlend z := by
    unfold fingerBlend
    nlinarith [mul_nonneg (sub_nonneg.2 hb) (mul_self_nonneg z.im)]
  by_cases hc : 11 / 13 < |z.re|
  · linarith [hp hc]
  · push Not at hc
    rw [normSq_apply] at h1
    have hlt := Real.smoothTransition.lt_one_of_lt_one (x := 20 * z.re - 18)
      (by linarith [le_abs_self z.re])
    have hi : 0 < z.im * z.im := by nlinarith [sq_abs z.re, abs_nonneg z.re]
    have : 0 < z.im * fingerBlend z := by
      unfold fingerBlend
      nlinarith [mul_pos (sub_pos.2 hlt) hi]
    linarith

/-- The map is a local diffeomorphism along the core and in the fibre at one. -/
theorem isLocalDiffeomorphAt_fingerMap {p : Circle × ℂ}
    (h : p.2.re = 0 ∨ p.1 = 1) :
    IsLocalDiffeomorphAt ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ fingerMap p := by
  obtain ⟨θ, hθ⟩ := Circle.exp_surjective p.1
  set u : V := !₂[θ, p.2.re, p.2.im]
  have hu : solidTorusCoord u = p := Prod.ext (by simpa [solidTorusCoord, u] using hθ)
    (by simp [solidTorusCoord, u, Complex.eta])
  set z : V → ℂ := fun v => (Circle.exp (v 0) : ℂ) with hzdef
  have hz : ContDiff ℝ ∞ z := by
    simp only [hzdef, Circle.coe_exp]
    exact Complex.contDiff_exp.comp
      ((ofRealCLM.contDiff.comp (UnknotTube.contDiff_coord 0)).mul contDiff_const)
  have hL : ContDiff ℝ ∞ (fingerMap ∘ solidTorusCoord) := by
    rw [contDiff_euclidean]
    intro i
    fin_cases i <;> simp [fingerMap, solidTorusCoord, -Circle.coe_exp]
    · exact contDiff_const.add ((contDiff_const.add (UnknotTube.contDiff_coord 1)).mul
        (reCLM.contDiff.comp hz))
    · exact (contDiff_ovalHeight.comp hz).add
        ((UnknotTube.contDiff_coord 1).mul (contDiff_fingerBlend.comp hz))
    · exact UnknotTube.contDiff_coord 2
  refine hu ▸ (TubeGluing.isLocalDiffeomorph_solidTorusCoord u).of_comp_right ?_
  refine isLocalDiffeomorphAt_of_bijective_mfderiv isOpen_univ hL.contMDiff.contMDiffOn
    (mem_univ u) ?_
  rw [mfderiv_eq_fderiv]
  set w : ℂ := (Circle.exp θ : ℂ) with hwdef
  have hpw : (p.1 : ℂ) = w := by rw [hwdef, hθ]
  have hw1 : normSq w = 1 := Circle.normSq_coe _
  have hc : ∀ i : Fin 3, HasFDerivAt (fun v : V => v i) (UnknotTube.coord i) u :=
    fun i => (UnknotTube.coord i).hasFDerivAt
  have hexp : HasDerivAt (fun s : ℝ => (Circle.exp s : ℂ)) ((1 : ℝ) • (I * w)) θ := by
    simp only [Circle.coe_exp, hwdef]
    refine ((ofRealCLM.hasDerivAt (x := θ)).mul_const I).cexp.congr_deriv ?_
    simp [mul_comm]
  have hH := hasDerivAt_ovalHeight hexp hw1
  have hre : HasDerivAt (fun s : ℝ => (Circle.exp s : ℂ).re) (-w.im) θ := by
    simpa [Function.comp_def] using reCLM.hasFDerivAt.comp_hasDerivAt θ hexp
  obtain ⟨b', hB, hb'⟩ : ∃ b', HasDerivAt (fun s : ℝ => fingerBlend (Circle.exp s : ℂ)) b' θ ∧
      (p.1 = 1 → b' = 0) := by
    have him : HasDerivAt (fun s : ℝ => (Circle.exp s : ℂ).im) w.re θ := by
      simpa [Function.comp_def] using imCLM.hasFDerivAt.comp_hasDerivAt θ hexp
    have hst : HasDerivAt (fun s : ℝ => Real.smoothTransition (20 * (Circle.exp s : ℂ).re - 18))
        (deriv Real.smoothTransition (20 * w.re - 18) * (20 * -w.im)) θ :=
      HasDerivAt.comp θ (h₂ := Real.smoothTransition)
        (h := fun s => 20 * (Circle.exp s : ℂ).re - 18)
        ((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp)
          (20 * w.re - 18)).hasDerivAt ((hre.const_mul 20).sub_const 18)
    refine ⟨_, (hst.const_sub 1).mul him, fun h1 => ?_⟩
    have : w = 1 := by rw [← hpw, h1, Circle.coe_one]
    simp [this, ← hwdef, show Real.smoothTransition (20 - 18) = 1 from
      Real.smoothTransition.one_of_one_le (by norm_num)]
  obtain ⟨L, hLd, hdet⟩ : ∃ L : V →L[ℝ] V, HasFDerivAt (fingerMap ∘ solidTorusCoord) L u ∧
      LinearMap.det L.toLinearMap ≠ 0 := by
    let r := p.2.re
    let M : V →L[ℝ] V := LinearMap.toContinuousLinearMap
      { toFun := fun v => !₂[(13 / 2 + r) * -w.im * v 0 + w.re * v 1,
          (ovalSpeed w + r * b') * v 0 + fingerBlend w * v 1, v 2]
        map_add' := fun v v' => by ext i; fin_cases i <;> simp <;> ring
        map_smul' := fun c v => by ext i; fin_cases i <;> simp <;> ring }
    refine ⟨M, ?_, ?_⟩
    · rw [← hasFDerivWithinAt_univ, hasFDerivWithinAt_piLp]
      intro i
      rw [hasFDerivWithinAt_univ]
      have hu0 : u 0 = θ := by simp [u]
      have hu1 : u 1 = r := by simp [u, r]
      have h0 := (hu0.symm ▸ hre).comp_hasFDerivAt u (hc 0)
      have h1 := (hu0.symm ▸ hH).comp_hasFDerivAt u (hc 0)
      have h2 := (hu0.symm ▸ hB).comp_hasFDerivAt u (hc 0)
      fin_cases i
      · refine ((((hc 1).const_add (13 / 2 : ℝ)).mul h0).const_add (-5)).congr_fderiv ?_
          |>.congr_of_eventuallyEq (.of_forall fun v => by simp
              [fingerMap, solidTorusCoord, -Circle.coe_exp])
        ext v
        simp [M, hu0, hu1, ← hwdef, -Circle.coe_exp]
        ring
      · refine (h1.add ((hc 1).mul h2)).congr_fderiv ?_
          |>.congr_of_eventuallyEq (.of_forall fun v => by simp
              [fingerMap, solidTorusCoord, -Circle.coe_exp])
        ext v
        simp [M, hu0, hu1, ← hwdef, -Circle.coe_exp]
        ring
      · refine (hc 2).congr_fderiv ?_
          |>.congr_of_eventuallyEq (.of_forall fun v => by simp
              [fingerMap, solidTorusCoord, -Circle.coe_exp])
        ext v
        simp [M]
    · rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis,
        Matrix.det_fin_three]
      simp [M, LinearMap.toMatrix_apply, r]
      rcases h with h | h
      · rw [h]
        intro e
        linarith [fingerDet_neg hw1]
      · have e1 : w = 1 := by rw [← hpw, h, Circle.coe_one]
        rw [hb' h, e1]
        have := (re_mul_ovalSpeed (1 : ℂ)).2.1 (by norm_num)
        simp at this ⊢
        linarith
  rw [hLd.fderiv]
  exact (LinearMap.equivOfDetNeZero L.toLinearMap hdet).bijective

/-- The map is injective on the core and the fibre at one right of the left end. -/
theorem fingerMap_injOn :
    InjOn fingerMap {p | p.2 = 0 ∨ (p.1 = 1 ∧ -4 ≤ p.2.re)} := by
  have key : ∀ (z : Circle) (v : ℂ), -4 ≤ v.re → fingerMap (z, 0) = fingerMap (1, v) →
      (z, (0 : ℂ)) = (1, v) := fun z v hv e => by
    rw [fingerMap_one] at e
    have h0 := congrArg (fun x : V => x 0) e
    have h1 := congrArg (fun x : V => x 1) e
    have h2 := congrArg (fun x : V => x 2) e
    simp [fingerMap] at h0 h1 h2
    have him := (ovalHeight_sign z).2.1 h1
    have hn := Circle.normSq_coe z
    rw [normSq_apply, him, mul_zero, add_zero] at hn
    rcases mul_self_eq_one_iff.1 hn with hr | hr
    · refine Prod.ext (Circle.ext (Complex.ext (by simp [hr]) (by simp [him])))
        (Complex.ext ?_ h2)
      rw [hr] at h0
      show (0 : ℝ) = v.re
      linarith
    · rw [hr] at h0
      linarith
  rintro ⟨z, v⟩ hp ⟨z', v'⟩ hq e
  rcases hp with (rfl : v = 0) | ⟨(rfl : z = 1), hv⟩ <;>
    rcases hq with (rfl : v' = 0) | ⟨(rfl : z' = 1), hv'⟩
  · have h0 := congrArg (fun x : V => x 0) e
    have h1 := congrArg (fun x : V => x 1) e
    simp [fingerMap] at h0 h1
    have hre : (z : ℂ).re = (z' : ℂ).re := by linarith
    refine Prod.ext (Circle.ext (Complex.ext hre ?_)) rfl
    simp only [ovalHeight, hre, mul_eq_mul_left_iff, (Real.sqrt_pos.2 (ovalFactor_pos _)).ne',
      or_false] at h1
    rcases h1 with h1 | h1 <;> linarith
  · exact key z v' hv' e
  · exact (key z' v hv e.symm).symm
  · rw [fingerMap_one, fingerMap_one] at e
    have h0 := congrArg (fun x : V => x 0) e
    have h2 := congrArg (fun x : V => x 2) e
    simp at h0 h2
    exact Prod.ext rfl (Complex.ext h0 h2)

/-- In the plane of the oval a point of the right half which is not inside is right of the
oval. -/
theorem lt_of_mem_leftOval {z : Circle} {r : ℝ} (hz : 0 < (z : ℂ).re) (hr : 0 < r) {x : V}
    (hx : x ∈ ClaspModel.leftOval) (h1 : x 1 = fingerMap (z, (r : ℂ)) 1) :
    x 0 < fingerMap (z, (r : ℂ)) 0 := by
  rw [← range_fingerMap_zero] at hx
  obtain ⟨z', rfl⟩ := hx
  simp only [fingerMap, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, zero_re,
    ofReal_re, add_zero, zero_mul] at h1 ⊢
  by_contra hle
  push Not at hle
  have hc : (z : ℂ).re < (z' : ℂ).re := by nlinarith
  have hb := Real.smoothTransition.le_one (20 * (z : ℂ).re - 18)
  have hH := (ovalHeight_sign (z : ℂ)).1
  -- the point is at least as high as the oval at `z`
  have hsq : ovalHeight z ^ 2 ≤ ovalHeight z' ^ 2 := by
    rw [h1]
    unfold fingerBlend
    rcases eq_or_ne ((z : ℂ).im) 0 with hi | hi
    · simp [hi]
    · have h2 : 0 ≤ ovalHeight z * (z : ℂ).im := by linarith
      nlinarith [mul_nonneg (mul_nonneg hr.le (sub_nonneg.2 hb)) h2,
        mul_self_nonneg (r * ((1 - Real.smoothTransition (20 * (z : ℂ).re - 18)) * (z : ℂ).im))]
  rw [ovalHeight_sq (Circle.normSq_coe _), ovalHeight_sq (Circle.normSq_coe _),
    abs_of_pos hz, abs_of_pos (hz.trans hc)] at hsq
  by_cases h9 : 5 - 13 / 2 * (z' : ℂ).re < -1 / 2
  · rcases le_or_gt (5 - 13 / 2 * (z : ℂ).re) (-1 / 2) with h | h
    · linarith [strictMonoOn_hairpinProfile (mem_Iic.2 h9.le) (mem_Iic.2 h) (by linarith)]
    · have := strictMonoOn_hairpinProfile (mem_Iic.2 h9.le) (mem_Iic.2 (le_refl (-1 / 2 : ℝ))) h9
      rw [profile_eq_one h.le] at hsq
      rw [profile_eq_one le_rfl] at this
      linarith
  · -- both are in the flat part, where the point is higher
    push Not at h9
    have e1 : ovalHeight z ^ 2 = 1 := by
      rw [ovalHeight_sq (Circle.normSq_coe _), abs_of_pos hz, profile_eq_one (by linarith)]
    have e2 : ovalHeight z' ^ 2 = 1 := by
      rw [ovalHeight_sq (Circle.normSq_coe _), abs_of_pos (hz.trans hc), profile_eq_one h9]
    rw [h1] at e2
    have hlt := Real.smoothTransition.lt_one_of_lt_one (x := 20 * (z : ℂ).re - 18) (by linarith)
    have hne : ovalHeight z ≠ 0 := fun h => by simp [h] at e1
    have hi : (z : ℂ).im ≠ 0 := fun h => hne ((ovalHeight_sign _).2.2 h)
    unfold fingerBlend at e2
    set b := (1 - Real.smoothTransition (20 * (z : ℂ).re - 18)) with hbdef
    have hb0 : 0 < b := by rw [hbdef]; linarith
    have : 0 < (r * (b * (z : ℂ).im)) ^ 2 := by positivity
    nlinarith [mul_nonneg (mul_nonneg hr.le hb0.le) hH]

end Canon.Clasper
