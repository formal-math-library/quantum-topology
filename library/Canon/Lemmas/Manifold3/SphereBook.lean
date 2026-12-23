/-
The open book of the three-sphere with a great circle as binding and discs as pages.
-/
import Canon.Lemmas.Knot.SphereTube
import Canon.Lemmas.Manifold.DifferentialForm.Basic
import Canon.Lemmas.Manifold.DifferentialForm.Pullback
import Canon.Lemmas.Manifold.DifferentialForm.WedgeLeibniz
import Canon.Lemmas.Manifold.Orientation.Sphere
import Canon.Lemmas.Manifold.QuaternionFrame
import Canon.Lemmas.Manifold.SpinHalfPlane
import Canon.Lemmas.Manifold3.CircleFlow
import Canon.Lemmas.Manifold3.CliffordChart
import Canon.Manifold.Orientation.Euclidean
import Mathlib.Tactic
import Canon.Lemmas.Manifold3.SphereBook.Core
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# The disc open book of the three-sphere

The standard one-form `y₀ dy₁ - y₁ dy₀ + y₂ dy₃ - y₃ dy₂` of the three-sphere with its exterior
derivative, and the angle of `(y₂, y₃)`, whose level sets are the disc pages bounded by the great
circle `y₂ = y₃ = 0`, with the derivative of that angle.
-/

namespace Manifold3.ContactSanity

open scoped Manifold ContDiff
open Set Module Manifold

/-- Euclidean three-space. -/
abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The form `y₀ dy₁ - y₁ dy₀ + y₂ dy₃ - y₃ dy₂`. -/
noncomputable def ambientForm : E4 → E4 [⋀^Fin 1]→L[ℝ] ℝ := fun y =>
  (EuclideanSpace.proj (0 : Fin 4) : E4 →L[ℝ] ℝ).smulRight (dy 1) y -
    (EuclideanSpace.proj (1 : Fin 4) : E4 →L[ℝ] ℝ).smulRight (dy 0) y +
    (EuclideanSpace.proj (2 : Fin 4) : E4 →L[ℝ] ℝ).smulRight (dy 3) y -
    (EuclideanSpace.proj (3 : Fin 4) : E4 →L[ℝ] ℝ).smulRight (dy 2) y

/-- The standard contact form of the three-sphere. -/
noncomputable def sphereForm : (x : S3) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ :=
  Manifold.pullback (𝓡 3) 𝓘(ℝ, E4) (Subtype.val : S3 → E4) ambientForm

/-- The angle of `(y₂, y₃)`. -/
noncomputable def pageAngle (x : S3) : ℂ :=
  (x : E4) 2 * (Real.sqrt ((x : E4) 2 ^ 2 + (x : E4) 3 ^ 2))⁻¹ +
    Complex.I * ((x : E4) 3 * (Real.sqrt ((x : E4) 2 ^ 2 + (x : E4) 3 ^ 2))⁻¹)

/-- The value of the standard form of the sphere. -/
theorem sphereForm_apply (x : S3) (v : TangentSpace (𝓡 3) x) (w : Fin 1 → TangentSpace (𝓡 3) x)
    (hw : w 0 = v) :
    sphereForm x w = (x : E4) 0 * img x v 1 - (x : E4) 1 * img x v 0 +
      (x : E4) 2 * img x v 3 - (x : E4) 3 * img x v 2 := by
  subst hw
  rfl

/-- The ambient form is smooth. -/
theorem isSmoothForm_ambientForm : IsSmoothForm 𝓘(ℝ, E4) (M := E4) ambientForm := by
  refine (isSmoothForm_self_iff (V := ℝ) (k := 1) _).2 ?_
  unfold ambientForm
  fun_prop

/-- The exterior derivative of the standard form of the sphere. -/
theorem extDeriv_sphereForm (x : S3) (u v : TangentSpace (𝓡 3) x) :
    Manifold.extDeriv (𝓡 3) sphereForm x ![u, v] =
      2 * (img x u 0 * img x v 1 - img x u 1 * img x v 0 + img x u 2 * img x v 3 -
        img x u 3 * img x v 2) := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (3 + 1))
  have h : ∀ a b : E4, _root_.extDeriv ambientForm (x : E4) ![a, b] =
      2 * (a 0 * b 1 - a 1 * b 0 + a 2 * b 3 - a 3 * b 2) := by
    intro a b
    have hd : HasFDerivAt ambientForm
        ((EuclideanSpace.proj (0 : Fin 4) : E4 →L[ℝ] ℝ).smulRight (dy 1) -
          (EuclideanSpace.proj (1 : Fin 4) : E4 →L[ℝ] ℝ).smulRight (dy 0) +
          (EuclideanSpace.proj (2 : Fin 4) : E4 →L[ℝ] ℝ).smulRight (dy 3) -
          (EuclideanSpace.proj (3 : Fin 4) : E4 →L[ℝ] ℝ).smulRight (dy 2)) (x : E4) :=
      (((EuclideanSpace.proj (0 : Fin 4) : E4 →L[ℝ] ℝ).smulRight (dy 1)).hasFDerivAt.sub
        ((EuclideanSpace.proj (1 : Fin 4) : E4 →L[ℝ] ℝ).smulRight (dy 0)).hasFDerivAt).add
        ((EuclideanSpace.proj (2 : Fin 4) : E4 →L[ℝ] ℝ).smulRight (dy 3)).hasFDerivAt |>.sub
        ((EuclideanSpace.proj (3 : Fin 4) : E4 →L[ℝ] ℝ).smulRight (dy 2)).hasFDerivAt
    rw [← extDerivWithin_univ, Manifold.extDerivWithin_apply_pair, fderivWithin_univ, hd.fderiv]
    simp [dy]
    ring
  rw [sphereForm, extDeriv_pullback isSmoothForm_ambientForm contMDiff_coe_sphere,
    Manifold.pullback_apply, extDeriv_self (E := E4) (V := ℝ) (k := 1) ambientForm]
  refine Eq.trans (congrArg (_root_.extDeriv ambientForm (x : E4)) ?_) (h (img x u) (img x v))
  funext i
  fin_cases i <;> rfl

/-- Off the great circle `y₂² + y₃²` is positive. -/
theorem sq_add_sq_pos {x : S3} (hx : x ∉ ⋃ i, range (Knot.SphereTube.greatCircle i)) :
    0 < (x : E4) 2 ^ 2 + (x : E4) 3 ^ 2 := by
  by_contra h
  have h2 : (x : E4) 2 = 0 := by nlinarith [sq_nonneg ((x : E4) 2), sq_nonneg ((x : E4) 3)]
  have h3 : (x : E4) 3 = 0 := by nlinarith [sq_nonneg ((x : E4) 2), sq_nonneg ((x : E4) 3)]
  have hs := sum_sq_of_mem_sphere_fin_four x
  let z : ℂ := ⟨(x : E4) 0, (x : E4) 1⟩
  have hz : ‖z‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm, Complex.normSq_apply]
    rw [h2, h3] at hs
    simp only [z]
    linarith
  refine hx (mem_iUnion_of_mem 0 ⟨z.arg, Subtype.ext ?_⟩)
  show Knot.SphereTube.tubeFun 0 (z.arg, 0) = (x : E4)
  have hr : z.re = Real.cos z.arg ∧ z.im = Real.sin z.arg := by
    have e := Complex.norm_mul_cos_arg z
    have e' := Complex.norm_mul_sin_arg z
    rw [hz, one_mul] at e e'
    exact ⟨e.symm, e'.symm⟩
  ext i
  fin_cases i <;>
    simp [Knot.SphereTube.tubeFun, Knot.SphereTube.rho, Knot.SphereTube.twist, h2, h3]
  · exact hr.1.symm
  · exact hr.2.symm

/-- The angle is smooth off the circle, of norm one, and its derivative turns by
`(y₂ V₃ - y₃ V₂) / (y₂² + y₃²)`. -/
theorem pageAngle_spec {x : S3} (hx : x ∉ ⋃ i, range (Knot.SphereTube.greatCircle i)) :
    (ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ pageAngle x ∧ ‖pageAngle x‖ = 1) ∧
      ∀ v : TangentSpace (𝓡 3) x,
        (starRingEnd ℂ (pageAngle x) *
            (show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) pageAngle x v)).im =
          ((x : E4) 2 * img x v 3 - (x : E4) 3 * img x v 2) /
            ((x : E4) 2 ^ 2 + (x : E4) 3 ^ 2) := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (3 + 1))
  have hpos := sq_add_sq_pos hx
  have hs : Real.sqrt ((x : E4) 2 ^ 2 + (x : E4) 3 ^ 2) ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
  set N : E4 → ℝ := fun y => (Real.sqrt (y 2 ^ 2 + y 3 ^ 2))⁻¹ with hN
  set P : E4 →L[ℝ] ℂ :=
    (EuclideanSpace.proj (2 : Fin 4) : E4 →L[ℝ] ℝ).smulRight (1 : ℂ) +
      (EuclideanSpace.proj (3 : Fin 4) : E4 →L[ℝ] ℝ).smulRight Complex.I with hP
  have hdN : DifferentiableAt ℝ N x := by
    have : DifferentiableAt ℝ (fun y : E4 => y 2 ^ 2 + y 3 ^ 2) (x : E4) := by fun_prop
    exact (this.sqrt hpos.ne').inv hs
  have hg : HasFDerivAt (fun y => N y • P y)
      (N x • P + (fderiv ℝ N x).smulRight (P x)) (x : E4) :=
    hdN.hasFDerivAt.smul P.hasFDerivAt
  have he : pageAngle = (fun y => N y • P y) ∘ Subtype.val := by
    funext y
    simp [pageAngle, N, P, Complex.real_smul]
    ring
  refine ⟨⟨?_, ?_⟩, fun v => ?_⟩
  · have hNs : ContDiffAt ℝ ∞ N x := by
      have h1 : ContDiffAt ℝ ∞ (fun y : E4 => y 2 ^ 2 + y 3 ^ 2) (x : E4) := by fun_prop
      exact (h1.sqrt hpos.ne').inv hs
    rw [he]
    exact (hNs.smul P.contDiff.contDiffAt).contMDiffAt.comp x (contMDiff_coe_sphere x)
  · rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm, Complex.normSq_apply]
    simp [pageAngle]
    field_simp
    rw [Real.sq_sqrt hpos.le]
  · have hd : mfderiv (𝓡 3) 𝓘(ℝ, ℂ) pageAngle x v =
        N x • P (img x v) + fderiv ℝ N x (img x v) • P x := by
      rw [he, mfderiv_comp x hg.differentiableAt.mdifferentiableAt
        ((contMDiff_coe_sphere x).mdifferentiableAt one_ne_zero), mfderiv_eq_fderiv, hg.fderiv]
      rfl
    rw [hd]
    have hx0 : pageAngle x = N x • P x := congrFun he x
    rw [hx0]
    simp [N, P]
    field_simp
    rw [Real.sq_sqrt hpos.le]
    ring

/-- The images of tangent vectors are orthogonal to the point. -/
theorem inner_img (x : S3) (v : TangentSpace (𝓡 3) x) :
    (x : E4) 0 * img x v 0 + (x : E4) 1 * img x v 1 + (x : E4) 2 * img x v 2 +
      (x : E4) 3 * img x v 3 = 0 := by
  obtain ⟨a, rfl⟩ := (quatFrame x).surjective v
  rw [show img x (quatFrame x a) = quatMul (x : E4) a from mvfderiv_coe_quatFrame x a,
    quatMul_apply_zero, quatMul_apply_one, quatMul_apply_two, quatMul_apply_three]
  ring

/-- The standard form of the sphere is smooth. -/
theorem isSmoothForm_sphereForm : IsSmoothForm (𝓡 3) sphereForm :=
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (3 + 1))
  isSmoothForm_ambientForm.pullback contMDiff_coe_sphere

/-- The standard form of the sphere has `α ∧ dα > 0`. -/
theorem wedge_sphereForm_pos (x : S3)
    (b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ (TangentSpace (𝓡 3) x))
    (hb : b.orientation = (Manifold.sphereOrientation 3).toFun x) :
    0 < Manifold.wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ ℝ) sphereForm
      (Manifold.extDeriv (𝓡 3) sphereForm) x
        (fun i => b (finCongr finrank_euclideanSpace_fin.symm i)) := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (3 + 1))
  have hv : (fun i => b (finCongr finrank_euclideanSpace_fin.symm i)) =
      ![b (finCongr finrank_euclideanSpace_fin.symm 0),
        b (finCongr finrank_euclideanSpace_fin.symm 1),
        b (finCongr finrank_euclideanSpace_fin.symm 2)] := by
    funext i; fin_cases i <;> rfl
  rw [hv, wedgeOne_apply_two]
  simp only [ContinuousLinearMap.mul_apply']
  rw [extDeriv_sphereForm, extDeriv_sphereForm, extDeriv_sphereForm,
    sphereForm_apply x _ _ rfl, sphereForm_apply x _ _ rfl, sphereForm_apply x _ _ rfl]
  refine lt_of_lt_of_eq (mul_pos two_pos (frameDet_pos hb)) ?_
  rw [frameDet, Manifold3.det_basisFun_fin_four]
  simp only [Matrix.cons_val]
  ring

/-- The great circle and its velocity in coordinates. -/
theorem greatCircle_apply (i : Fin 1) (t : ℝ) :
    (∀ j, ((Knot.SphereTube.greatCircle i t : S3) : E4) j = ![Real.cos t, Real.sin t, 0, 0] j) ∧
      img (Knot.SphereTube.greatCircle i t)
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (Knot.SphereTube.greatCircle i) t (1 : ℝ)) =
        !₂[-Real.sin t, Real.cos t, 0, 0] := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (3 + 1))
  refine ⟨fun j => ?_, ?_⟩
  · show Knot.SphereTube.tubeFun 0 (t, 0) j = _
    fin_cases j <;> simp [Knot.SphereTube.tubeFun, Knot.SphereTube.rho, Knot.SphereTube.twist]
  have hc : HasDerivAt (fun t => Knot.SphereTube.tubeFun 0 (t, 0))
      (!₂[-Real.sin t, Real.cos t, 0, 0] : E4) t := by
    have he : (fun t => Knot.SphereTube.tubeFun 0 (t, 0)) =
        fun t => (!₂[Real.cos t, Real.sin t, 0, 0] : E4) := by
      funext s
      simp [Knot.SphereTube.tubeFun, Knot.SphereTube.rho, Knot.SphereTube.twist]
    rw [he]
    refine (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 4 => ℝ).symm.toContinuousLinearMap
      |>.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_pi.2 fun j => ?_)
    fin_cases j
    · simpa using Real.hasDerivAt_cos t
    · simpa using Real.hasDerivAt_sin t
    · simpa using hasDerivAt_const t (0 : ℝ)
    · simpa using hasDerivAt_const t (0 : ℝ)
  have hcomp := mfderiv_comp t ((contMDiff_coe_sphere _).mdifferentiableAt one_ne_zero)
    ((Knot.SphereTube.greatCircle.contMDiff' i t).mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv] at hcomp
  exact ((DFunLike.congr_fun hcomp (1 : ℝ)).symm).trans hc.deriv

/-- The standard form is positive along the great circle. -/
theorem sphereForm_greatCircle_pos (i : Fin 1) (t : ℝ) :
    0 < sphereForm (Knot.SphereTube.greatCircle i t)
      (fun _ => mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (Knot.SphereTube.greatCircle i) t (1 : ℝ)) := by
  obtain ⟨hs, hd⟩ := greatCircle_apply i t
  rw [sphereForm_apply _ _ _ rfl, hd]
  simp [hs]
  nlinarith [Real.sin_sq_add_cos_sq t]

/-- The powers of the angle are fibre bundles of the complement of the great circle over the circle:
rotating the last two coordinates by `s / m` turns the power `m` by `s`. -/
theorem exists_isFiberBundle_pageAngle_pow {m : ℕ} (hm : m ≠ 0) :
    ∃ p : ↥((⋃ i, range (Knot.SphereTube.greatCircle i))ᶜ) → Circle,
      (∀ x, (p x : ℂ) = pageAngle x ^ m) ∧ Bundle.IsFiberBundle (p ⁻¹' {1}) p := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (3 + 1))
  let p : ↥((⋃ i, range (Knot.SphereTube.greatCircle i))ᶜ) → Circle := fun x =>
    ⟨pageAngle x, mem_sphere_zero_iff_norm.2 (pageAngle_spec x.2).1.2⟩
  have hp : Continuous p := by
    refine Continuous.subtype_mk (continuous_iff_continuousAt.2 fun x => ?_) _
    exact (pageAngle_spec x.2).1.1.continuousAt.comp continuous_subtype_val.continuousAt
  let R : ℝ → S3 → S3 := fun s x => ⟨rotatePlanes 0 s x, by
    rw [mem_sphere_zero_iff_norm, norm_rotatePlanes, mem_sphere_zero_iff_norm.1 x.2]⟩
  have hR : ∀ s (x : S3), (R s x : E4) 2 ^ 2 + (R s x : E4) 3 ^ 2 =
      (x : E4) 2 ^ 2 + (x : E4) 3 ^ 2 := fun s x => by
    simp [R, rotatePlanes]
    linear_combination ((x : E4) 2 ^ 2 + (x : E4) 3 ^ 2) * Real.sin_sq_add_cos_sq s
  have hbind : ∀ y ∈ ⋃ i, range (Knot.SphereTube.greatCircle i),
      ((y : S3) : E4) 2 ^ 2 + (y : E4) 3 ^ 2 = 0 := by
    simp only [mem_iUnion, mem_range]
    rintro y ⟨i, t, rfl⟩
    show Knot.SphereTube.tubeFun 0 (t, 0) 2 ^ 2 + Knot.SphereTube.tubeFun 0 (t, 0) 3 ^ 2 = 0
    simp [Knot.SphereTube.tubeFun, Knot.SphereTube.rho, Knot.SphereTube.twist]
  have hT : ∀ s (x : ↥((⋃ i, range (Knot.SphereTube.greatCircle i))ᶜ)),
      R s x ∈ (⋃ i, range (Knot.SphereTube.greatCircle i))ᶜ := fun s x h =>
    (sq_add_sq_pos x.2).ne' ((hR s x).symm.trans (hbind _ h))
  have hpR : ∀ s (x : ↥((⋃ i, range (Knot.SphereTube.greatCircle i))ᶜ)),
      p ⟨R s x, hT s x⟩ = Circle.exp s * p x := fun s x => by
    apply Subtype.ext
    show pageAngle (R s x) = Circle.exp s * pageAngle x
    unfold pageAngle
    rw [hR]
    apply Complex.ext <;>
      simp [R, rotatePlanes, Circle.coe_exp, Complex.exp_re, Complex.exp_im, Complex.sin_ofReal_re,
        Complex.cos_ofReal_re] <;> ring
  have hm' : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hm
  refine ⟨fun x => p x ^ m, fun x => rfl, isFiberBundle_of_flow _ (hp.pow m)
    (fun s x => ⟨R (s / m) x, hT _ x⟩) ?_
    (fun x => Subtype.ext (Subtype.ext (by simp [R, rotatePlanes_zero])))
    (fun s t x => Subtype.ext (Subtype.ext
      ((rotatePlanes_add _ _ _ _ _).trans (by rw [add_zero, ← add_div])))) fun s x => ?_⟩
  · refine Continuous.subtype_mk (Continuous.subtype_mk (continuous_rotatePlanes.comp
      ((continuous_const.prodMk (continuous_fst.div_const _)).prodMk (continuous_subtype_val.comp
        (continuous_subtype_val.comp continuous_snd)))) _) _
  · show p ⟨R (s / m) x, hT _ x⟩ ^ m = _
    rw [hpR, mul_pow]
    congr 1
    apply Subtype.ext
    rw [Circle.coe_pow, Circle.coe_exp, Circle.coe_exp, ← Complex.exp_nat_mul]
    push_cast
    congr 1
    field_simp

/-- The angle is a fibre bundle of the complement of the great circle over the circle. -/
theorem exists_isFiberBundle_pageAngle :
    ∃ p : ↥((⋃ i, range (Knot.SphereTube.greatCircle i))ᶜ) → Circle,
      (∀ x, (p x : ℂ) = pageAngle x) ∧ Bundle.IsFiberBundle (p ⁻¹' {1}) p := by
  simpa using exists_isFiberBundle_pageAngle_pow one_ne_zero

end Manifold3.ContactSanity
