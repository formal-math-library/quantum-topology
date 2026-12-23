import Canon.Other.Proofs.Lemmas.Manifold.Cylinder
import Canon.Other.Proofs.Lemmas.Manifold.Interior.Inverse
import Canon.Other.Proofs.Lemmas.Manifold.Interval.Orientation
import Mathlib.Analysis.SpecialFunctions.Arsinh

/-!
# Stretching the radii of a tube away from its core

An increasing smooth change of radii that takes zero to one and keeps all radii from two on. Near
zero it is the exponential of `arsinh`, so that turning the sign inverts it there: two tubes
stretched so and matched by inverting radii continue one another smoothly.

## Main definitions

* `Canon.Manifold.stretchedRadius`
-/

noncomputable section

open Set Function Filter Real
open scoped Topology ContDiff Manifold

namespace Canon.Manifold

/-- The inverse of the stretching, read on the logarithm of the stretched radius. -/
def unstretchProfile (u : ℝ) : ℝ := sinh u + smoothTransition (2 * exp u - 3) * cosh u

theorem unstretchProfile_of_exp_le {u : ℝ} (hu : exp u ≤ 3 / 2) : unstretchProfile u = sinh u := by
  rw [unstretchProfile, smoothTransition.zero_of_nonpos (by linarith), zero_mul, add_zero]

theorem unstretchProfile_of_le_exp {u : ℝ} (hu : 2 ≤ exp u) : unstretchProfile u = exp u := by
  rw [unstretchProfile, smoothTransition.one_of_one_le (by linarith), one_mul, sinh_add_cosh]

theorem contDiff_unstretchProfile : ContDiff ℝ ∞ unstretchProfile := by
  unfold unstretchProfile
  exact contDiff_sinh.add ((smoothTransition.contDiff.comp (by fun_prop)).mul contDiff_cosh)

theorem differentiable_unstretchProfile : Differentiable ℝ unstretchProfile :=
  contDiff_unstretchProfile.differentiable (by simp)

theorem deriv_unstretchProfile_pos (u : ℝ) : 0 < deriv unstretchProfile u := by
  have hT : Differentiable ℝ smoothTransition :=
    (smoothTransition.contDiff (n := 1)).differentiable (by norm_num)
  have h₁ : HasDerivAt (fun v => smoothTransition (2 * exp v - 3))
      (deriv smoothTransition (2 * exp u - 3) * (2 * exp u)) u :=
    (hT _).hasDerivAt.comp u (((hasDerivAt_exp u).const_mul 2).sub_const 3)
  rw [show deriv unstretchProfile u = cosh u + (deriv smoothTransition (2 * exp u - 3) *
      (2 * exp u) * cosh u + smoothTransition (2 * exp u - 3) * sinh u) from
    ((hasDerivAt_sinh u).add (h₁.mul (hasDerivAt_cosh u))).deriv]
  have hd : 0 ≤ deriv smoothTransition (2 * exp u - 3) * (2 * exp u) * cosh u :=
    mul_nonneg (mul_nonneg smoothTransition.monotone.deriv_nonneg (by positivity))
      (cosh_pos u).le
  have hs : -cosh u < smoothTransition (2 * exp u - 3) * sinh u := by
    have h0 := smoothTransition.nonneg (2 * exp u - 3)
    have h1 := smoothTransition.le_one (2 * exp u - 3)
    rcases le_or_gt 0 (sinh u) with h | h
    · linarith [mul_nonneg h0 h, cosh_pos u]
    · have := sinh_add_cosh u
      nlinarith [exp_pos u]
  linarith

theorem surjective_unstretchProfile : Surjective unstretchProfile := by
  refine contDiff_unstretchProfile.continuous.surjective ?_ ?_
  · exact tendsto_exp_atTop.congr' <| (eventually_ge_atTop (log 2)).mono fun u hu =>
      (unstretchProfile_of_le_exp (by
        calc (2 : ℝ) = exp (log 2) := (exp_log two_pos).symm
          _ ≤ exp u := exp_le_exp.2 hu)).symm
  · refine sinh_strictMono.monotone.tendsto_atBot_atBot (fun b => ⟨arsinh b, ?_⟩) |>.congr'
      <| (eventually_le_atBot 0).mono fun u hu =>
        (unstretchProfile_of_exp_le (by linarith [exp_le_one_iff.2 hu])).symm
    simp

/-- The change of radii. -/
def stretchedRadius (r : ℝ) : ℝ :=
  exp ((linePartialHomeomorph unstretchProfile differentiable_unstretchProfile
    deriv_unstretchProfile_pos).symm r)

theorem stretchedRadius_unstretchProfile (u : ℝ) :
    stretchedRadius (unstretchProfile u) = exp u :=
  congrArg exp (linePartialHomeomorph_symm_apply_self u)

theorem contDiff_stretchedRadius : ContDiff ℝ ∞ stretchedRadius := by
  refine contDiff_exp.comp (contDiffOn_univ.1 ?_)
  have h := contDiffOn_linePartialHomeomorph_symm (hp := differentiable_unstretchProfile)
    (hd := deriv_unstretchProfile_pos) contDiff_unstretchProfile
  rwa [surjective_unstretchProfile.range_eq] at h

theorem stretchedRadius_pos (r : ℝ) : 0 < stretchedRadius r := exp_pos _

theorem strictMono_stretchedRadius : StrictMono stretchedRadius := fun r s h => by
  obtain ⟨u, rfl⟩ := surjective_unstretchProfile r
  obtain ⟨v, rfl⟩ := surjective_unstretchProfile s
  rw [stretchedRadius_unstretchProfile, stretchedRadius_unstretchProfile, exp_lt_exp]
  exact (strictMono_of_deriv_pos deriv_unstretchProfile_pos).lt_iff_lt.1 h

theorem deriv_stretchedRadius_pos (r : ℝ) : 0 < deriv stretchedRadius r := by
  obtain ⟨u, rfl⟩ := surjective_unstretchProfile r
  set e := linePartialHomeomorph unstretchProfile differentiable_unstretchProfile
    deriv_unstretchProfile_pos
  have hu : e.symm (unstretchProfile u) = u := linePartialHomeomorph_symm_apply_self u
  have hm : unstretchProfile u ∈ e.target := by simp [e]
  have h : HasDerivAt e.symm (deriv unstretchProfile u)⁻¹ (unstretchProfile u) :=
    e.hasDerivAt_symm hm (deriv_unstretchProfile_pos u).ne'
      (by rw [hu]; exact (differentiable_unstretchProfile u).hasDerivAt)
  rw [show stretchedRadius = fun t => exp (e.symm t) from rfl, h.exp.deriv]
  exact mul_pos (exp_pos _) (inv_pos.2 (deriv_unstretchProfile_pos u))

theorem stretchedRadius_of_le {r : ℝ} (hr : 2 ≤ r) : stretchedRadius r = r := by
  obtain ⟨u, rfl⟩ : ∃ u, exp u = r := ⟨log r, exp_log (by linarith)⟩
  conv_lhs => rw [← unstretchProfile_of_le_exp hr, stretchedRadius_unstretchProfile]

theorem stretchedRadius_zero : stretchedRadius 0 = 1 := by
  have h : unstretchProfile 0 = 0 := by
    rw [unstretchProfile_of_exp_le (by norm_num), sinh_zero]
  simpa [h] using stretchedRadius_unstretchProfile 0

/-- Near zero turning the sign inverts the stretched radius. -/
theorem stretchedRadius_neg {r : ℝ} (hr : |r| ≤ 1 / 3) :
    stretchedRadius (-r) = (stretchedRadius r)⁻¹ := by
  have key : ∀ s : ℝ, |s| ≤ 1 / 3 → stretchedRadius s = exp (arsinh s) := fun s hs => by
    have h : exp (arsinh s) ≤ 3 / 2 := by
      rw [exp_arsinh]
      have : √(1 + s ^ 2) ≤ 7 / 6 :=
        sqrt_le_iff.2 ⟨by norm_num, by nlinarith [abs_le.1 hs]⟩
      linarith [le_abs_self s]
    conv_lhs => rw [← sinh_arsinh s, ← unstretchProfile_of_exp_le h,
      stretchedRadius_unstretchProfile]
  rw [key r hr, key (-r) (by rwa [abs_neg]), arsinh_neg, exp_neg]

theorem exists_stretchedRadius_eq {t : ℝ} (ht : 1 < t) :
    ∃ r, 0 < r ∧ stretchedRadius r = t := by
  refine ⟨unstretchProfile (log t), ?_, ?_⟩
  · rw [← strictMono_stretchedRadius.lt_iff_lt, stretchedRadius_zero,
      stretchedRadius_unstretchProfile, exp_log (by linarith)]
    exact ht
  · rw [stretchedRadius_unstretchProfile, exp_log (by linarith)]

theorem isLocalDiffeomorph_stretchedRadius :
    IsLocalDiffeomorph 𝓘(ℝ) 𝓘(ℝ) ∞ stretchedRadius := fun r => by
  refine isLocalDiffeomorphAt_of_bijective_mfderiv_of_isInteriorPoint
    BoundarylessManifold.isInteriorPoint univ_mem contDiff_stretchedRadius.contMDiff.contMDiffOn ?_
  exact (show PreservesOrientationAt ManifoldOrientation.real ManifoldOrientation.real
    stretchedRadius r from
      preservesOrientationAt_line_of_deriv_pos (deriv_stretchedRadius_pos r)).bijective

theorem isOrientationPreserving_stretchedRadius :
    IsOrientationPreserving ManifoldOrientation.real ManifoldOrientation.real stretchedRadius :=
  fun r => preservesOrientationAt_line_of_deriv_pos (deriv_stretchedRadius_pos r)

end Canon.Manifold

end
