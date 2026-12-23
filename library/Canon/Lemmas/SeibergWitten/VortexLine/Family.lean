/-
Smooth families of functions on the plane.
-/
import Canon.Lemmas.Analysis.ParametricSetIntegral
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.Wirtinger
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.MeasureTheory.Measure.Haar.OfBasis

/-!
# Smooth families of functions on the plane

Functions on the plane that depend smoothly on a time are differentiated in the time and in the
plane in any order. Their integrals are differentiated under the integral sign if they have their
support in one ball.

## Main results

* `hasDerivAt_wirtinger`: the Wirtinger derivatives of a family.
* `hasDerivAt_integral`: the integrals of a family.
-/

open Complex MeasureTheory Metric Set StableMappingClass.Moduli
open scoped ContDiff

noncomputable section

namespace SeibergWitten.VortexLine

variable {P V : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup V]
  [NormedSpace ℝ V] {x : ℝ → ℂ → V} {R t : ℝ} {z : ℂ}

/-- The members of a smooth family are smooth. -/
theorem contDiff_slice {x : P → ℂ → V} (hx : ContDiff ℝ ∞ fun p : P × ℂ => x p.1 p.2) (t : P) :
    ContDiff ℝ ∞ (x t) :=
  hx.comp (contDiff_const.prodMk contDiff_id : ContDiff ℝ ∞ fun z : ℂ => (t, z))

theorem hasDerivAt_time (hx : ContDiff ℝ ∞ fun p : ℝ × ℂ => x p.1 p.2) (t : ℝ) (z : ℂ) :
    HasDerivAt (fun s => x s z) (fderiv ℝ (fun p : ℝ × ℂ => x p.1 p.2) (t, z) (1, 0)) t := by
  exact HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => (s, z)) t
    (hx.differentiable (by simp) (t, z)).hasFDerivAt
    (HasDerivAt.prodMk (hasDerivAt_id t) (hasDerivAt_const t z))

theorem fderiv_slice {x : P → ℂ → V} (hx : ContDiff ℝ ∞ fun p : P × ℂ => x p.1 p.2) (t : P)
    (z v : ℂ) : fderiv ℝ (x t) z v = fderiv ℝ (fun p : P × ℂ => x p.1 p.2) (t, z) (0, v) := by
  have h := HasFDerivAt.comp z (hx.differentiable (by simp) (t, z)).hasFDerivAt
    (hasFDerivAt_prodMk_right t z)
  exact congrArg (fun L : ℂ →L[ℝ] V => L v) h.fderiv

/-- The derivatives in the time are a smooth family. -/
theorem contDiff_deriv (hx : ContDiff ℝ ∞ fun p : ℝ × ℂ => x p.1 p.2) :
    ContDiff ℝ ∞ fun p : ℝ × ℂ => deriv (fun s => x s p.2) p.1 := by
  simp only [fun p : ℝ × ℂ => (hasDerivAt_time hx p.1 p.2).deriv]
  exact (hx.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

/-- The derivatives in the plane are a smooth family. -/
theorem contDiff_fderiv {x : P → ℂ → V} (hx : ContDiff ℝ ∞ fun p : P × ℂ => x p.1 p.2) (v : ℂ) :
    ContDiff ℝ ∞ fun p : P × ℂ => fderiv ℝ (x p.1) p.2 v := by
  simp only [fun p : P × ℂ => fderiv_slice hx p.1 p.2 v]
  exact (hx.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

/-- The derivatives in the time and in the plane commute. -/
theorem hasDerivAt_fderiv (hx : ContDiff ℝ ∞ fun p : ℝ × ℂ => x p.1 p.2) (t : ℝ) (z v : ℂ) :
    HasDerivAt (fun s => fderiv ℝ (x s) z v)
      (fderiv ℝ (fun w => deriv (fun s => x s w) t) z v) t := by
  set X : ℝ × ℂ → V := fun p => x p.1 p.2 with hX
  have hd : ∀ p, HasFDerivAt (fderiv ℝ X) (fderiv ℝ (fderiv ℝ X) p) p := fun p =>
    ((hx.fderiv_right (m := ∞) (by simp)).differentiable (by simp) p).hasFDerivAt
  have h1 : HasDerivAt (fun s : ℝ => fderiv ℝ X (s, z)) (fderiv ℝ (fderiv ℝ X) (t, z) (1, 0)) t :=
    HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => (s, z)) t (hd (t, z))
      (HasDerivAt.prodMk (hasDerivAt_id t) (hasDerivAt_const t z))
  have h2 : HasFDerivAt (fun w : ℂ => fderiv ℝ X (t, w))
      ((fderiv ℝ (fderiv ℝ X) (t, z)).comp (ContinuousLinearMap.inr ℝ ℝ ℂ)) z :=
    HasFDerivAt.comp z (hd (t, z)) (hasFDerivAt_prodMk_right t z)
  have h3 : fderiv ℝ (fun w => deriv (fun s => x s w) t) z v =
      fderiv ℝ (fderiv ℝ X) (t, z) (0, v) (1, 0) := by
    rw [show (fun w => deriv (fun s => x s w) t) = fun w => fderiv ℝ X (t, w) (1, 0) from
      funext fun w => (hasDerivAt_time hx t w).deriv]
    exact congrArg (fun L : ℂ →L[ℝ] V => L v) (HasFDerivAt.comp z
      (ContinuousLinearMap.apply ℝ V ((1 : ℝ), (0 : ℂ))).hasFDerivAt h2).fderiv
  have h4 : minSmoothness ℝ 2 ≤ (∞ : ℕ∞ω) := by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤)
  rw [h3, hx.contDiffAt.isSymmSndFDerivAt h4 (0, v) (1, 0)]
  simp only [fun s => fderiv_slice hx s z v]
  exact HasFDerivAt.comp_hasDerivAt t
    (ContinuousLinearMap.apply ℝ V ((0 : ℝ), v)).hasFDerivAt h1

variable {η : ℝ → ℂ → ℂ}

/-- The Wirtinger derivatives are smooth families. -/
theorem contDiff_wirtinger_family {η : P → ℂ → ℂ}
    (hη : ContDiff ℝ ∞ fun p : P × ℂ => η p.1 p.2) :
    (ContDiff ℝ ∞ fun p : P × ℂ => wirtinger (η p.1) p.2) ∧
      ContDiff ℝ ∞ fun p : P × ℂ => wirtingerBar (η p.1) p.2 :=
  ⟨((contDiff_fderiv hη 1).sub (contDiff_const.mul (contDiff_fderiv hη I))).div_const 2,
    ((contDiff_fderiv hη 1).add (contDiff_const.mul (contDiff_fderiv hη I))).div_const 2⟩

/-- The Wirtinger derivatives commute with the derivative in the time. -/
theorem hasDerivAt_wirtinger (hη : ContDiff ℝ ∞ fun p : ℝ × ℂ => η p.1 p.2) (t : ℝ) (z : ℂ) :
    HasDerivAt (fun s => wirtinger (η s) z) (wirtinger (fun w => deriv (fun s => η s w) t) z) t ∧
      HasDerivAt (fun s => wirtingerBar (η s) z)
        (wirtingerBar (fun w => deriv (fun s => η s w) t) z) t :=
  ⟨((hasDerivAt_fderiv hη t z 1).sub ((hasDerivAt_fderiv hη t z I).const_mul I)).div_const 2,
    ((hasDerivAt_fderiv hη t z 1).add ((hasDerivAt_fderiv hη t z I).const_mul I)).div_const 2⟩

variable {F : ℝ × ℂ → V}

theorem integral_eq_closedBall (h0 : ∀ t z, R ≤ ‖z‖ → F (t, z) = 0) (t : ℝ) :
    ∫ z, F (t, z) = ∫ z in closedBall 0 R, F (t, z) :=
  (setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => h0 t z
    (not_le.1 fun h => hz (mem_closedBall_zero_iff.2 h)).le).symm

/-- The integral of a continuous family with support in one ball is continuous. -/
theorem continuous_integral (hF : Continuous F) (h0 : ∀ t z, R ≤ ‖z‖ → F (t, z) = 0) :
    Continuous fun t => ∫ z, F (t, z) := by
  simp only [integral_eq_closedBall h0]
  exact continuous_parametric_integral_of_continuous (f := fun t z => F (t, z)) hF
    (isCompact_closedBall 0 R)

/-- The integral of a smooth family with support in one ball is differentiated under the integral
sign. -/
theorem hasDerivAt_integral [CompleteSpace V] (hF : ContDiff ℝ ∞ F)
    (h0 : ∀ t z, R ≤ ‖z‖ → F (t, z) = 0) (t : ℝ) :
    HasDerivAt (fun t => ∫ z, F (t, z)) (∫ z, deriv (fun s => F (s, z)) t) t := by
  have h1 := ParametricSetIntegral.hasFDerivAt_setIntegral (μ := volume) (U := univ) (S := univ)
    (w := fun _ => 1) isOpen_univ uniqueDiffOn_univ (isCompact_closedBall (0 : ℂ) R) (subset_univ _)
    continuousOn_const (hF.of_le (by simp)).contDiffOn (mem_univ t)
  have h2 := ParametricSetIntegral.fderiv_setIntegral_apply (μ := volume) (U := univ) (S := univ)
    (w := fun _ => 1) isOpen_univ uniqueDiffOn_univ (isCompact_closedBall (0 : ℂ) R) (subset_univ _)
    continuousOn_const (hF.of_le (by simp)).contDiffOn (mem_univ t) 1
  simp only [one_smul, univ_prod_univ, fderivWithin_univ] at h1 h2
  have h3 := h1.hasDerivAt
  rw [← h1.fderiv, h2] at h3
  simp only [integral_eq_closedBall h0]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := closedBall (0 : ℂ) R) fun z hz => ?_]
  · have h4 : ∀ z, deriv (fun s => F (s, z)) t = fderiv ℝ F (t, z) (1, 0) := fun z =>
      (hasDerivAt_time (x := fun t z => F (t, z)) hF t z).deriv
    simp only [h4]
    exact h3
  · have h4 : (fun s => F (s, z)) = fun _ => 0 := funext fun s =>
      h0 s z (not_le.1 fun h => hz (mem_closedBall_zero_iff.2 h)).le
    rw [h4, deriv_const]

end SeibergWitten.VortexLine
