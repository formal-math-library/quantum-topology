/-
Shells in which a metric is the cylinder.
-/
import Canon.Lemmas.Manifold.SphereBall
import Canon.Lemmas.Published5.ExactNeck
import Canon.Lemmas.Published5.InjectiveChart
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# Necks in a chart

* `Published5.exists_isNeck_shell`: in coordinates in which a metric is the round cylinder outside
  the unit ball there is a neck that begins at the unit sphere.
-/

open scoped Manifold ContDiff InnerProductSpace Pointwise
open Metric Set
open Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)

namespace Published5

open RicciSurgery

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {ε : ℝ}

/-- In coordinates in which a metric is the round cylinder outside the unit ball there is a neck
that begins at the unit sphere. -/
theorem exists_isNeck_shell {g : RiemannianMetric 3 M}
    {f : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))}
    (hf : f ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M) (hε : 0 < ε)
    (hfR : ball 0 (neckRadius ε ^ 2) ⊆ f.target)
    (hg : ∀ y ∈ ball 0 (neckRadius ε ^ 2), 1 ≤ ‖y‖ → chartMetric g.inner f y = cylinder y) :
    ∃ z e, IsNeck ε g z e ∧
      e.source = f.symm '' (ball 0 (neckRadius ε ^ 2) \ closedBall 0 1) := by
  have h1 : 1 < neckRadius ε :=
    Real.one_lt_exp_iff.2 (div_pos (inv_pos.2 hε) (Real.sqrt_pos.2 two_pos))
  have h0 : 0 < neckRadius ε := one_pos.trans h1
  set ρ := neckRadius ε
  let A : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    ContinuousLinearEquiv.smulLeft (Units.mk0 ρ h0.ne')
  have hA (y : EuclideanSpace ℝ (Fin 3)) : A y = ρ • y := rfl
  let W := ball (0 : EuclideanSpace ℝ (Fin 3)) ρ \ closedBall 0 ρ⁻¹
  have hW : IsOpen W := isOpen_ball.sdiff isClosed_closedBall
  have hAW : A '' W = ball 0 (ρ ^ 2) \ closedBall 0 1 := by
    rw [show A '' _ = ρ • _ from rfl, smul_set_sdiff₀ h0.ne', _root_.smul_ball h0.ne',
      smul_closedBall' h0.ne', smul_zero, Real.norm_of_nonneg h0.le, sq, mul_inv_cancel₀ h0.ne']
  have hAy (y) (hy : y ∈ W) : A y ∈ ball 0 (ρ ^ 2) \ closedBall 0 1 :=
    hAW.subset (mem_image_of_mem A hy)
  have hfs (y) (hy : y ∈ W) := Manifold.isLocalDiffeomorphAt_chart_symm hf (hfR (hAy y hy).1)
  obtain ⟨e, he, het, hes, hej, hej'⟩ := exists_chart_of_injOn (j := f.symm ∘ A) hW
    (fun y => IsLocalDiffeomorphAt.comp _ _ (A.toDiffeomorph.isLocalDiffeomorph y) (hfs y y.2))
    fun y hy z hz h => A.injective (f.symm.injOn (hfR (hAy y hy).1) (hfR (hAy z hz).1) h)
  obtain ⟨z, hz⟩ := exists_norm_eq (EuclideanSpace ℝ (Fin 3)) zero_le_one
  have hze : z ∈ e.target := by
    rw [het, Set.mem_sdiff, mem_ball_zero_iff, mem_closedBall_zero_iff, hz, not_le]
    exact ⟨h1, inv_lt_one_of_one_lt₀ h1⟩
  refine ⟨e.symm z, e, (isNeck_iff_of_eq_smul_cylinder hε one_pos he het fun y hy => ?_).2
    ⟨e.map_target hze, by rw [e.right_inv hze, hz]⟩, by rw [hes, image_comp, hAW]⟩
  rw [het] at hy
  have hy1 : 1 ≤ ‖A y‖ := le_of_lt (not_le.1 fun h =>
    (hAy y hy).2 (mem_closedBall_zero_iff.2 h))
  have hd : mfderiv (𝓡 3) (𝓡 3) (f.symm ∘ A) y = (mfderiv (𝓡 3) (𝓡 3) f.symm (A y)).comp
      (A : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) := by
    rw [mfderiv_comp y ((hfs y hy).mdifferentiableAt (by simp))
      A.differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv, A.fderiv]
    rfl
  ext u v
  change g.inner (e.symm y) (mfderiv (𝓡 3) (𝓡 3) e.symm y u) (mfderiv (𝓡 3) (𝓡 3) e.symm y v) = _
  rw [hej, hd, one_smul]
  refine (congrArg (fun B : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ =>
    B (A u) (A v)) (hg _ (hAy y hy).1 hy1)).trans ?_
  change 2 / ‖A y‖ ^ 2 * ⟪A u, A v⟫_ℝ = 2 / ‖y‖ ^ 2 * ⟪u, v⟫_ℝ
  rw [hA, hA, hA, norm_smul, Real.norm_of_nonneg h0.le, real_inner_smul_left,
    real_inner_smul_right]
  field_simp

end Published5
