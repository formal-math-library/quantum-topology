import Canon.Other.Proofs.Lemmas.Manifold.BallEmbedding
import Mathlib.Analysis.Complex.Isometry
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# The disc theorem in the complex plane

An injective immersion of an open disc of the plane agrees on each smaller closed disc with a
diffeomorphism of the plane.

## Main results

* `Canon.PlaneCurves.exists_diffeomorph_eqOn_disc`
-/

noncomputable section

open Set Metric Function
open scoped ContDiff Manifold

namespace Canon.PlaneCurves

/-- An injective immersion of a disc agrees on a smaller closed disc with a diffeomorphism of the
plane. -/
theorem exists_diffeomorph_eqOn_disc {g : ℂ → ℂ} {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    (hg : ContDiffOn ℝ ∞ g (ball 0 R)) (hinj : InjOn g (ball 0 R))
    (hd : ∀ v ∈ ball (0 : ℂ) R, Injective (fderiv ℝ g v)) :
    ∃ J : ℂ ≃ₘ[ℝ] ℂ, EqOn J g (closedBall 0 r) := by
  set iota := Complex.orthonormalBasisOneI.repr.symm.toContinuousLinearEquiv
  set scale : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℂ :=
    iota.trans (ContinuousLinearEquiv.smulLeft (Units.mk0 r hr.ne'))
  have hscale : ∀ x, ‖scale x‖ = r * ‖x‖ := fun x => by
    show ‖r • iota x‖ = r * ‖x‖
    rw [norm_smul, Real.norm_of_nonneg hr.le]
    exact congrArg (r * ·) (Complex.orthonormalBasisOneI.repr.symm.norm_map x)
  set U : Set (EuclideanSpace ℝ (Fin 2)) := scale ⁻¹' ball 0 R
  have hU : IsOpen U := isOpen_ball.preimage scale.continuous
  set k : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x => iota.symm (g (scale x))
  obtain ⟨H, hH⟩ := exists_diffeomorph_eqOn_closedBall (h := k) hU
    (fun x hx => mem_ball_zero_iff.2 (by
      rw [hscale]
      exact (mul_le_of_le_one_right hr.le (mem_closedBall_zero_iff.1 hx)).trans_lt hrR))
    (iota.symm.contDiff.comp_contDiffOn (hg.comp scale.contDiff.contDiffOn fun x hx => hx))
    (fun x hx y hy hxy => scale.injective (hinj hx hy (iota.symm.injective hxy)))
    (fun x hx => by
      have h1 : HasFDerivAt g (fderiv ℝ g (scale x)) (scale x) :=
        ((hg.contDiffAt (isOpen_ball.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
      rw [show fderiv ℝ k x = _ from
        (iota.symm.hasFDerivAt.comp x (h1.comp x scale.hasFDerivAt)).fderiv]
      exact iota.symm.injective.comp ((hd _ hx).comp scale.injective))
  refine ⟨(scale.symm.toDiffeomorph.trans H).trans iota.toDiffeomorph, fun v hv => ?_⟩
  have hx : scale.symm v ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    rw [mem_closedBall_zero_iff]
    have := hscale (scale.symm v)
    rw [scale.apply_symm_apply] at this
    nlinarith [mem_closedBall_zero_iff.1 hv]
  show iota (H (scale.symm v)) = g v
  rw [hH.self_of_nhdsSet _ hx]
  simp [k]

end Canon.PlaneCurves

end
