/-
Twists of the cylinder whose supports run off to infinity.
-/
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Twists running off to infinity

On the cylinder `S¹ × ℝ` the twist at time `t` turns the circle at height `x` by the angle
`π · t² / (1 + t²) · b (x - t)`, with `b` a bump function at `0`.  Each stage moves the points of
a compact band about height `t` only, but no compact subset carries all the stages.

* `Manifold.movingTwist`: the family.
* `Manifold.contMDiff_movingTwist`, `Manifold.movingTwist_zero`,
  `Manifold.movingTwist_eq_self`, `Manifold.movingTwist_ne_self`: it is smooth, starts at the
  identity, the stage `t` fixes the points at distance at least `2` from height `t`, and for
  `t ≠ 0` it moves the points at height `t`.
-/

open scoped Manifold ContDiff
open Real

namespace Manifold

/-- The bump function of the moving twist. -/
noncomputable def twistBump : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩

/-- The angle by which the moving twist turns the circle at height `x` at time `t`. -/
noncomputable def movingTwistAngle (t x : ℝ) : ℝ :=
  π * (t ^ 2 / (1 + t ^ 2)) * twistBump (x - t)

/-- The angle of the moving twist is smooth in time and height. -/
theorem contDiff_movingTwistAngle : ContDiff ℝ ∞ fun p : ℝ × ℝ => movingTwistAngle p.1 p.2 :=
  (contDiff_const.mul ((contDiff_fst.pow 2).div (contDiff_const.add (contDiff_fst.pow 2))
    fun p => by positivity)).mul
    (twistBump.contDiff.comp
      (contDiff_snd.sub contDiff_fst))

/-- The moving twist of the cylinder `S¹ × ℝ` at time `t`. -/
noncomputable def movingTwist (t : ℝ) :
    (Circle × ℝ) ≃ₘ⟮(𝓡 1).prod 𝓘(ℝ, ℝ), (𝓡 1).prod 𝓘(ℝ, ℝ)⟯ (Circle × ℝ) where
  toFun p := (Circle.exp (movingTwistAngle t p.2) * p.1, p.2)
  invFun p := (Circle.exp (-movingTwistAngle t p.2) * p.1, p.2)
  left_inv p := by simp [Circle.exp_neg]
  right_inv p := by simp [Circle.exp_neg]
  contMDiff_toFun :=
    ((contMDiff_circleExp.comp ((contDiff_movingTwistAngle.comp
      (contDiff_const.prodMk contDiff_id)).contMDiff.comp contMDiff_snd)).mul
        contMDiff_fst).prodMk contMDiff_snd
  contMDiff_invFun :=
    ((contMDiff_circleExp.comp (((contDiff_movingTwistAngle.comp
      (contDiff_const.prodMk contDiff_id)).neg).contMDiff.comp contMDiff_snd)).mul
        contMDiff_fst).prodMk contMDiff_snd

/-- The moving twist at a point. -/
theorem movingTwist_apply (t : ℝ) (p : Circle × ℝ) :
    movingTwist t p = (Circle.exp (movingTwistAngle t p.2) * p.1, p.2) :=
  rfl

/-- The moving twist is smooth in time and point. -/
theorem contMDiff_movingTwist :
    ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡 1).prod 𝓘(ℝ, ℝ))) ((𝓡 1).prod 𝓘(ℝ, ℝ)) ∞
      (fun p : ℝ × Circle × ℝ => movingTwist p.1 p.2) := by
  have hpair : ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡 1).prod 𝓘(ℝ, ℝ))) 𝓘(ℝ, ℝ × ℝ) ∞
      (fun p : ℝ × Circle × ℝ => (p.1, p.2.2)) :=
    contMDiff_fst.prodMk_space (contMDiff_snd.comp contMDiff_snd)
  exact ((contMDiff_circleExp.comp (contDiff_movingTwistAngle.contMDiff.comp hpair)).mul
    (contMDiff_fst.comp contMDiff_snd)).prodMk (contMDiff_snd.comp contMDiff_snd)

/-- The moving twist starts at the identity. -/
theorem movingTwist_zero :
    movingTwist 0 = Diffeomorph.refl ((𝓡 1).prod 𝓘(ℝ, ℝ)) (Circle × ℝ) ∞ := by
  refine Diffeomorph.ext fun p => ?_
  simp [movingTwist_apply, movingTwistAngle]

/-- At time `t` the moving twist fixes the points at distance at least `2` from height `t`. -/
theorem movingTwist_eq_self {t : ℝ} {p : Circle × ℝ} (h : 2 ≤ |p.2 - t|) :
    movingTwist t p = p := by
  have h0 : twistBump (p.2 - t) = 0 :=
    ContDiffBump.zero_of_le_dist _ (by simpa [twistBump, Real.dist_eq] using h)
  simp [movingTwist_apply, movingTwistAngle, h0]

/-- For `t ≠ 0` the moving twist at time `t` moves the points at height `t`. -/
theorem movingTwist_ne_self {t : ℝ} (ht : t ≠ 0) (z : Circle) :
    movingTwist t (z, t) ≠ (z, t) := by
  intro h
  have h1 : Circle.exp (movingTwistAngle t t) = 1 := by
    have h2 : Circle.exp (movingTwistAngle t t) * z = z := congrArg Prod.fst h
    exact mul_eq_right.1 h2
  have hb : movingTwistAngle t t = π * (t ^ 2 / (1 + t ^ 2)) := by
    have h0 : twistBump (t - t) = 1 :=
      ContDiffBump.one_of_mem_closedBall _ (by simp [twistBump])
    rw [movingTwistAngle, h0, mul_one]
  obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 (h1.trans Circle.exp_zero.symm)
  rw [hb] at hn
  have hq0 : 0 < t ^ 2 / (1 + t ^ 2) := by positivity
  have hq1 : t ^ 2 / (1 + t ^ 2) < 1 := (div_lt_one (by positivity)).2 (by linarith)
  have hq : t ^ 2 / (1 + t ^ 2) = ((2 * n : ℤ) : ℝ) := by
    push_cast
    exact mul_left_cancel₀ Real.pi_ne_zero (by linarith)
  have hlo : (0 : ℤ) < 2 * n := by exact_mod_cast (by linarith : (0 : ℝ) < ((2 * n : ℤ) : ℝ))
  have hhi : (2 : ℤ) * n < 1 := by exact_mod_cast (by linarith : (((2 * n : ℤ)) : ℝ) < 1)
  omega

end Manifold
