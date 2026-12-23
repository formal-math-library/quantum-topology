/-
Rotations of the circle by an angle that is only once continuously differentiable in time.
-/
import Canon.Lemmas.Knot.NonSmoothCurve
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# A family of rotations that is `C¹` and not smooth in time

The circle is turned at time `t` by the angle `Knot.roughHeight t = sin t * |sin t|`.  Every stage
is a diffeomorphism and the stage `0` is the identity, but the family is only `C¹` in time.

* `Manifold.roughTurn`: the family.
* `Manifold.contMDiff_one_roughTurn`, `Manifold.roughTurn_zero`,
  `Manifold.not_contMDiff_roughTurn`: it is `C¹`, starts at the identity and is not smooth.
-/

open scoped Manifold ContDiff ComplexConjugate

namespace Manifold

/-- The rotation of the circle by the angle `Knot.roughHeight t`. -/
noncomputable def roughTurn (t : ℝ) : Circle ≃ₘ⟮𝓡 1, 𝓡 1⟯ Circle where
  toFun z := Circle.exp (Knot.roughHeight t) * z
  invFun z := (Circle.exp (Knot.roughHeight t))⁻¹ * z
  left_inv z := by simp
  right_inv z := by simp
  contMDiff_toFun := contMDiff_const.mul contMDiff_id
  contMDiff_invFun := contMDiff_const.mul contMDiff_id

/-- The rotations are continuously differentiable in time and point. -/
theorem contMDiff_one_roughTurn :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) (𝓡 1) 1 (fun p : ℝ × Circle => roughTurn p.1 p.2) :=
  ((contMDiff_circleExp.comp Knot.contDiff_one_roughHeight.contMDiff).comp contMDiff_fst).mul
    contMDiff_snd

/-- The rotations start at the identity. -/
theorem roughTurn_zero : roughTurn 0 = Diffeomorph.refl (𝓡 1) Circle ∞ :=
  Diffeomorph.ext fun z => by
    change Circle.exp (Knot.roughHeight 0) * z = z
    simp [Knot.roughHeight]

/-- The rotations are not smooth in time and point. -/
theorem not_contMDiff_roughTurn :
    ¬ ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) (𝓡 1) ∞ (fun p : ℝ × Circle => roughTurn p.1 p.2) := by
  intro h
  set f : ℝ → ℂ := fun t => Complex.exp (Knot.roughHeight t * Complex.I) with hfdef
  have hf : ContDiff ℝ ∞ f := by
    rw [← contMDiff_iff_contDiff]
    have : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨Complex.finrank_real_complex⟩
    refine ((contMDiff_coe_sphere (E := ℂ) (n := 1)).comp
      (h.comp (contMDiff_id.prodMk (contMDiff_const (c := (1 : Circle)))))).congr fun t => ?_
    change f t = ((Circle.exp (Knot.roughHeight t) * 1 : Circle) : ℂ)
    simp [f, Circle.coe_exp]
  have hderiv : ∀ t, (deriv f t * conj (f t)).im = deriv Knot.roughHeight t := fun t => by
    have hd : HasDerivAt f (f t * ((deriv Knot.roughHeight t : ℝ) * Complex.I)) t :=
      (((Knot.hasDerivAt_roughHeight t).differentiableAt.hasDerivAt.ofReal_comp).mul_const
        Complex.I).cexp
    have hunit : f t * conj (f t) = 1 := by
      rw [Complex.mul_conj']
      simp [f, Complex.norm_exp_ofReal_mul_I]
    rw [hd.deriv, mul_right_comm, hunit, one_mul]
    simp
  have hf₂ : ContDiff ℝ (1 + 1) f := hf.of_le (WithTop.coe_le_coe.2 le_top)
  have hd₁ : ContDiff ℝ 1 (deriv f) := (contDiff_succ_iff_deriv.1 hf₂).2.2
  have hr : ContDiff ℝ 1 (deriv Knot.roughHeight) := by
    rw [← funext hderiv]
    exact Complex.imCLM.contDiff.comp (hd₁.mul (Complex.conjCLE.contDiff.comp
      (hf.of_le (WithTop.coe_le_coe.2 le_top))))
  exact Knot.not_differentiableAt_deriv_roughHeight ((hr.differentiable (by norm_num)) 0)

end Manifold
