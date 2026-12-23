import Canon.Lemmas.Port.Notions.Manifold.StandardOrientation
import Canon.Lemmas.Port.Notions.Manifold.Oriented
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# The oriented circle

The unit circle of the complex plane is a closed one-manifold. It is oriented counter-clockwise:
the velocity of `t ↦ z * exp (i t)` is a positive tangent vector at every point `z`.

## Main definitions

* `Port.TQFT.circleOrientation`: the counter-clockwise orientation of the circle.
* `Port.TQFT.circle`: the oriented circle as a closed oriented one-manifold.
-/

noncomputable section

open Module Filter
open scoped Manifold ContDiff Topology

namespace Port.TQFT

/-- The linear map taking `1` to the velocity at `t = 0` of the curve `t ↦ z * exp (i t)`. -/
def circleVelocity (z : Circle) : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
  differential 𝓘(ℝ, ℝ) (𝓡 1) (fun t : ℝ => z * Circle.exp t) 0

theorem contMDiff_mul_circleExp {m : ℕ∞ω} (z : Circle) :
    ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) m fun t : ℝ => z * Circle.exp t :=
  contMDiff_const.mul contMDiff_circleExp

theorem circleVelocity_injective (z : Circle) : Function.Injective (circleVelocity z) := by
  refine (injective_iff_map_eq_zero _).2 fun s hs => ?_
  have : Fact (finrank ℝ ℂ = 1 + 1) := finrank_real_complex_fact'
  have h1 := ((contMDiff_coe_sphere (E := ℂ) (n := 1) (m := 1)) (z * Circle.exp 0)
    ).mdifferentiableAt one_ne_zero
  have hc := (h1.hasMFDerivAt.comp (0 : ℝ)
    ((contMDiff_mul_circleExp (m := 1) z) 0 |>.mdifferentiableAt one_ne_zero).hasMFDerivAt).mfderiv
  have hd : HasDerivAt (fun t : ℝ => ((z * Circle.exp t : Circle) : ℂ))
      ((z : ℂ) * Complex.I) 0 := by
    have := ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const Complex.I).cexp.const_mul
      (z : ℂ)
    simpa [Circle.coe_exp] using this
  have hs' : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (fun t : ℝ => ((z * Circle.exp t : Circle) : ℂ)) 0 s = 0 := by
    refine (DFunLike.congr_fun hc s).trans ?_
    exact (congrArg (mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (fun w : Circle => (w : ℂ)) (z * Circle.exp 0)) hs).trans
      (map_zero _)
  rw [mfderiv_eq_fderiv, hd.hasFDerivAt.fderiv] at hs'
  have h' : s • ((z : ℂ) * Complex.I) = 0 := hs'
  exact (smul_eq_zero.1 h').resolve_right (mul_ne_zero z.coe_ne_zero Complex.I_ne_zero)

/-- The velocity map as a linear isomorphism. -/
def circleVelocityEquiv (z : Circle) : ℝ ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 1) :=
  LinearEquiv.ofBijective (circleVelocity z).toLinearMap
    ⟨circleVelocity_injective z, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by simp)).1 (circleVelocity_injective z)⟩

theorem differential_circleExp (t : ℝ) :
    differential 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp t = circleVelocity (Circle.exp t) := by
  have hf : (fun s : ℝ => Circle.exp t * Circle.exp s) = Circle.exp ∘ fun s : ℝ => t + s :=
    funext fun s => (Circle.exp_add t s).symm
  have hshift : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ => t + s) 0 :=
    ((differentiableAt_id).const_add t).mdifferentiableAt
  have h := mfderiv_comp (I'' := 𝓡 1) (0 : ℝ) (g := Circle.exp)
    ((contMDiff_circleExp (m := 1)) _ |>.mdifferentiableAt one_ne_zero) hshift
  have hs : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ => t + s) 0 = ContinuousLinearMap.id ℝ ℝ := by
    rw [mfderiv_eq_fderiv, fderiv_const_add]
    exact fderiv_id
  rw [hs, ← hf] at h
  refine ContinuousLinearMap.ext fun v => ?_
  refine Eq.trans ?_ (DFunLike.congr_fun h v).symm
  show differential 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp t v =
    differential 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp (t + 0) v
  rw [add_zero]

/-- The counter-clockwise orientation of the unit circle in the complex plane: at each `z` the
velocity at `t = 0` of `t ↦ z * exp (i t)` is positive.

-/
def circleOrientation : ManifoldOrientation (𝓡 1) Circle :=
  ManifoldOrientation.ofMap
    (fun z => pushOrientation (circleVelocityEquiv z) (ManifoldOrientation.real.orient 0))
    fun z => by
      obtain ⟨t, ht⟩ : ∃ t, Circle.exp t = z := Circle.exp_surjective z
      refine ⟨ManifoldOrientation.real, Circle.exp, t, ht, contMDiff_circleExp t,
        (isLocalHomeomorph_circleExp.map_nhds_eq t).ge, .of_forall fun y => ?_⟩
      rw [differential_circleExp]
      exact preservesOrientation_push (circleVelocityEquiv (Circle.exp y)) _

/-- The unit circle of the complex plane, oriented counter-clockwise, as a closed oriented
one-manifold.

-/
@[reducible]
def circle : ClosedOrientedManifold 1 where
  carrier := Circle
  orientation := circleOrientation

/-- The exponential covering preserves orientation. -/
theorem isOrientationPreserving_circleExp :
    IsOrientationPreserving ManifoldOrientation.real circleOrientation Circle.exp := fun t => by
  rw [differential_circleExp]
  exact preservesOrientation_push (circleVelocityEquiv (Circle.exp t)) _

end Port.TQFT
