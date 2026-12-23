/-
Vector fields on the unit circle which are constant multiples of the velocity of `t ↦ exp (i t)`.
-/
import Canon.Lemmas.Manifold.ImmersionCriterion
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# The velocity field of the circle

The curve `Circle.exp : t ↦ exp (i t)` runs counterclockwise around the unit circle.  Its velocity
at time `s` is the tangent vector `mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp s 1` of the circle at the
point `Circle.exp s`.  This file shows that a vector field `V` on the circle with
`V (exp (i s)) = c • (velocity at time s)` for a constant `c` is continuous, and vanishes nowhere
when `c ≠ 0`; and it computes the velocity of the curves `t ↦ exp (i s) * exp (i c t)`.
-/

open Set Function
open scoped Topology ContDiff Manifold Real

noncomputable section

namespace Manifold

/-- Two points of a tangent bundle are equal when their base points and their vectors, read in
the model vector space, are equal. -/
theorem tangentBundle_mk_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {x y : M} (h : x = y) {u v : E}
    (huv : u = v) : (⟨x, u⟩ : TangentBundle I M) = ⟨y, v⟩ := by
  subst h
  subst huv
  rfl

/-- The velocity at time `s` of the curve `t ↦ exp (i t)` on the unit circle, read in the model
vector space of the circle. -/
def circleExpVelocity (s : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp s (1 : ℝ)

/-- The curve `t ↦ exp (i t)` on the unit circle is differentiable. -/
theorem mdifferentiableAt_circleExp (s : ℝ) : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp s :=
  (contMDiff_circleExp (m := 1)).mdifferentiableAt one_ne_zero

/-- The differential of `t ↦ exp (i t)` at time `s` multiplies by the velocity. -/
theorem mfderiv_circleExp_apply (s c : ℝ) :
    (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp s c : EuclideanSpace ℝ (Fin 1)) =
      c • circleExpVelocity s := by
  have h : (c : ℝ) = c • (1 : ℝ) := by simp
  conv_lhs => rw [h]
  exact map_smul (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp s) c (1 : ℝ)

/-- The velocity of `t ↦ exp (i t)` vanishes at no time. -/
theorem circleExpVelocity_ne_zero (s : ℝ) : circleExpVelocity s ≠ 0 := by
  intro h
  apply mfderiv_circleExp_ne_zero s
  refine ContinuousLinearMap.ext fun (c : ℝ) => ?_
  have h1 := mfderiv_circleExp_apply s c
  exact h1.trans ((congrArg (fun v : EuclideanSpace ℝ (Fin 1) => c • v) h).trans (smul_zero c))

/-- The velocity at time `0` of the curve `t ↦ exp (i s) * exp (i c t)` is `c` times the velocity
of `t ↦ exp (i t)` at time `s`. -/
theorem mfderiv_circleExp_mul_circleExp (s c : ℝ) :
    (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) (fun t : ℝ => Circle.exp s * Circle.exp (c * t)) 0 (1 : ℝ) :
      EuclideanSpace ℝ (Fin 1)) = c • circleExpVelocity s := by
  have hfun : (fun t : ℝ => Circle.exp s * Circle.exp (c * t)) =
      Circle.exp ∘ fun t : ℝ => s + c * t := by
    funext t
    simp [Circle.exp_add]
  have hlin : HasDerivAt (fun t : ℝ => s + c * t) c 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul c).const_add s
  have hlin' : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => s + c * t) 0
      (ContinuousLinearMap.toSpanSingleton ℝ c) := hlin.hasFDerivAt.hasMFDerivAt
  have h0 : (fun t : ℝ => s + c * t) 0 = s := by simp
  have hexp : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp ((fun t : ℝ => s + c * t) 0)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp s) := by
    rw [h0]
    exact (mdifferentiableAt_circleExp s).hasMFDerivAt
  rw [hfun, (hexp.comp 0 hlin').mfderiv]
  change (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp s
    (ContinuousLinearMap.toSpanSingleton ℝ c (1 : ℝ)) : EuclideanSpace ℝ (Fin 1)) = _
  rw [ContinuousLinearMap.toSpanSingleton_apply, one_smul]
  exact mfderiv_circleExp_apply s c

/-- A vector field `V` on the circle with `V (exp (i s)) = c • (velocity of exp at time s)` for
all `s` is a continuous section of the tangent bundle.  The vectors are read in the model vector
space. -/
theorem continuous_circle_vectorField {V : Circle → EuclideanSpace ℝ (Fin 1)} {c : ℝ}
    (hV : ∀ s : ℝ, V (Circle.exp s) = c • circleExpVelocity s) :
    Continuous fun x : Circle => (⟨x, V x⟩ : TangentBundle (𝓡 1) Circle) := by
  refine continuous_iff_continuousAt.2 fun z₀ => ?_
  have hσ : ContinuousAt (circleSection z₀) z₀ :=
    (contMDiffAt_circleSection (n := 0) z₀).continuousAt
  have hfun : (fun x : Circle => (⟨x, V x⟩ : TangentBundle (𝓡 1) Circle)) =
      fun x => tangentMap 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp
        ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ)).symm (circleSection z₀ x, c)) := by
    funext x
    refine tangentBundle_mk_eq (𝓡 1) (circleExp_circleSection z₀ x).symm ?_
    have h1 := hV (circleSection z₀ x)
    rw [circleExp_circleSection] at h1
    exact h1.trans (mfderiv_circleExp_apply (circleSection z₀ x) c).symm
  rw [hfun]
  exact ((contMDiff_circleExp (m := 1)).continuous_tangentMap le_rfl).continuousAt.comp
    ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ)).symm.continuous.continuousAt.comp
      (hσ.prodMk continuousAt_const))

/-- A vector field `V` on the circle with `V (exp (i s)) = c • (velocity of exp at time s)` for
all `s`, where `c ≠ 0`, vanishes nowhere. -/
theorem circle_vectorField_ne_zero {V : Circle → EuclideanSpace ℝ (Fin 1)} {c : ℝ} (hc : c ≠ 0)
    (hV : ∀ s : ℝ, V (Circle.exp s) = c • circleExpVelocity s) (x : Circle) : V x ≠ 0 := by
  obtain ⟨s, rfl⟩ := Circle.exp_surjective x
  rw [hV s]
  exact smul_ne_zero hc (circleExpVelocity_ne_zero s)

end Manifold
