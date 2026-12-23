/-
A one-form on pairs of points that vanishes on the boundary of the configuration space.
-/
import Canon.Lemmas.Published5.PropagatorFamily.HillForms

/-!
# A one-form that vanishes on the boundary

The form `ψ(x) dψ(y) - ψ(y) dψ(x)` changes sign under the exchange of the points and vanishes on the
diagonal and where one point is at infinity.  So it extends by zero to the boundary of the
configuration space of the three-sphere.

## Main results

* `Published5.isTame_crossForm`: it extends by zero.
-/

open Set Manifold Manifold.PropagatorSanity Manifold3.KKT
open scoped ContDiff

noncomputable section

namespace Published5

open PropagatorWitnesses (end₃)
attribute [local instance] PropagatorWitnesses.chartedSpace PropagatorWitnesses.isManifold

/-- Three-space. -/
private abbrev E : Type := EuclideanSpace ℝ (Fin 3)

/-- The form changes sign under the exchange of the points. -/
theorem crossForm_swap (x y : S) (a b : E) :
    crossForm (y, x) ![((b, a) : E × E)] = -crossForm (x, y) ![((a, b) : E × E)] := by
  rw [crossForm_apply, crossForm_apply]
  ring

/-- The form extends by zero to the boundary. -/
theorem isTame_crossForm : IsTame end₃ 1 crossForm := by
  have hp : ∀ {f : S → S × S} {x : S} {v : E} {w : E × E}, (mfderiv (𝓡 3) ((𝓡 3).prod (𝓡 3)) f x v :
      E × E) = w → pullback (𝓡 3) ((𝓡 3).prod (𝓡 3)) f crossForm x ![v] = crossForm (f x) ![w] :=
    fun {f x v w} h => (pullback_apply f crossForm x ![v]).trans
      (congrArg (crossForm (f x)) (funext fun i => by fin_cases i; exact h))
  have h1 : ∀ {x : S} (A : TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ),
      (∀ v : E, A ![v] = 0) → A = 0 := fun A hA => ContinuousAlternatingMap.ext fun v =>
    (congrArg A (funext fun i => by fin_cases i; rfl)).trans (hA (v 0))
  refine isTame_of_isSmoothForm sphereFrame_isStandardAtInfinity isSmoothForm_crossForm ?_ ?_ ?_
  · funext p
    refine ContinuousAlternatingMap.ext fun v => (pullback_swap_apply crossForm p v).trans ?_
    refine (congrArg (crossForm p.swap) (funext fun i => ?_)).trans
      ((crossForm_swap p.1 p.2 (v 0).1 (v 0).2).trans
        (congrArg (fun w => -crossForm p w) (funext fun i => ?_)))
    · fin_cases i; rfl
    · fin_cases i; rfl
  · funext y
    refine h1 _ fun v => (hp (w := (0, v)) ?_).trans ?_
    · exact congrArg (fun L : E →L[ℝ] E × E => L v)
        ((hasMFDerivAt_const (end₃ 0) y).prodMk (hasMFDerivAt_id y)).mfderiv
    · have h0 : hill (end₃ 0) = 0 := hill_end₃ (by simp)
      have h2 : slope (end₃ 0) 0 = 0 := map_zero (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) hill (end₃ 0))
      exact (crossForm_apply _ _).trans (by simp only [h0, h2, zero_mul, mul_zero, sub_zero])
  · funext x
    refine h1 _ fun v => (hp (w := (v, v)) ?_).trans ?_
    · exact congrArg (fun L : E →L[ℝ] E × E => L v)
        ((hasMFDerivAt_id x).prodMk (hasMFDerivAt_id x)).mfderiv
    · exact (crossForm_apply _ _).trans (sub_self _)

end Published5
