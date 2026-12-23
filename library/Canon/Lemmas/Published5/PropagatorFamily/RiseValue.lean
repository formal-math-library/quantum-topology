/-
A one-form on pairs of points where the first one is at infinity.
-/
import Canon.Lemmas.Published5.PropagatorFamily.FiniteFaces
import Canon.Lemmas.Published5.PropagatorFamily.HillForms

/-!
# A one-form where the first point is at infinity

Where the first point `x` is at infinity the form `dψ(y) - dψ(x)` is `dψ(y)`.

## Main results

* `Published5.pullback_riseForm_first`: its value on a displacement of the second point.
-/

open Set Filter Manifold Manifold.PropagatorSanity Manifold3.KKT
open scoped ContDiff

noncomputable section

namespace Published5

open PropagatorWitnesses (end₃)
attribute [local instance] PropagatorWitnesses.chartedSpace PropagatorWitnesses.isManifold

/-- Three-space. -/
private abbrev E : Type := EuclideanSpace ℝ (Fin 3)

/-- The value of `dψ(y) - dψ(x)` on a displacement of `y`, where `x` is at infinity in the direction
`u`. -/
theorem pullback_riseForm_first (y b : E) {u : E} (hu : u ≠ 0) :
    pullback 𝓘(ℝ, ℝ × E × E) ((𝓡 3).prod (𝓡 3)) (firstMap end₃ (y : S)) riseForm (0, u, y)
      ![(0, 0, b)] = slope (y : S) b := by
  set q : ℝ × E × E := (0, u, y)
  have hm := isPolarMap_first sphereFrame_isStandardAtInfinity (y : S)
  have hd := ((hm.smooth q ((hm.mem_iff q).1 (mem_firstDomain_coe y y hu)).1).mdifferentiableAt
    (by simp)).hasMFDerivAt
  have hc : HasFDerivAt (fun z : E => ((0, u, z) : ℝ × E × E))
      ((ContinuousLinearMap.inr ℝ ℝ (E × E)).comp (ContinuousLinearMap.inr ℝ E E)) y :=
    (hasFDerivAt_prodMk_right _ _).comp y (hasFDerivAt_prodMk_right _ _)
  have h₁ := HasMFDerivAt.comp (g := firstMap end₃ (y : S))
    (f := fun z : E => ((0, u, z) : ℝ × E × E)) y hd hc.hasMFDerivAt
  have h₂ : HasMFDerivAt 𝓘(ℝ, E) ((𝓡 3).prod (𝓡 3))
      (fun z : E => (end₃ ((0 : ℝ) • u), (z : S))) y _ :=
    (hasMFDerivAt_const (end₃ ((0 : ℝ) • u)) y).prodMk (PropagatorWitnesses.hasMFDerivAt_coe y)
  have h₃ : (mfderiv 𝓘(ℝ, ℝ × E × E) ((𝓡 3).prod (𝓡 3)) (firstMap end₃ (y : S)) q (0, 0, b) :
      E × E) = (0, b) := congrArg (fun L : E →L[ℝ] E × E => L b) (h₁.mfderiv.symm.trans h₂.mfderiv)
  refine (pullback_apply (firstMap end₃ (y : S)) riseForm q ![(0, 0, b)]).trans (Eq.trans
    (congrArg (riseForm (firstMap end₃ (y : S) q)) (funext fun i => ?_))
      ((riseForm_apply (firstMap end₃ (y : S) q) (0, b)).trans ?_))
  · fin_cases i
    exact h₃
  · exact (congrArg (slope (y : S) b - ·)
      (map_zero (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) hill _))).trans (sub_zero _)

end Published5
