/-
The extended Hessian of monopoles and the linearised flow equation.
-/
import Canon.Lemmas.MonopoleFloer.BlownUp.TangentFlow
import Canon.Lemmas.MonopoleFloer.Signs.PathOperator
import Canon.Lemmas.FurtherProofs.MonopoleKnot.BlowDown.LinearFlow

/-!
# The extended Hessian along a trajectory

## Main results

* `MonopoleFloer.extendedTimeDeriv_add_extendedHessian_eq_zero_iff`: the derivative in time plus the
  extended Hessian is the linearised flow equation with gauge fixing.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory FurtherProofs.MonopoleKnot

noncomputable section

namespace MonopoleFloer

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  [MeasurableSpace Y] [BorelSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y}

/-- **`d/dt + K` is the linearised flow equation with gauge fixing.**  Let `(ξ, b, Φ)` be a path of
triples along a trajectory of the blow-up.  It lies in the kernel of `d/dt` plus the extended
Hessian exactly when the variations `(b, t, η)` which the pairs `(b, Φ)` hold solve the linearised
flow equation with the gauge action of `ξ`, and `ξ` changes by minus their gauge fixing. -/
theorem extendedTimeDeriv_add_extendedHessian_eq_zero_iff
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)
    {γ : ℝ → BlownUp Y} (hγ : IsSmoothTangentPath (coordinates γ))
    (hc : ∀ t, IsConfiguration e (γ t))
    (hf : ∀ t, tangentTimeDeriv (coordinates γ) t = -blownGradient he u q (γ t))
    {w : ExtendedPath Y} (hw : ∀ t, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (w t).1)
    (hw' : IsSmoothFamily fun t => (w t).2) (t : ℝ) :
    extendedTimeDeriv w t + extendedHessian he u q (γ t) (w t) = 0 ↔
      (∀ y, deriv (fun s => (w s).1 y) t + gaugeFixing he u (γ t) (w t).2 y = 0) ∧
        linearisedFlow he u q γ (fun s => toTangent e (γ s) (w s).2) t +
          gaugeDirection he u (γ t) (w t).1 = 0 := by
  have hv := (isTangentAlong_of_isSmoothFamily he hγ hc hw').linearisedFlow hu hu0 hq hγ hc hf
  have h1 := isTangent_add_smul he (hc t) (hv.2 t) (w := gaugeDirection he u (γ t) (w t).1)
    ⟨isSmoothField_gaugeDirection he (SeibergWitten.contMDiff_direction he u hu hu0) (hc t).1
      (hw t), integral_inner_gaugeDirection _ _⟩ 1
  rw [one_smul] at h1
  have h2 : pathOperator he u q γ (fun _ => 0) w t =
      extendedTimeDeriv w t + extendedHessian he u q (γ t) (w t) := by
    simp [pathOperator, deformedHessian]
  rw [← h2, pathOperator_apply he hγ hc hw' hf t]
  dsimp only
  rw [Prod.mk_eq_zero, funext_iff]
  refine and_congr_right' ⟨fun h => ?_, fun h => ?_⟩
  · rw [← toTangent_of_isTangent he (hc t) h1, h]
    simp [toTangent, Pi.zero_def]
  · rw [h]
    simp [Pi.zero_def]

end MonopoleFloer
