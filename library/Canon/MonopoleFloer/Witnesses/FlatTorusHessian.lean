/-
Non-degenerate reducible critical points on the flat three-torus.
-/
import Canon.MonopoleFloer.CriticalPoint
import Canon.Lemmas.MonopoleFloer.FlatTorusReducible

/-!
# Non-degenerate reducible critical points on the flat three-torus

At the reducible point with constant spinor `p`, where `i p i = s p`, the perturbed vector field
vanishes, and for `0 < |μ| < π` only the tangents of the gauge orbit are sent by its derivative
to tangents of the orbit.

* `MonopoleFloer.isCriticalPoint_constantPoint`, `MonopoleFloer.isNondegenerate_constantPoint`.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold Manifold.FlatTorus MeasureTheory SeibergWitten

noncomputable section

namespace MonopoleFloer

/-- A constant unit eigenspinor gives a critical point on the blow-up. -/
theorem isCriticalPoint_constantPoint (μ s : ℝ) {p : ℍ[ℝ]} (hp : ‖p‖ = 1)
    (hs : unitI * p * unitI = s • p) :
    IsCriticalPoint isLocalFrameOn_torus (torusFrame 0) (torusPerturbation μ)
      (constantPoint p) :=
  ⟨isConfiguration_constantPoint hp, blownGradient_constantPoint μ s hp hs⟩

/-- The derivative of the vector field at the constant point is the derivative along lines. -/
theorem hessian_constantPoint (μ : ℝ) (p : ℍ[ℝ]) (v : Tangent (FlatTorus 3)) :
    hessian isLocalFrameOn_torus (torusFrame 0) (torusPerturbation μ) (constantPoint p) v =
      lineDerivative μ p v :=
  rfl

/-- **Non-degenerate reducible critical points on the flat torus.**  For `0 < |μ| < π` the
constant point of an eigenspinor `p` of `ψ ↦ i ψ i` whose eigenspace is the complex line of `p` is
a non-degenerate critical point for the perturbation `torusPerturbation μ`. -/
theorem isNondegenerate_constantPoint {μ σ : ℝ} (hμ0 : μ ≠ 0) (hμ : |μ| < Real.pi)
    (hσ2 : σ ^ 2 = 1) {p : ℍ[ℝ]} (hp : ‖p‖ = 1) (hσ : unitI * p * unitI = σ • p)
    (hspan : ∀ m, unitI * m * unitI = σ • m → ∃ α β : ℝ, m = α • p + β • -(p * unitI)) :
    IsNondegenerate isLocalFrameOn_torus (torusFrame 0) (torusPerturbation μ)
      (constantPoint p) := by
  refine ⟨isCriticalPoint_constantPoint μ σ hp hσ, fun v ⟨hv, ho⟩ ⟨f, hf, hHf⟩ => ?_⟩
  rw [frameVolume_torusFrame_eq_haar] at ho
  exact exists_eq_gaugeDirection_of_lineDerivative hμ0 hμ hσ2 hp hσ hspan hv ho hf hHf

end MonopoleFloer
