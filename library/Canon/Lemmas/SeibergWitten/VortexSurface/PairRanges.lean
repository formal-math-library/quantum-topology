/-
Dense ranges of operators on paths that belong to the linearised equations.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.PairOperators

/-!
# Dense ranges of operators on paths

The operator `1 + b R` on paths is the linearised equation at a pair of a one-form and a spinor, and
its adjoint is the formal adjoint. We show that test fields are dense, and so are the values of the
adjoint of `R`.

## Main results

* `SeibergWitten.VortexSurface.IsPairOperator.denseRange_adjoint`
* `SeibergWitten.VortexSurface.IsPairOperator.dense_testFields`
-/

open ContinuousLinearMap (adjoint)
open Manifold MeasureTheory MonopoleFloer FurtherProofs.InstantonKnot FurtherProofs.MonopoleKnot
open Set
open scoped BoundedContinuousFunction ContDiff Quaternion RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] {ι : (ℝ → Y → SpinorPair) → SquarePaths H}
  {R : SquarePaths H →L[ℝ] SquarePaths H} {b : ℝ →ᵇ H →L[ℝ] H} {A φ : ℝ → Y → ℍ[ℝ]}
  (h : IsPairOperator he u ι R b A φ)
  (hι : ∀ V V', IsTestField univ V → IsTestField univ V' →
    ⟪ι V, ι V'⟫ = ∫ p : ℝ × Y, ⟪V p.1 p.2, V' p.1 p.2⟫ ∂(volume.prod (frameVolume e)))

include h hι

/-- **The adjoint of `R` has dense range**: solutions of the equation are determined by `R`. -/
theorem IsPairOperator.denseRange_adjoint : DenseRange (adjoint R) := by
  have h0 : IsTestField univ fun (_ : ℝ) (_ : Y) => (0 : SpinorPair) :=
    ⟨contMDiff_const, .zero, subset_univ _⟩
  have h1 : ι (fun _ _ => 0) = 0 := by
    rw [← inner_self_eq_zero (𝕜 := ℝ), hι _ _ h0 h0]
    simp
  have h2 : LinearMap.ker R.toLinearMap = ⊥ := by
    refine LinearMap.ker_eq_bot'.2 fun f (hf : R f = 0) => ?_
    have h3 := h.apply_eq h0 (hf.trans h1.symm)
    have h4 : greenOperator R b f = f + FloerAnalysis.fibreMul volume 2 b (R f) := rfl
    have h5 : pathHessian he u 1 A φ (fun _ _ => 0) = fun _ _ => 0 := by
      ext1 t
      ext1 y
      have h5 := pathHessian_sub (he := he) (u := u) (s := 1) (A := A) (φ := φ) (t := t) (y := y)
        (V := fun _ _ => 0) (W := fun _ _ => 0) mdifferentiableAt_const mdifferentiableAt_const
      simpa using h5
    rwa [h4, hf, map_zero, add_zero, h5, h1] at h3
  have h3 : (adjoint R).rangeᗮ = ⊥ := by
    rw [ContinuousLinearMap.orthogonal_range, ContinuousLinearMap.adjoint_adjoint]
    exact h2
  exact Submodule.dense_iff_topologicalClosure_eq_top.2
    (Submodule.topologicalClosure_eq_top_iff.2 h3)

/-- **Test fields are dense.** -/
theorem IsPairOperator.dense_testFields : Dense {v | ∃ V, IsTestField univ V ∧ ι V = v} := by
  refine ((h.denseRange_adjoint hι).dense_image (adjoint R).continuous h.dense_adjoint).mono ?_
  rintro _ ⟨f, ⟨V, hV, hf⟩, rfl⟩
  exact ⟨V, hV, hf.symm⟩

end SeibergWitten.VortexSurface
