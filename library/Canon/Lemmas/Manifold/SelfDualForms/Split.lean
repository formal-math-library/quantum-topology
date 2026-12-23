/-
Self-dual and anti-self-dual parts of harmonic two-forms.
-/
import Canon.Lemmas.Manifold.HodgeDecomposition.Signature

/-!
# The positive index is the dimension of the closed self-dual forms

The closed self-dual and anti-self-dual forms are a positive and a negative space spanning the
closed two-forms modulo exact ones: the closed self-dual forms have the dimension of the positive
index of the cup pairing.

## Main results

* `Manifold.sigPos_eq_finrank_closedSelfDualForms`: the closed self-dual
  forms have the dimension of the positive index.
-/

open AlgebraicTopology Module
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) X] [IsManifold (𝓡 4) ∞ X]
  (g : Bundle.ContMDiffRiemannianMetric (𝓡 4) ∞ (EuclideanSpace ℝ (Fin 4))
    (fun x : X => TangentSpace (𝓡 4) x))
  (o : Orientation (𝓡 4) X)

/-- **`b⁺` is the dimension of the closed self-dual forms.** -/
theorem sigPos_eq_finrank_closedSelfDualForms [IsManifold (𝓡 4) 1 X] [Nonempty X]
    {z : singularChain X 4} (hz : IsFundamentalCycle o z)
    {Q : QuadraticForm ℝ (relativeCohomology ℝ X ℝ ((𝓡 4).boundary X) 2)}
    (hQ : ∀ φ : relativeCocycles ℝ X ℝ ((𝓡 4).boundary X) 2, Q (Submodule.Quotient.mk φ) =
      Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℝ ℝ) 2 2 φ.1 φ.1) z) :
    sigPos Q = finrank ℝ (closedSelfDualForms g o) := by
  have hP := fun α (h : α ∈ closedSelfDualForms g o) => (mem_closedSelfDualForms_iff g o).1 h
  have hN := fun α (h : α ∈ closedAntiSelfDualForms g o) =>
    (mem_closedAntiSelfDualForms_iff g o).1 h
  have := finiteDimensional_closedSelfDualForms g o
  have := finiteDimensional_closedAntiSelfDualForms g o
  exact (CechDeRham.sigPos_sigNeg_eq_finrank o hz hQ (closedSelfDualForms g o)
    (closedAntiSelfDualForms g o) (fun α hα => ⟨(hP α hα).1, (hP α hα).2.2⟩)
    (fun α hα => ⟨(hN α hα).1, (hN α hα).2.2⟩)
    (fun α hα h0 => integral_wedgeForms_self_pos g o (hP α hα).1 (hP α hα).2.1 h0)
    (fun α hα h0 => integral_wedgeForms_self_neg g o (hN α hα).1 (hN α hα).2.1 h0)
    fun w hw hdw => exists_selfDual_add_antiSelfDual_add_exact g o hw hdw).1

end Manifold
