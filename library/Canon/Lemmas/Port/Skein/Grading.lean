import Canon.Lemmas.Port.Notions.Skein.FramedLink
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Canon.Lemmas.Port.Analysis.SimpleZeros
import Canon.Lemmas.Port.Skein.CircleLift
import Canon.Lemmas.Port.Topology.LoopWinding
import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Canon.Lemmas.Port.Notions.Skein.SkeinModule
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-!
# The mod two grading of the skein module by a map to the circle

For a map `π` from the manifold to the circle, the parity of the total winding of a link under `π`
is unchanged by isotopy and by both skein relations. So at a parameter with `A + A⁻¹ = 1` the
sign of this parity is a linear form on the skein module.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter

namespace Port

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

namespace Skein

variable {o : ManifoldOrientation I M} {φ : EuclideanSpace ℝ (Fin 3) → M}

theorem IsPositiveEmbedding.bijective_mfderiv (hφ : IsPositiveEmbedding o φ)
    (p : EuclideanSpace ℝ (Fin 3)) : Function.Bijective (mfderiv (𝓡 3) I φ p) := by
  obtain ⟨-, -, h, hpos⟩ := hφ
  obtain ⟨f, -, -, hfv⟩ := hpos p
  have hli : LinearIndependent ℝ fun i =>
      differential (𝓡 3) I φ p (EuclideanSpace.single (Fin.cast h i) (1 : ℝ)) := by
    by_contra hdep
    exact hfv.ne' (f.map_linearDependent _ hdep)
  let D : EuclideanSpace ℝ (Fin 3) →L[ℝ] E := differential (𝓡 3) I φ p
  have hsurj : Function.Surjective D := by
    have htop := hli.span_eq_top_of_card_eq_finrank' (Fintype.card_fin _)
    intro y
    have hy : y ∈ LinearMap.range D.toLinearMap := by
      have : (⊤ : Submodule ℝ E) ≤ LinearMap.range D.toLinearMap := by
        rw [← htop, Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        exact ⟨_, rfl⟩
      exact this Submodule.mem_top
    exact hy
  exact ⟨(D.toLinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp [h])).2 hsurj,
    hsurj⟩

end Skein

end Port

end
