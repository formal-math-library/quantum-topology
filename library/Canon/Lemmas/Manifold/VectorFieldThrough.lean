import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
import Mathlib.Geometry.Manifold.VectorBundle.MDifferentiable
import Mathlib.Geometry.Manifold.VectorBundle.Tangent

/-!
# A smooth vector field through a given tangent vector

On a Hausdorff manifold modelled on a finite-dimensional space every tangent vector `v` at a
point `x₀` is the value at `x₀` of a globally smooth vector field: in the trivialization of the
tangent bundle at `x₀` take the field with constant coordinates, those of `v`, and multiply it by
a smooth bump function at `x₀`, whose support lies in the chart domain.

This is what turns a law stated for smooth vector fields, such as the definition of a curvature
tensor through `∇_X ∇_Y Z - ∇_Y ∇_X Z - ∇_[X,Y] Z`, into a statement on all tangent vectors.

## Main results

* `Manifold.exists_contMDiff_vectorField_apply_eq`: a smooth vector field `X` with `X x₀ = v`.
-/

open Bundle
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- On a Hausdorff manifold every tangent vector is the value of a smooth vector field. -/
theorem exists_contMDiff_vectorField_apply_eq (x₀ : M) (v : TangentSpace I x₀) :
    ∃ X : Π x : M, TangentSpace I x, CMDiff ∞ (T% X) ∧ X x₀ = v := by
  obtain ⟨ψ⟩ : Nonempty (SmoothBumpFunction I x₀) := inferInstance
  set t := trivializationAt E (TangentSpace I) x₀ with ht
  refine ⟨(ψ : M → ℝ) • FiberBundle.extend E v, ?_, ?_⟩
  · refine ContMDiffOn.smul_section_of_tsupport ψ.contMDiff.contMDiffOn t.open_baseSet
      (by rw [ht, TangentBundle.trivializationAt_baseSet]; exact ψ.tsupport_subset_chartAt_source)
      ?_
    rw [t.contMDiffOn_section_baseSet_iff]
    refine (contMDiffOn_const (c := (t ⟨x₀, v⟩).2)).congr fun y hy => ?_
    simp [FiberBundle.extend, ← ht, hy]
  · simp

end Manifold
