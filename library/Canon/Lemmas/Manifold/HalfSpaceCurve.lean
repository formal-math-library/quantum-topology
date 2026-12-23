/-
Curves in manifolds with boundary: velocity within a set, maps into model spaces, the half-space.
-/
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Curves reaching the boundary of a manifold

Small facts used to build explicit curves that end on the boundary of a manifold: a criterion for
a curve to have nonzero velocity within a set, smoothness of maps into a model space read through
the model embedding, and the boundary and coordinate functions of the Euclidean half-space.
-/

open scoped Manifold ContDiff
open Set

namespace Manifold

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]

/-- A curve `γ` in a manifold has nonzero velocity within `D` at `t` as soon as some
differentiable real function `π` on the manifold has `π ∘ γ` of nonzero derivative within `D`
at `t`. -/
theorem mfderivWithin_ne_zero_of_comp {γ : ℝ → S} {π : S → ℝ} {D : Set ℝ} {t c : ℝ}
    (hπ : MDifferentiableAt I 𝓘(ℝ, ℝ) π (γ t))
    (hγ : MDifferentiableWithinAt 𝓘(ℝ, ℝ) I γ D t) (hu : UniqueDiffWithinAt ℝ D t)
    (h : HasDerivWithinAt (π ∘ γ) c D t) (hc : c ≠ 0) :
    mfderivWithin 𝓘(ℝ, ℝ) I γ D t ≠ 0 := by
  intro h0
  have h1 := mfderiv_comp_mfderivWithin (x := t) hπ hγ hu.uniqueMDiffWithinAt
  rw [h0, ContinuousLinearMap.comp_zero, mfderivWithin_eq_fderivWithin] at h1
  have h2 : fderivWithin ℝ (π ∘ γ) D t (1 : ℝ) = c := by
    rw [h.hasFDerivWithinAt.fderivWithin hu]
    simp
  rw [h1] at h2
  exact hc h2.symm

/-- A map into a model space `H` is smooth on a set if its composition with the model embedding
`I : H → E` is. -/
theorem contMDiffOn_of_model_comp {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {M : Type*}
    [TopologicalSpace M] [ChartedSpace H' M] {k : WithTop ℕ∞} {f : M → H} {D : Set M}
    (h : ContMDiffOn J 𝓘(ℝ, E) k (fun x => I (f x)) D) : ContMDiffOn J I k f D := by
  have h1 : ContMDiffOn J I k (I.symm ∘ fun x => I (f x)) D :=
    (ModelWithCorners.contMDiffOn_symm (I := I) (n := k)).comp h fun x _ => mem_range_self _
  refine h1.congr fun x _ => ?_
  simp

end General

/-- A point of the half-space lies on its boundary exactly when its first coordinate vanishes. -/
theorem mem_boundary_euclideanHalfSpace_iff {n : ℕ} [NeZero n] (x : EuclideanHalfSpace n) :
    x ∈ (𝓡∂ n).boundary (EuclideanHalfSpace n) ↔ x.val 0 = 0 := by
  change (𝓡∂ n).IsBoundaryPoint x ↔ _
  rw [ModelWithCorners.isBoundaryPoint_iff, frontier_range_modelWithCornersEuclideanHalfSpace]
  simp only [mfld_simps]
  exact eq_comm

/-- The coordinate functions of the half-space are differentiable. -/
theorem mdifferentiableAt_halfSpace_coord {n : ℕ} [NeZero n] (i : Fin n)
    (x : EuclideanHalfSpace n) :
    MDifferentiableAt (𝓡∂ n) 𝓘(ℝ, ℝ) (fun y : EuclideanHalfSpace n => y.val i) x := by
  have h1 : ContMDiff (𝓡∂ n) 𝓘(ℝ, ℝ) ∞
      ((fun y : EuclideanSpace ℝ (Fin n) => y i) ∘ (𝓡∂ n)) :=
    ((EuclideanSpace.proj i).contDiff.contMDiff).comp (ModelWithCorners.contMDiff (I := 𝓡∂ n))
  exact (h1.mdifferentiable (by simp)) x

end Manifold
