/-
The two conditions that a map preserves orientation at a point.
-/
import Canon.Bridge.Proofs.Virtual.StableMoves
import Canon.Lemmas.SharedLemmasB.LocalOrientation

/-!
# Preservation of orientation at a point in the two parts of the library

`Canon.PreservesOrientationAt` reads preservation of orientation from the differential, and
`Export.Manifold.PreservesOrientationAt` from local homology.  For a map that is continuously
differentiable at the point, the first is the second together with bijectivity of the differential.
-/

open Module
open scoped Manifold

namespace SharedLemmasB

variable {M N : Type} [TopologicalSpace M] [T2Space M] [TopologicalSpace N] [T2Space N]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H H' : Type*} [TopologicalSpace H] [TopologicalSpace H'] {I : ModelWithCorners ℝ E H}
  {I' : ModelWithCorners ℝ E H'} [ChartedSpace H M] [IsManifold I 1 M] [BoundarylessManifold I M]
  [ChartedSpace H' N] [IsManifold I' 1 N] [BoundarylessManifold I' N]

/-- Let `M` and `N` be manifolds of dimension `n ≠ 0` without boundary, with orientations `o` and
`o'` of their tangent spaces and the generators `μ` and `μ'` of local homology which belong to them.
A map that is continuously differentiable at `x` preserves `o` and `o'` at `x` exactly when its
differential there is bijective and it preserves `μ` and `μ'` at `x`. -/
theorem preservesOrientationAt_iff (hn : finrank ℝ E ≠ 0)
    {o : Canon.ManifoldOrientation I M} {o' : Canon.ManifoldOrientation I' N}
    {μ : TopManifold.ROrientation ℤ (finrank ℝ E) M}
    {μ' : TopManifold.ROrientation ℤ (finrank ℝ E) N}
    (hμ : IsHomologicalForm (Manifold.Orientation.ofOther o) μ)
    (hμ' : IsHomologicalForm (Manifold.Orientation.ofOther o') μ') {f : M → N} {x : M}
    (hf : ContMDiffAt I I' 1 f x) :
    Canon.PreservesOrientationAt o o' f x ↔ Function.Bijective (mfderiv I I' f x) ∧
      Export.Manifold.PreservesOrientationAt μ μ' f x :=
  Manifold.Orientation.preservesAt_ofOther_iff.symm.trans
    (preservesAt_iff_preservesOrientationAt hn hμ hμ' hf)

end SharedLemmasB
