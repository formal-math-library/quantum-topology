/-
Images of triangulations under diffeomorphisms.
-/
import Canon.EulerStructure.Canonical

/-!
# Images of triangulations under diffeomorphisms

A diffeomorphism carries a triangulation of class `C¹` to one.

## Main results

* `TriangulationB.IsOfClass.map_diffeomorph`: the image.
-/

open scoped Manifold ContDiff

namespace TriangulationB

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]

/-- The image of a `C¹` triangulation under a diffeomorphism is a `C¹` triangulation. -/
theorem IsOfClass.map_diffeomorph [IsManifold I 1 M] [IsManifold J 1 N] {T : TriangulationB M}
    (hT : T.IsOfClass I 1) (f : M ≃ₘ^∞⟮I, J⟯ N) :
    ({ T with toHomeomorph := T.toHomeomorph.trans f.toHomeomorph } : TriangulationB N).IsOfClass
      J 1 := by
  refine ⟨hT.1, fun s hs => ?_⟩
  obtain ⟨g, hg, hgc, hinj⟩ := hT.2 s hs
  refine ⟨f ∘ g, fun y hy => congrArg f (hg y hy),
    (f.contMDiff.of_le (by simp)).comp_contMDiffOn hgc, fun y hy L hL v hv hsum hLv => ?_⟩
  have hd := (f.symm.mdifferentiable (by simp) (f (g y))).hasMFDerivAt
  have hg' := (hd.comp_hasMFDerivWithinAt y hL).congr_of_eventuallyEq
    (f₁ := g) (Filter.Eventually.of_forall fun z => (f.symm_apply_apply (g z)).symm)
    (f.symm_apply_apply (g y)).symm
  refine hinj y hy _ hg' v hv hsum ?_
  show mfderiv J I f.symm (f (g y)) (L v) = 0
  rw [hLv, map_zero]

end TriangulationB
