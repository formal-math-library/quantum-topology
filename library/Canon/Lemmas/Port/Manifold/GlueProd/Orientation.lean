import Canon.Lemmas.Port.Manifold.Cylinder
import Canon.Lemmas.Port.Manifold.GlueOrientation
import Canon.Lemmas.Port.Notions.Manifold.ProductOrientation
import Canon.Lemmas.Port.Manifold.Interval.Orientation

/-!
# Orientations of glued collared faces

If the collars of the two faces preserve orientations, so does the collar of the glued face.
-/

open scoped Manifold Topology ContDiff
open Function Set Filter TopologicalSpace Topology Module

noncomputable section

namespace Port

variable {E E' F F' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']
  {H H' G G' : Type*} [TopologicalSpace H] [TopologicalSpace H'] [TopologicalSpace G]
  [TopologicalSpace G'] {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ E' H'}
  {J : ModelWithCorners ℝ F G} {J' : ModelWithCorners ℝ F' G'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' 1 M']
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J 1 N]
  {N' : Type*} [TopologicalSpace N'] [ChartedSpace G' N'] [IsManifold J' 1 N']
  {o : ManifoldOrientation I M} {o' : ManifoldOrientation I' M'}
  {p : ManifoldOrientation J N} {p' : ManifoldOrientation J' N'}

/-- A product of maps preserves product orientations at a point if the factors do there. -/
theorem PreservesOrientationAt.prodMap {f : M → M'} {g : N → N'} {x : M} {y : N}
    (hf : PreservesOrientationAt o o' f x) (hg : PreservesOrientationAt p p' g y)
    (hfd : MDifferentiableAt I I' f x) (hgd : MDifferentiableAt J J' g y) :
    PreservesOrientationAt (o.prod p) (o'.prod p') (Prod.map f g) (x, y) := by
  have h : differential (I.prod J) (I'.prod J') (Prod.map f g) (x, y) =
      (differential I I' f x).prodMap (differential J J' g y) :=
    (hfd.hasMFDerivAt.prodMap hgd.hasMFDerivAt).mfderiv
  show PreservesOrientation (differential (I.prod J) (I'.prod J') (Prod.map f g) (x, y)).toLinearMap
    _ _
  rw [h]
  exact PreservesOrientation.prodMap hf hg

end Port
