/-
Cuts of marked surfaces along curves.
-/
import Canon.Bordism.MarkedGlueing
import Canon.Bordism.MarkedMorphismComp

/-!
# Cuts along curves

A cut of a marked surface presents it, up to a diffeomorphism, as the glueing of another one; its
curve is the seam.

## Main results

* `FarTopology.ConformalBlocks.SurfaceCut`: cuts.
* `FarTopology.ConformalBlocks.CrossesOnce`: curves which cross once.
-/

noncomputable section

open BordismB BordismB.MarkedSurface
open scoped Manifold ContDiff

namespace FarTopology.ConformalBlocks

/-- A surface cut along a curve: glueing data of another surface and a diffeomorphism onto the
glued surface. -/
structure SurfaceCut (Y : MarkedSurface) where
  /-- The cut surface. -/
  source : MarkedSurface
  /-- The glued surface. -/
  target : MarkedSurface
  /-- The first new point. -/
  fst : source.points
  /-- The second new point. -/
  snd : source.points
  /-- The glueing map. -/
  glueingMap : Module.RaySpace (TangentSpace (𝓡 2) (fst : source.surface.carrier)) →
      Module.RaySpace (TangentSpace (𝓡 2) (snd : source.surface.carrier))
  /-- The glueing data. -/
  glueing : source.Glueing fst snd glueingMap target
  /-- The diffeomorphism. -/
  diffeo : Morphism.MarkedDiffeo Y target

/-- The curve of a cut. -/
def SurfaceCut.curve {Y : MarkedSurface} (D : SurfaceCut Y) : Set Y.surface.carrier :=
  D.diffeo.1.symm '' Set.range D.glueing.seam

/-- Two curves cross once: they meet in one point, like the two axes of the plane. -/
def CrossesOnce {Y : MarkedSurface} (A B : Set Y.surface.carrier) : Prop :=
  ∃ φ : EuclideanSpace ℝ (Fin 2) → Y.surface.carrier,
    A ∩ B = {φ 0} ∧ Function.Injective φ ∧
      (∀ v, IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ φ v) ∧
      φ ⁻¹' A = {v | v 1 = 0} ∧ φ ⁻¹' B = {v | v 0 = 0}

end FarTopology.ConformalBlocks
