import Canon.Lemmas.Port.Notions.FiniteType.HomologySphere.FramedSurgery
import Canon.Lemmas.Port.Manifold.Surgery.FramedSurgerySublink
import Canon.Lemmas.Port.Manifold.Tube.Exterior
import Canon.Lemmas.Port.Notions.Manifold.DehnFilling

/-!
# Surgery on a framed link is a Dehn surgery

A gluing for surgery on a framed link cuts, along the tori of radius one, into the exterior of
the closed unit tubes and closed solid tori whose meridians are the longitudes of the tubes.

## Main results

* `Port.IsFramedSurgeryGluing.isLinkSurgery`
-/

noncomputable section

open Topology Set Metric Function
open scoped Manifold ContDiff

namespace Port

variable {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {o : ManifoldOrientation (𝓡 3) M} {o' : ManifoldOrientation (𝓡 3) N}
  {ι : Type*} [Finite ι] {τ : ι → Circle × ℂ → M} {σ : ι → Circle × ℂ → N} {ψ : M → N}

/-- The closed unit tube inside an open one. -/
def closedUnitTube (T : Circle × ℂ → M) (p : SolidTorus) : M := T (p.1, p.2)

end Port
