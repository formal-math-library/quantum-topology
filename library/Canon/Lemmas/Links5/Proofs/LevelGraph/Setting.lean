/-
Sphere levels of a closed 3-manifold as meridional surfaces in an exterior.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.SpherePair.Crossing
import Canon.Lemmas.Links5.Proofs.LevelGraph.Exterior
import Canon.Models.Published5.MeridionalSurface

/-!
# Sphere levels as meridional surfaces

A `Canon.SpherePair.SphereLevel` is a collared sphere in a closed 3-manifold that meets a tube in
meridian discs. Without the discs of radius one half it is a `Published5.MeridionalSurface` in the
exterior.

## Main definitions

* `Links5.LevelGraph.IsPunctured`: a meridional surface is a sphere level without its discs.
* `Links5.LevelGraph.IsCutOff`: a disc that an arc cuts off the sphere.
-/

open Set Topology Metric
open Canon.SpherePair (SphereLevel)
open Published5 (IsTube MeridionalSurface)

noncomputable section

namespace Links5.LevelGraph

variable {X M : Type*} [TopologicalSpace X] [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {f : Circle × ℂ → M}

/-- The map `e` is the identification of the space `X` with the exterior of the tube `f` of radius
one half, and the meridional surface `P` is the part of the sphere `L` there. -/
structure IsPunctured (e : X → M) (L : SphereLevel f) (P : MeridionalSurface (halfTube f) X) :
    Prop where
  coe_exterior : ∀ x, (P.exterior x : M) = e x
  mem_surface_iff : ∀ x, x ∈ P.surface ↔ L.side (e x) = 0

namespace IsPunctured

variable {e : X → M} {L : SphereLevel f} {P : MeridionalSurface (halfTube f) X}
  (hP : IsPunctured e L P)
include hP

/-- The identification is an embedding in the manifold. -/
theorem isEmbedding : IsEmbedding e := by
  rw [← show (fun x => (P.exterior x : M)) = e from funext hP.coe_exterior]
  exact IsEmbedding.subtypeVal.comp P.exterior.isEmbedding

/-- Its image is the exterior. -/
theorem range_eq : range e = (IsTube.openTube (halfTube f))ᶜ := by
  rw [← show Subtype.val ∘ P.exterior = e from funext hP.coe_exterior, range_comp,
    P.exterior.surjective.range_eq, image_univ, Subtype.range_coe]
  rfl

/-- The boundary torus in the manifold. -/
theorem torus_eq (z w : Circle) : e (P.torus (z, w)) = f (z, w / 2) :=
  (hP.coe_exterior _).symm.trans (P.coe_exterior_torus (z, w))

end IsPunctured

/-- The map `D` is a disc in the sphere `L`, its closed lower half circle is its part in the tube of
radius one half, and its open upper half circle is in `A`. -/
structure IsCutOff (L : SphereLevel f) (A : Set M)
    (D : ℂ → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : Prop where
  continuousOn : ContinuousOn D (closedBall 0 1)
  injOn : InjOn D (closedBall 0 1)
  mem_tube_iff : ∀ w ∈ closedBall (0 : ℂ) 1,
    L.collar (D w, 0) ∈ f '' (univ ×ˢ closedBall 0 (1 / 2)) ↔ ‖w‖ = 1 ∧ w.im ≤ 0
  upper : ∀ w : ℂ, ‖w‖ = 1 → 0 < w.im → L.collar (D w, 0) ∈ A

end Links5.LevelGraph

end
