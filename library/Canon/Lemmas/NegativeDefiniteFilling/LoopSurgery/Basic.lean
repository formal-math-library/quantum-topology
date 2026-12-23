/-
Tubes about loops in four-manifolds with boundary and their exchanges for tubes about spheres.
-/
import Canon.Lemmas.Bordism.SphereDiscExchange
import Canon.Lemmas.Manifold.Orientation.LocallyConstant
import Canon.Manifold.Orientation.Euclidean
import Canon.Manifold.Orientation.Prod
import Canon.Manifold.Orientation.Sphere
import Canon.Manifold.OrientedBoundary
import Canon.Surface.Torus

/-!
# Surgery on a loop of a four-manifold with boundary

A positive tube `T : ℝ³ × S¹ → X` about a loop is exchanged with a tube `F : S² × ℝ² → X'` about a
sphere by a diffeomorphism `h` of the complements of the two cores which sends `(a, θ)` to
`(a / |a|, |a| θ)`.  The tubes consist of interior points, so `h` matches the boundaries.

## Main definitions

* `FloerAnalysis.LoopSurgery.IsLoopTube`: a positive tube about a loop.
* `FloerAnalysis.LoopSurgery.IsLoopExchange`: an exchange of a loop for a sphere.

## Main results

* `FloerAnalysis.LoopSurgery.IsLoopTube.isInteriorPoint`: tubes consist of interior points.
* `FloerAnalysis.LoopSurgery.IsLoopExchange.image_boundary`: the boundaries correspond.
-/

open Set Function Metric Module Topology
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.LoopSurgery

/-- The model of a tube about a loop. -/
abbrev LoopModel : Type := EuclideanSpace ℝ (Fin 3) × Circle

/-- The model of a tube about a sphere. -/
abbrev BeltModel : Type :=
  sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 2)

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold (𝓡∂ 4) ∞ X] {X' : Type} [TopologicalSpace X']
  [ChartedSpace (EuclideanHalfSpace 4) X'] [IsManifold (𝓡∂ 4) ∞ X']

/-- The loop in the middle of a tube. -/
def loopCore (T : LoopModel → X) : Set X := T '' {p | p.1 = 0}

/-- The sphere in the middle of a tube. -/
def beltCore (F : BeltModel → X') : Set X' := F '' {q | q.2 = 0}

/-- The map `T` is a positive tube about a loop. -/
structure IsLoopTube (oX : Manifold.Orientation (𝓡∂ 4) X) (T : LoopModel → X) : Prop where
  isLocalDiffeomorph : IsLocalDiffeomorph ((𝓡 3).prod (𝓡 1)) (𝓡∂ 4) ∞ T
  injective : Injective T
  preserves : ((Manifold.Orientation.euclidean 3).prod Surface.circleOrientation).Preserves oX T

/-- The map `F` is a positive tube about a sphere. -/
structure IsBeltTube (oX' : Manifold.Orientation (𝓡∂ 4) X') (F : BeltModel → X') : Prop where
  isLocalDiffeomorph : IsLocalDiffeomorph ((𝓡 2).prod (𝓡 2)) (𝓡∂ 4) ∞ F
  injective : Injective F
  preserves :
    ((Manifold.sphereOrientation 2).prod (Manifold.Orientation.euclidean 2)).Preserves oX' F

/-- The tube `T` in `X` is exchanged for the tube `F` in `X'` by `h`: off the cores it is a
positive diffeomorphism of `X` onto `X'` which sends `(a, θ)` to `(a / |a|, |a| θ)`. -/
structure IsLoopExchange (oX : Manifold.Orientation (𝓡∂ 4) X)
    (oX' : Manifold.Orientation (𝓡∂ 4) X') (T : LoopModel → X) (F : BeltModel → X')
    (h : X → X') : Prop where
  loopTube : IsLoopTube oX T
  beltTube : IsBeltTube oX' F
  isLocalDiffeomorphAt : ∀ x ∉ loopCore T, IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ h x
  preservesAt : ∀ x ∉ loopCore T, oX.PreservesAt oX' h x
  injOn : InjOn h (loopCore T)ᶜ
  image_eq : h '' (loopCore T)ᶜ = (beltCore F)ᶜ
  map_tube : ∀ p : LoopModel, p.1 ≠ 0 → h (T p) = F (BordismB.SphereDiscModel.exchange p)

variable {oX : Manifold.Orientation (𝓡∂ 4) X} {oX' : Manifold.Orientation (𝓡∂ 4) X'}
  {T : LoopModel → X} {F : BeltModel → X'} {h : X → X'}

/-- A tube about a loop is an open embedding. -/
theorem IsLoopTube.isOpenEmbedding (hT : IsLoopTube oX T) :
    IsOpenEmbedding T :=
  IsOpenEmbedding.of_continuous_injective_isOpenMap hT.isLocalDiffeomorph.contMDiff.continuous
    hT.injective hT.isLocalDiffeomorph.isOpenMap

/-- A tube about a sphere is an open embedding. -/
theorem IsBeltTube.isOpenEmbedding (hF : IsBeltTube oX' F) :
    IsOpenEmbedding F :=
  IsOpenEmbedding.of_continuous_injective_isOpenMap hF.isLocalDiffeomorph.contMDiff.continuous
    hF.injective hF.isLocalDiffeomorph.isOpenMap

/-- A tube about a loop consists of interior points. -/
theorem IsLoopTube.isInteriorPoint (hT : IsLoopTube oX T) (p : LoopModel) :
    (𝓡∂ 4).IsInteriorPoint (T p) :=
  ((hT.isLocalDiffeomorph p).isInteriorPoint_iff (by simp)).1 BoundarylessManifold.isInteriorPoint

/-- A tube about a sphere consists of interior points. -/
theorem IsBeltTube.isInteriorPoint (hF : IsBeltTube oX' F) (q : BeltModel) :
    (𝓡∂ 4).IsInteriorPoint (F q) :=
  ((hF.isLocalDiffeomorph q).isInteriorPoint_iff (by simp)).1 BoundarylessManifold.isInteriorPoint

/-- The core of a tube about a loop is closed. -/
theorem IsLoopTube.isClosed_core [T2Space X] (hT : IsLoopTube oX T) : IsClosed (loopCore T) := by
  have : {p : LoopModel | p.1 = 0} = ({0} : Set (EuclideanSpace ℝ (Fin 3))) ×ˢ univ := by
    ext p; simp
  rw [loopCore, this]
  exact ((isCompact_singleton.prod isCompact_univ).image
    hT.isLocalDiffeomorph.contMDiff.continuous).isClosed

/-- A point of a tube is on the loop exactly when its normal coordinate vanishes. -/
theorem IsLoopTube.mem_core_iff (hT : IsLoopTube oX T) {p : LoopModel} :
    T p ∈ loopCore T ↔ p.1 = 0 :=
  hT.injective.mem_set_image

/-- The loop in the middle of a tube, as a curve. -/
def IsLoopTube.coreMap (hT : IsLoopTube oX T) : C(Circle, X) :=
  ⟨fun θ => T (0, θ), hT.isLocalDiffeomorph.contMDiff.continuous.comp (Continuous.prodMk_right 0)⟩

/-- Boundary points are off the loop. -/
theorem IsLoopTube.notMem_core_of_boundary (hT : IsLoopTube oX T) {x : X}
    (hx : x ∈ (𝓡∂ 4).boundary X) : x ∉ loopCore T := by
  rintro ⟨p, -, rfl⟩
  exact (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).1 (hT.isInteriorPoint p) hx

/-- Boundary points are off the sphere. -/
theorem IsBeltTube.notMem_core_of_boundary (hF : IsBeltTube oX' F) {x : X'}
    (hx : x ∈ (𝓡∂ 4).boundary X') : x ∉ beltCore F := by
  rintro ⟨q, -, rfl⟩
  exact (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).1 (hF.isInteriorPoint q) hx

/-- Off the loop an exchange respects being interior. -/
theorem IsLoopExchange.isInteriorPoint_iff (e : IsLoopExchange oX oX' T F h) {x : X}
    (hx : x ∉ loopCore T) :
    (𝓡∂ 4).IsInteriorPoint x ↔ (𝓡∂ 4).IsInteriorPoint (h x) :=
  (e.isLocalDiffeomorphAt x hx).isInteriorPoint_iff (by simp)

/-- The map of an exchange on a part of the complement of the loop. -/
def IsLoopExchange.map (e : IsLoopExchange oX oX' T F h) (U : Set X) (hU : U ⊆ (loopCore T)ᶜ) :
    C(U, X') :=
  ⟨fun x => h x, continuous_iff_continuousAt.2 fun x =>
    (e.isLocalDiffeomorphAt x.1 (hU x.2)).contMDiffAt.continuousAt.comp
      continuous_subtype_val.continuousAt⟩

/-- **An exchange carries the boundary onto the boundary.** -/
theorem IsLoopExchange.image_boundary (e : IsLoopExchange oX oX' T F h) :
    h '' (𝓡∂ 4).boundary X = (𝓡∂ 4).boundary X' := by
  refine Subset.antisymm ?_ fun y hy => ?_
  · rintro _ ⟨x, hx, rfl⟩
    refine ((𝓡∂ 4).isInteriorPoint_or_isBoundaryPoint (h x)).resolve_left fun hi => ?_
    exact (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).1
      ((e.isInteriorPoint_iff (e.loopTube.notMem_core_of_boundary hx)).2 hi) hx
  · obtain ⟨x, hx, rfl⟩ := e.image_eq.symm.subset (e.beltTube.notMem_core_of_boundary hy)
    refine ⟨x, ((𝓡∂ 4).isInteriorPoint_or_isBoundaryPoint x).resolve_left fun hi => ?_, rfl⟩
    exact (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).1
      ((e.isInteriorPoint_iff hx).1 hi) hy

end FloerAnalysis.LoopSurgery
