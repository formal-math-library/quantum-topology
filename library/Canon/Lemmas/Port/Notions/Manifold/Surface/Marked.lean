import Canon.Lemmas.Port.Notions.Manifold.StandardOrientation
import Canon.Lemmas.Port.Notions.Manifold.Isotopy
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

/-!
# Marked surfaces

A marked surface is a compact oriented smooth surface, possibly with boundary and possibly
disconnected, with a finite set of marked points. Removing the marked points gives a punctured
bordered surface: marked points of the interior become interior punctures and those on the
boundary cut it into boundary edges.
-/

noncomputable section

open scoped Manifold ContDiff unitInterval
open Set TopologicalSpace

namespace Port

/-- A marked surface: a compact oriented smooth surface, possibly with boundary, with a finite set
of marked points.

-/
structure MarkedSurface where
  /-- The underlying space. -/
  carrier : Type
  /-- Its topology. -/
  [topologicalSpace : TopologicalSpace carrier]
  [t2Space : T2Space carrier]
  [compactSpace : CompactSpace carrier]
  /-- Its charts in the half-plane. -/
  [chartedSpace : ChartedSpace (EuclideanHalfSpace 2) carrier]
  [isManifold : IsManifold (𝓡∂ 2) ∞ carrier]
  /-- Its orientation. -/
  orientation : ManifoldOrientation (𝓡∂ 2) carrier
  /-- The marked points. -/
  marked : Finset carrier

namespace MarkedSurface

/-- A marked surface is used as its underlying space. -/
instance : CoeSort MarkedSurface Type := ⟨carrier⟩

variable (S T U : MarkedSurface)

instance : TopologicalSpace S.carrier := S.topologicalSpace

instance : T2Space S.carrier := S.t2Space

instance : CompactSpace S.carrier := S.compactSpace

instance : ChartedSpace (EuclideanHalfSpace 2) S.carrier := S.chartedSpace

instance : IsManifold (𝓡∂ 2) ∞ S.carrier := S.isManifold

/-- The boundary of the surface, marked points included.

-/
def boundary : Set S.carrier := (𝓡∂ 2).boundary S.carrier

/-- The interior of the surface, marked points included. -/
def interior : Set S.carrier := (𝓡∂ 2).interior S.carrier

/-- The punctured bordered surface of a marked surface: the surface with its marked points
removed, as an open subset.

-/
def punctured : Opens S.carrier :=
  ⟨(S.marked : Set S.carrier)ᶜ, (S.marked.finite_toSet.isClosed).isOpen_compl⟩

/-- The orientation of the punctured surface, inherited from the marked surface.

-/
def puncturedOrientation : ManifoldOrientation (𝓡∂ 2) S.punctured :=
  S.orientation.restrict S.punctured

/-- All marked points lie on the boundary.

-/
def BoundaryMarked : Prop := (S.marked : Set S.carrier) ⊆ S.boundary

/-- A boundary edge: a connected component of the boundary with the marked points removed.

-/
def IsBoundaryEdge (b : Set S.carrier) : Prop :=
  ∃ x ∈ S.boundary \ S.marked, b = connectedComponentIn (S.boundary \ S.marked) x

variable {S}

/-- A pair of tangent vectors at a point is a positive frame: it is a basis that gives the
orientation of the surface there. -/
def IsPositiveFrame (x : S.carrier) (v w : EuclideanSpace ℝ (Fin 2)) : Prop :=
  Port.IsPositiveFrame (S.orientation.orient x)
    fun i => ![v, w] (Fin.cast finrank_euclideanSpace_fin i)

/-- An isomorphism of marked surfaces: an orientation preserving diffeomorphism that carries the
marked points of the first exactly onto those of the second.

-/
structure Iso (S T : MarkedSurface) where
  /-- The underlying diffeomorphism. -/
  toDiffeomorph : S.carrier ≃ₘ⟮𝓡∂ 2, 𝓡∂ 2⟯ T.carrier
  isOrientationPreserving : IsOrientationPreserving S.orientation T.orientation toDiffeomorph
  image_marked : toDiffeomorph '' S.marked = T.marked

namespace Iso

variable {S T U : MarkedSurface}

lemma ext {f g : Iso S T} (h : f.toDiffeomorph = g.toDiffeomorph) : f = g := by
  cases f; cases g; cases h; rfl

/-- The identity of a marked surface. -/
def refl (S : MarkedSurface) : Iso S S where
  toDiffeomorph := Diffeomorph.refl (𝓡∂ 2) S.carrier ∞
  isOrientationPreserving := isOrientationPreserving_id _
  image_marked := by simp

/-- The composite of two isomorphisms. -/
def trans (f : Iso S T) (g : Iso T U) : Iso S U where
  toDiffeomorph := f.toDiffeomorph.trans g.toDiffeomorph
  isOrientationPreserving := g.isOrientationPreserving.comp f.isOrientationPreserving
    (g.toDiffeomorph.mdifferentiable (by simp)) (f.toDiffeomorph.mdifferentiable (by simp))
  image_marked := by simp [Set.image_comp, f.image_marked, g.image_marked]

/-- The inverse of an isomorphism. -/
def symm (f : Iso S T) : Iso T S where
  toDiffeomorph := f.toDiffeomorph.symm
  isOrientationPreserving y := by
    have h := f.isOrientationPreserving (f.toDiffeomorph.symm y)
    simp only [Diffeomorph.apply_symm_apply] at h
    refine h.symm fun v => ?_
    have hc := mfderiv_comp y (f.toDiffeomorph.mdifferentiable (by simp) (f.toDiffeomorph.symm y))
      (f.toDiffeomorph.symm.mdifferentiable (by simp) y)
    rw [← Diffeomorph.coe_trans, Diffeomorph.symm_trans_self, Diffeomorph.coe_refl,
      mfderiv_id] at hc
    exact (DFunLike.congr_fun hc v).symm
  image_marked := by simp [← f.image_marked, Set.image_image]

end Iso

end MarkedSurface

end Port
