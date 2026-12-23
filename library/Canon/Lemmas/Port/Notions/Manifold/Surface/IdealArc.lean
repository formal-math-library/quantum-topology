import Canon.Lemmas.Port.Notions.Manifold.Surface.Marked
import Mathlib.Geometry.Manifold.MFDeriv.Basic

/-!
# Ideal arcs on a marked surface

An ideal arc runs between marked points and is embedded away from its end points. Two ideal arcs
are isotopic when a family of such paths, with their ends at the marked points, joins them.
-/

noncomputable section

open scoped Manifold ContDiff unitInterval
open Set

namespace Port

/-- An ideal arc of a marked surface: a continuous path from a marked point to a marked point
whose open part avoids the marked points, is a smoothly embedded interval, and lies either in the
interior or in the boundary of the surface. Its open part is then a proper smooth embedding of the
open interval into the punctured surface, and such an embedding whose image lies wholly in the
interior or in the boundary, with its limits at the two ends adjoined, is an ideal arc.

-/
structure IdealArc (S : MarkedSurface) where
  /-- The parametrisation; only its values on `[0, 1]` matter. -/
  toFun : ℝ → S.carrier
  continuousOn : ContinuousOn toFun (Icc 0 1)
  zero_mem : toFun 0 ∈ S.marked
  one_mem : toFun 1 ∈ S.marked
  injOn : InjOn toFun (Ioo 0 1)
  notMem_marked : ∀ t ∈ Ioo (0 : ℝ) 1, toFun t ∉ S.marked
  contMDiffOn : ContMDiffOn 𝓘(ℝ) (𝓡∂ 2) ∞ toFun (Ioo 0 1)
  immersion : ∀ t ∈ Ioo (0 : ℝ) 1, mfderiv 𝓘(ℝ) (𝓡∂ 2) toFun t (1 : ℝ) ≠ 0
  interior_or_boundary : MapsTo toFun (Ioo 0 1) S.interior ∨ MapsTo toFun (Ioo 0 1) S.boundary

namespace IdealArc

variable {S : MarkedSurface}

/-- An ideal arc is used as the map parametrising it. -/
instance : CoeFun (IdealArc S) fun _ => ℝ → S.carrier := ⟨toFun⟩

/-- The open arc: the points strictly between the two ends. It is the edge seen in the punctured
surface. -/
def inner (a : IdealArc S) : Set S.carrier := a.toFun '' Ioo 0 1

/-- The closed arc, end points included. -/
def image (a : IdealArc S) : Set S.carrier := a.toFun '' Icc 0 1

/-- The open arc lies in the interior of the surface. -/
def IsInterior (a : IdealArc S) : Prop := a.inner ⊆ S.interior

/-- The open arc lies in the boundary of the surface (stronger than being isotopic to such an
arc). -/
def IsBoundary (a : IdealArc S) : Prop := a.inner ⊆ S.boundary

end IdealArc

end Port
