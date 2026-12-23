/-
The class of a stated diagram of the closed half-plane.
-/
import Canon.Lemmas.Skein.DiagramClass.BoundaryLine
import Canon.Lemmas.Skein.DiagramClass.Class

/-!
# Stated diagrams of the half-plane

The boundary of the closed half-plane `x₀ ≥ 0`, with its standard orientation, is a line on
which the smooth function `-x₁` increases, in the direction of the boundary, and is injective,
and any two different boundary points are comparable
(`Skein.HalfPlaneBoundary.boundaryPrecedes_or_of_mem_boundary`).  Hence every stated diagram of
the half-plane has exactly one class in the stated skein module: the class of any positively
ordered tangle in diagram position over it.

## Main results

* `Skein.HalfPlaneBoundary.exists_hasDiagramOf`: over every stated diagram of the half-plane
  there is a positively ordered tangle in diagram position.
* `Skein.HalfPlaneBoundary.isotopicB`, `Skein.HalfPlaneBoundary.mk_eq_mk`: two such tangles are
  isotopic and have the same class.
* `Skein.HalfPlaneBoundary.isDiagramClass_mk`: its class is the class of the diagram.
* `Skein.HalfPlaneBoundary.existsUnique_isDiagramClass`: every stated diagram of the half-plane
  has exactly one class.
-/

open scoped Manifold ContDiff EuclideanSpace
open Set

namespace Skein.HalfPlaneBoundary

variable {D : StatedSurfaceTangle (𝓡∂ 2) (EuclideanHalfSpace 2)}

/-- **A positively ordered tangle over every stated diagram of the half-plane.**  For every
stated tangle `D` of the half-plane in diagram position there is a positively ordered stated
tangle in diagram position with the stated diagram of `D`. -/
theorem exists_hasDiagramOf (hD : D.IsInDiagramPosition) :
    ∃ T : StatedSurfaceTangle (𝓡∂ 2) (EuclideanHalfSpace 2),
      T.HasDiagramOf D ∧ T.IsInDiagramPosition ∧
        T.IsPositivelyOrdered halfPlaneOrientation :=
  hD.exists_hasDiagramOf contMDiff_neg_val_one
    (fun _ _ h => neg_lt_neg (val_one_lt_of_boundaryPrecedes h))
    fun _ hv _ hw _ h => eq_of_neg_val_one_eq hv hw h

/-- **The positively ordered tangles over one stated diagram of the half-plane are isotopic.** -/
theorem isotopicB {T₁ T₂ : StatedSurfaceTangle (𝓡∂ 2) (EuclideanHalfSpace 2)}
    (h₁ : T₁.HasDiagramOf D) (h₂ : T₂.HasDiagramOf D)
    (hT₁ : T₁.IsPositivelyOrdered halfPlaneOrientation)
    (hT₂ : T₂.IsPositivelyOrdered halfPlaneOrientation) : T₁.IsotopicB T₂ :=
  h₁.isotopicB h₂ hT₁ hT₂ boundaryPrecedes_or_of_mem_boundary

/-- Two positively ordered stated tangles of the half-plane with the stated diagram of one
stated tangle have the same class in the stated skein module. -/
theorem mk_eq_mk {T₁ T₂ : StatedSurfaceTangle (𝓡∂ 2) (EuclideanHalfSpace 2)}
    (h₁ : T₁.HasDiagramOf D) (h₂ : T₂.HasDiagramOf D)
    (hT₁ : T₁.IsPositivelyOrdered halfPlaneOrientation)
    (hT₂ : T₂.IsPositivelyOrdered halfPlaneOrientation) (R : Type*) [CommRing R] (r : Rˣ) :
    StatedSkein.mk halfPlaneOrientation R r T₁ = StatedSkein.mk halfPlaneOrientation R r T₂ :=
  h₁.mk_eq_mk h₂ hT₁ hT₂ boundaryPrecedes_or_of_mem_boundary R r

variable {R : Type*} [CommRing R] {r : Rˣ}

/-- If the stated tangle `T` of the half-plane in diagram position is positively ordered and
has the stated diagram of the stated tangle `D` in diagram position, then the class of `T` in
the stated skein module is the class of the stated diagram of `D`. -/
theorem isDiagramClass_mk (hD : D.IsInDiagramPosition)
    {T : StatedSurfaceTangle (𝓡∂ 2) (EuclideanHalfSpace 2)} (hT : T.HasDiagramOf D)
    (hTd : T.IsInDiagramPosition) (hTo : T.IsPositivelyOrdered halfPlaneOrientation) :
    StatedSkein.IsDiagramClass halfPlaneOrientation R r D
      (StatedSkein.mk halfPlaneOrientation R r T) :=
  StatedSkein.isDiagramClass_mk boundaryPrecedes_or_of_mem_boundary hD hT hTd hTo

/-- **Every stated diagram of the half-plane has exactly one class** in the stated skein
module. -/
theorem existsUnique_isDiagramClass (hD : D.IsInDiagramPosition) :
    ∃! x : StatedSkein halfPlaneOrientation R r,
      StatedSkein.IsDiagramClass halfPlaneOrientation R r D x :=
  StatedSkein.existsUnique_isDiagramClass contMDiff_neg_val_one
    (fun _ _ h => neg_lt_neg (val_one_lt_of_boundaryPrecedes h))
    (fun _ hv _ hw _ h => eq_of_neg_val_one_eq hv hw h) boundaryPrecedes_or_of_mem_boundary hD

end Skein.HalfPlaneBoundary
