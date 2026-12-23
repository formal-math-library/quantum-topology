/-
Markings of a surface with one boundary circle by the free group and the surface relator.
-/
import Canon.Lemmas.Surface.OneBoundaryType
import Canon.Lemmas.Surface.StandardGenerators.BoundaryCircles

/-!
# Markings

On a surface of genus `g` with one boundary circle a circle running once round the boundary is
the surface relator in a free basis of the fundamental group.

## Main results

* `StableMappingClass.exists_marking_circleClass`.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {g : ℕ}

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- A circle running once round the boundary is the relator in a marking at its base point. -/
theorem exists_marking_circleClass (hS : Surface.IsOfType S g 1 0) (c : C(Circle, S))
    (hc : Injective c) (hcb : ∀ z, c z ∈ (𝓡∂ 2).boundary S) :
    ∃ μ : FundamentalGroup S (c 1) ≃* FreeGroup (Fin g ⊕ Fin g),
      μ (FundamentalGroup.circleClass c) = Surface.surfaceRelator g :=
  hS.exists_mulEquiv_circleClass c hc fun z hz => by
    rw [Surface.isPlanarAt_iff_isInteriorPoint (I := 𝓡∂ 2) finrank_euclideanSpace_fin] at hz
    exact ((ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).1 hz) (hcb z)

end StableMappingClass
