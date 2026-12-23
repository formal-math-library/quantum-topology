import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.Polygon
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.MarkedSurfaceOfLevel

/-!
# A component of a two-sided surface as one polygon

A component of a compact smooth two-sided surface in an oriented 3-manifold that reaches the
boundary is one polygon with labelled sides, the free sides making up the trace.

## Main results

* `Canon.IsSmoothTwoSidedSurface.exists_polygon`
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

/-- **A component of a two-sided surface with boundary is one polygon**: the free sides make up
the trace on the boundary, and the glued sides are disjoint arcs with ends off given
finitely many points. -/
theorem IsSmoothTwoSidedSurface.exists_polygon {S : Set M}
    (hS : IsSmoothTwoSidedSurface S) (hSc : IsCompact S) (o : ManifoldOrientation (𝓡∂ 3) M)
    {x : M}
    (hmeet : (connectedComponentIn S x ∩ manifoldBoundary 3 M).Nonempty)
    {Y : Set M} (hY : Y.Finite) :
    ∃ (α : Type) (_ : Finite α) (P : PolygonScheme Unit α PUnit.{1})
      (Φ : P.Realisation ≃ₜ connectedComponentIn S x),
      P.IsPresentation Φ (Subtype.val ⁻¹' manifoldBoundary 3 M) (Subtype.val ⁻¹' Y) ∧
        P.IsSeparated := by
  obtain ⟨y, hyc, hyb⟩ := hmeet
  have hx : x ∈ S := connectedComponentIn_nonempty_iff.1 ⟨y, hyc⟩
  have hC := hS.component x
  obtain ⟨T, h, -, hbd⟩ := hC.exists_markedSurface
    (hSc.of_isClosed_subset hC.1 (connectedComponentIn_subset S x)) o
  have hmem : ∀ t, t ∈ T.boundary ↔ (h t).1 ∈ manifoldBoundary 3 M := fun t => by
    rw [← hC.mem_boundary_iff, ← hbd, h.injective.mem_set_image]
  have : ConnectedSpace (connectedComponentIn S x) :=
    isConnected_iff_connectedSpace.1 (isConnected_connectedComponentIn_iff.2 hx)
  have : ConnectedSpace T.carrier := h.symm.surjective.connectedSpace h.symm.continuous
  obtain ⟨α, hα, P, Φ, hP, hsep⟩ := T.exists_polygon
    ⟨h.symm ⟨y, hyc⟩, (hmem _).2 (by rwa [h.apply_symm_apply])⟩
    (hY.preimage ((Subtype.val_injective.comp h.injective).injOn))
  exact ⟨α, hα, P, Φ.trans h, ⟨hP.simple, fun q => (hmem (Φ q)).symm.trans (hP.boundary q),
    fun a s q ha hs hq => hP.avoid a s q ha hs hq⟩, hsep⟩

end Canon
