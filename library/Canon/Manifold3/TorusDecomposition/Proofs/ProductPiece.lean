/-
Pieces with two boundary components of one group are products.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.ParallelSurfaces

/-!
# Product pieces

A compact, connected, irreducible, orientable 3-manifold with boundary injective on fundamental
groups, two components of which have one group along a path, the first no sphere, is the product
of the first with the interval.

* `NormalSurfaces.TorusFamily.nonempty_homeomorph_prod_of_boundary_groups`.
-/

open Set Topology
open scoped unitInterval
open Path.Homotopic (Quotient)

namespace NormalSurfaces.TorusFamily

/-- **A piece two boundary components of which have one group along a path is a product** of the
first component with the interval. -/
theorem nonempty_homeomorph_prod_of_boundary_groups {M : Type} [TopologicalSpace M]
    [CompactSpace M] [ConnectedSpace M] (hor : Canon.IsOrientableManifold 3 M)
    (hirr : Canon.IsIrreducible M) (hinj : Canon.IsPi1Injective (Canon.manifoldBoundary 3 M))
    {a c : Canon.manifoldBoundary 3 M}
    (hns : IsEmpty (connectedComponent a ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    (hac : c ∉ connectedComponent a) (γ : Quotient (a : M) c)
    (hle : ∀ β : Quotient c c, ∃ α : Quotient a a,
      (α.map (⟨Subtype.val, continuous_subtype_val⟩ : C(_, M))).trans γ =
        γ.trans (β.map ⟨Subtype.val, continuous_subtype_val⟩))
    (hge : ∀ α : Quotient a a, ∃ β : Quotient c c,
      (α.map (⟨Subtype.val, continuous_subtype_val⟩ : C(_, M))).trans γ =
        γ.trans (β.map ⟨Subtype.val, continuous_subtype_val⟩)) :
    Nonempty (M ≃ₜ connectedComponent a × I) := by
  have hne : (Canon.manifoldBoundary 3 M).Nonempty := ⟨a, a.2⟩
  obtain ⟨P, _, _, _, _, _, _, o, g, hg, hgb, hP, hr, hgne, ψ, hψ⟩ := hirr.exists_sideModel hor hne
  exact hg.nonempty_homeomorph_prod_of_boundary_groups hgb hgne
    (Canon.Chartwise.isPeripherallyRigid_of_chains o o
      (Canon.Chartwise.not_forall_isStageChain_univ hP) hg hgb (subset_univ _) hr hgne) ψ hψ hor
    (hirr.subsingleton_piTwo_of_manifoldBoundary_nonempty hor hne) hinj hns hac γ hle hge

end NormalSurfaces.TorusFamily
