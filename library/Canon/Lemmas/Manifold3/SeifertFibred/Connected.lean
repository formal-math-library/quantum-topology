/-
Manifolds with Seifert invariants are connected.
-/
import Canon.Lemmas.Surface.TypeCompact
import Canon.Manifold3.SeifertInvariants
import Mathlib.Topology.Connected.Clopen

/-!
# Connectedness of Seifert manifolds

The base of a fibration with invariants is connected, and so are its fibres.

## Main results

* `Manifold3.SeifertFibration.connectedSpace_of_hasInvariants`
-/

open Set Topology
open scoped Manifold

namespace Manifold3.SeifertFibration

/-- **A manifold with Seifert invariants is connected**, because the base and the fibres are. -/
theorem connectedSpace_of_hasInvariants {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M]
    {o : Manifold.Orientation (𝓡 3) M} {S : SeifertFibration M} {I : SeifertSymbol}
    (h : S.HasInvariants o I) : ConnectedSpace M := by
  obtain ⟨hB, r, V, -⟩ := h
  have hc : PreconnectedSpace (Quotient S.fibres) := by
    split_ifs at hB with hI
    · exact (Surface.IsOfType.connectedSpace hB).toPreconnectedSpace
    · obtain ⟨-, f, hf, -⟩ := hB
      have : PreconnectedSpace (Metric.closedBall (0 : ℂ) 1) :=
        isPreconnected_iff_preconnectedSpace.1 (convex_closedBall 0 1).isPreconnected
      exact preconnectedSpace_iff_univ.2 (hf.surjective.range_eq ▸
        isPreconnected_range hf.continuous)
  have : PreconnectedSpace M := by
    refine preconnectedSpace_iff_clopen.2 fun s hs => ?_
    have hsat : ∀ x y, S.fibres x y → x ∈ s → y ∈ s := fun x y hxy hx => by
      obtain ⟨e⟩ := S.isCircle _ (S.fibres.mem_classes x)
      have : IsPreconnected {z | S.fibres z x} := isPreconnected_iff_preconnectedSpace.2
        (preconnectedSpace_iff_univ.2 (e.symm.surjective.range_eq ▸
          isPreconnected_range e.symm.continuous))
      exact this.subset_isClopen hs ⟨x, S.fibres.refl x, hx⟩ (S.fibres.symm hxy)
    have hq : IsQuotientMap (Quotient.mk S.fibres) := isQuotientMap_quotient_mk'
    have himg : Quotient.mk S.fibres ⁻¹' (Quotient.mk S.fibres '' s) = s := by
      refine (subset_preimage_image _ _).antisymm' ?_
      rintro y ⟨x, hx, hxy⟩
      exact hsat x y (Quotient.eq.1 hxy) hx
    have hcl : IsClopen (Quotient.mk S.fibres '' s) :=
      ⟨hq.isClosed_preimage.1 (himg.symm ▸ hs.1), hq.isOpen_preimage.1 (himg.symm ▸ hs.2)⟩
    rcases isClopen_iff.1 hcl with h0 | h1
    · exact Or.inl (image_eq_empty.1 h0)
    · exact Or.inr (by rw [← himg, h1, preimage_univ])
  exact ⟨⟨(V 0).centre⟩⟩

end Manifold3.SeifertFibration
