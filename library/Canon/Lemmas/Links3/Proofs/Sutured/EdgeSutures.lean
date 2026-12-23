import Canon.Bridge.Proofs.Sutured.Hierarchy.General.EdgeSutures
import Canon.Bridge.Proofs.Sutured.PieceBridge.OfSide
import Canon.Bridge.Proofs.Sutured.PieceBridge.OfSideBalanced

/-!
# Sutures on every component of the edge of a piece

Proofs on sutured hierarchies ask that every component of the edge of a piece contain a suture.
The side of a piece is a sutured manifold. It is balanced if and only if the piece has an edge, the
two parts of the edge have the same Euler characteristic and every component of the edge contains a
suture.

## Main results

* `Published3.Links.EdgeSutures.isBalanced_iff`: the conditions for a balanced side.
* `Published3.Links.EdgeSutures.exists_isBalanced_iff`: every piece has such a sutured manifold.
-/

noncomputable section

open Set
open Canon.Sutured (Piece)
open Sutured (SuturedManifold)
open scoped Manifold ContDiff

namespace Published3.Links.EdgeSutures

variable {N : Type} [TopologicalSpace N] [T2Space N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N]

/-- **Balanced sides**: the sutured manifold on the side of a piece is balanced if and only if the
piece has an edge, its two parts have the same Euler characteristic and every component of the edge
contains a suture. -/
theorem isBalanced_iff {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
    {γ : SuturedManifold o} {o₀ : Manifold.Orientation (𝓡 3) N} {P : Piece N} {e : M → N}
    (hc : γ.IsSideCopy o₀ P.height P.sign e) :
    γ.IsBalanced ↔ P.edge.Nonempty ∧
      Canon.eulerCharacteristic P.rPlus = Canon.eulerCharacteristic P.rMinus ∧
        P.HasEdgeSutures := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨n, hn⟩ := P.isConnected.nonempty
    obtain ⟨x, -⟩ := hc.range_eq.superset hn
    obtain ⟨y, -, hy⟩ := h1 x
    refine ⟨⟨e y, hc.image_boundary.subset (mem_image_of_mem e hy)⟩, ?_, fun n hn => ?_⟩
    · exact (hc.eulerCharacteristic_parts.1.trans h2).trans hc.eulerCharacteristic_parts.2.symm
    obtain ⟨x, hx, rfl⟩ := hc.image_boundary.superset hn
    obtain ⟨_, hz, hza⟩ := h3 x hx
    obtain ⟨i, p, -, rfl⟩ := mem_iUnion.1 hza
    have hs : γ.suture i 1 ∈ connectedComponentIn ((𝓡∂ 3).boundary M) x := by
      rw [connectedComponentIn_eq hz]
      exact (isPreconnected_range (γ.collar i).contMDiff.continuous).subset_connectedComponentIn
        (mem_range_self p) (γ.collar_subset i) (mem_range_self (1, (0 : ℝ)))
    have hb {y : M} (hy : y ∈ (𝓡∂ 3).boundary M) : e y ∈ P.edge :=
      hc.image_boundary.subset (mem_image_of_mem e hy)
    refine ⟨e (γ.suture i 1), (isPreconnected_connectedComponentIn.image e
      hc.contMDiff.continuous.continuousOn).subset_connectedComponentIn
        (mem_image_of_mem e (mem_connectedComponentIn hx)) ?_ (mem_image_of_mem e hs),
      hb (connectedComponentIn_subset _ _ hs), ?_⟩
    · rintro _ ⟨y, hy, rfl⟩
      exact hb (connectedComponentIn_subset _ _ hy)
    · exact le_antisymm ((hc.sign_collar_iff i 1 0).2.2 le_rfl)
        ((hc.sign_collar_iff i 1 0).1.2 le_rfl)
  · rintro ⟨⟨x, hx⟩, hχ, h⟩
    exact hc.isBalanced (fun y hy => ⟨x, P.isConnected.isPreconnected.subset_connectedComponentIn hy
      subset_rfl (show P.height x = 0 from hx).ge, hx⟩)
      (fun y hy => (h y hy).mono fun _ hz => ⟨hz.1, hz.2.2⟩) hχ

/-- Every piece has a sutured manifold on its side, which is balanced under these conditions. -/
theorem exists_isBalanced_iff [SigmaCompactSpace N] (o₀ : Manifold.Orientation (𝓡 3) N)
    (P : Piece N) :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanHalfSpace 3) M)
      (_ : IsManifold (𝓡∂ 3) ∞ M) (_ : CompactSpace M) (_ : T2Space M)
      (o : Manifold.Orientation (𝓡∂ 3) M) (γ : SuturedManifold o) (e : M → N),
      γ.IsSideCopy o₀ P.height P.sign e ∧ (γ.IsBalanced ↔ P.edge.Nonempty ∧
        Canon.eulerCharacteristic P.rPlus = Canon.eulerCharacteristic P.rMinus ∧
          P.HasEdgeSutures) := by
  obtain ⟨M, _, _, _, _, _, o, γ, e, hc⟩ :=
    Sutured.exists_sideCopy o₀ P.isCompactSide P.contMDiff_sign P.transverse
  exact ⟨M, _, _, ‹_›, ‹_›, ‹_›, o, γ, e, hc, isBalanced_iff hc⟩

end Published3.Links.EdgeSutures
