import Canon.Other.Proofs.Floer.Heegaard.Diagram
import Canon.Other.Proofs.Lemmas.Manifold.Handlebody.Boundary
import Canon.Other.Proofs.Lemmas.Manifold.HandlebodyExtension.OfSlabs
import Canon.Other.Proofs.Lemmas.Manifold.Handlebody.Manifold
import Canon.Other.Proofs.Lemmas.Manifold.HeegaardSplittingManifold

/-!
# The cutting map of a disc system of a splitting

In a Heegaard splitting, curves that bound a disc system on one side and leave the splitting
surface connected have a cutting map onto that side.

## Main results

* `IsHandlebody.nonempty_cuttingMap`;
* `IsHeegaardSplitting.nonempty_cuttingMap_left`, `IsHeegaardSplitting.nonempty_cuttingMap_right`.
-/

noncomputable section

open Set

namespace Canon

variable {M : Type*} [TopologicalSpace M] [T2Space M] {g m : ℕ} {U V F : Set M}
  {c : Fin m → Set M}

/-- A handlebody in a space, with boundary `F`, has a cutting map along curves that bound a disc
system and leave `F` connected. -/
theorem IsHandlebody.nonempty_cuttingMap (hU : IsHandlebody g U)
    (hF : Subtype.val '' manifoldBoundary 3 U = F) (hd : Floer.Heegaard.BoundsDiscSystem U F c)
    (hconn : IsPreconnected (F \ ⋃ i, c i)) : Nonempty (CuttingMap U F c) := by
  obtain ⟨e, he, hdisj, hball⟩ := hd
  have := hU.compactSpace
  obtain ⟨u⟩ := hU.connectedSpace.toNonempty
  exact SlabsInBody.nonempty_cuttingMap (e := e)
    ⟨hU.isTopologicalManifoldWithBoundary, isCompact_iff_compactSpace.2 inferInstance, hF,
      fun i => (he i).1, fun i => (he i).2.1, fun i => (he i).2.2.1, hdisj⟩
    ⟨u.1, u.2⟩ hball hconn fun i => (he i).2.2.2

/-- The first side of a splitting has a cutting map along a disc system with connected
complement. -/
theorem IsHeegaardSplitting.nonempty_cuttingMap_left (h : IsHeegaardSplitting g U V)
    (hd : Floer.Heegaard.BoundsDiscSystem U (U ∩ V) c)
    (hconn : IsPreconnected ((U ∩ V) \ ⋃ i, c i)) : Nonempty (CuttingMap U (U ∩ V) c) :=
  h.isHandlebody_left.nonempty_cuttingMap h.inter_eq_boundary_left hd hconn

/-- The second side of a splitting has a cutting map along a disc system with connected
complement. -/
theorem IsHeegaardSplitting.nonempty_cuttingMap_right (h : IsHeegaardSplitting g U V)
    (hd : Floer.Heegaard.BoundsDiscSystem V (U ∩ V) c)
    (hconn : IsPreconnected ((U ∩ V) \ ⋃ i, c i)) : Nonempty (CuttingMap V (U ∩ V) c) :=
  h.isHandlebody_right.nonempty_cuttingMap h.inter_eq_boundary_right hd hconn

end Canon

end
