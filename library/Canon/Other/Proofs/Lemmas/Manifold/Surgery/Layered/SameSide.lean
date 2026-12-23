import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Handlebody.Genus
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.NodeSystems
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.SameSide.Moves
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.SameSide.Slab
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.Setting

/-!
# Systems bounding discs on one side of a middle surface are joined by neutral steps

A maximal cut system of a middle surface whose curves bound discs below it is joined by neutral
steps to the cores of the saddles of index one, so any two such systems are joined.

## Main results

* `HeegaardFlow.MiddleSurface.SaddleBands.isNeutralChain_cutVertex`;
* `HeegaardFlow.MiddleSurface.isNeutralChain_of_boundsSmoothDiscIn`;
* `SplittingNode.isNeutralChain_of_boundDisjointDiscsIn`: the two sides of a node.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon.HeegaardFlow.MiddleSurface

variable {M : ClosedOrientedManifold 3} {H : HeegaardFlow M} (m : H.MiddleSurface) {n : ℕ}
  (e : Fin n ≃ H.zeros 1)

/-- A system bounding discs below a middle surface is joined to the system of cores. -/
theorem SaddleBands.isNeutralChain_cutVertex {m : H.MiddleSurface} (B : m.SaddleBands)
    (x : CutVertex n m.surface.carrier)
    (hx : ∀ i, BoundsSmoothDiscIn m.lowSide ((fun p => m.collar (p, 0)) '' (x.curve i).range)) :
    (B.cutVertex e).IsNeutralChain x := by
  have := m.connectedSpace
  exact CutVertex.isNeutralChain_of_hasPotential m.surface.orientation
    (x := B.cutVertex e) (he := fun i => B.isAnnularBand (e i))
    (hd := fun i j hij => B.disjoint_range_core fun h => hij (e.injective h))
    (fun _ => rfl) x fun k => B.hasPotential_of_boundsSmoothDiscIn e (hx k)

include e in
/-- Two systems bounding discs below a middle surface are joined by neutral steps. -/
theorem isNeutralChain_of_boundsSmoothDiscIn (x y : CutVertex n m.surface.carrier)
    (hx : ∀ i, BoundsSmoothDiscIn m.lowSide ((fun p => m.collar (p, 0)) '' (x.curve i).range))
    (hy : ∀ i, BoundsSmoothDiscIn m.lowSide ((fun p => m.collar (p, 0)) '' (y.curve i).range)) :
    x.IsNeutralChain y := by
  obtain ⟨B⟩ := m.nonempty_saddleBands
  exact (B.isNeutralChain_cutVertex e x hx).symm.trans (B.isNeutralChain_cutVertex e y hy)

end Canon.HeegaardFlow.MiddleSurface

namespace Canon

/-- Systems bounding disjoint discs on the same side of a node are joined by neutral steps. -/
theorem SplittingNode.isNeutralChain_of_boundDisjointDiscsIn
    {M : ClosedOrientedManifold 3} (N : SplittingNode M) {g : ℕ} (hg : N.genus = g)
    (x y : CutVertex g N.middle.surface.carrier) :
    (BoundDisjointDiscsIn N.middle.lowSide
        (fun i => (fun p => N.middle.collar (p, 0)) '' (x.curve i).range) →
      BoundDisjointDiscsIn N.middle.lowSide
        (fun i => (fun p => N.middle.collar (p, 0)) '' (y.curve i).range) →
      x.IsNeutralChain y) ∧
    (BoundDisjointDiscsIn (closure N.middle.lowSide)ᶜ
        (fun i => (fun p => N.middle.collar (p, 0)) '' (x.curve i).range) →
      BoundDisjointDiscsIn (closure N.middle.lowSide)ᶜ
        (fun i => (fun p => N.middle.collar (p, 0)) '' (y.curve i).range) →
      x.IsNeutralChain y) := by
  subst hg
  refine ⟨fun hx hy => N.middle.isNeutralChain_of_boundsSmoothDiscIn
    (Finset.equivFinOfCardEq rfl).symm x y hx.boundsDiscIn hy.boundsDiscIn, fun hx hy => ?_⟩
  have h2 : (N.flow.reverse.zeros 1).card = N.genus := by
    rw [show N.flow.reverse.zeros 1 = N.flow.zeros 2 from
      N.flow.toLinearZeroFlow.reverse_zeros (by norm_num)]
    exact N.middle.card_zeros_two
  have hrev : ∀ S : Set N.middle.surface.carrier,
      (fun p => N.middle.reverse.collar (p, 0)) '' S = (fun p => N.middle.collar (p, 0)) '' S :=
    fun S => Set.image_congr fun p _ => (N.middle.reverse_collar p 0).trans (by rw [neg_zero])
  refine N.middle.reverse.isNeutralChain_of_boundsSmoothDiscIn
    (Finset.equivFinOfCardEq h2).symm x y ?_ ?_ <;>
  · intro i
    rw [N.middle.lowSide_reverse]
    first
      | exact (congrArg _ (hrev _)).mpr (hx.boundsDiscIn i)
      | exact (congrArg _ (hrev _)).mpr (hy.boundsDiscIn i)

end Canon

end
