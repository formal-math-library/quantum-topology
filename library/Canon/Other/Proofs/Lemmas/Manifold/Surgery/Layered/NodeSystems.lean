import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Splitting.SplittingNode
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.MiddleSide
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.SideDiscs
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.Setting

/-!
# The two systems of a middle surface

Diffeomorphisms carry collars of sides to collars of sides. The cores of the saddles of the two
indices of a middle surface are maximal cut systems bounding disjoint discs below and above.

## Main results

* `IsSideCollar.image`: the image of a collar of a side;
* `SplittingNode.exists_systems`: the systems.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon

/-- A diffeomorphism carries a collar of a side to a collar of the image. -/
theorem IsSideCollar.image {X Y : Type*} [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X] [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] {F : Type} [TopologicalSpace F]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] {C : F × ℝ → X} {U : Set X}
    (h : IsSideCollar C U) (f : X ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y) : IsSideCollar (f ∘ C) (f '' U) := by
  have he : ⇑f.toHomeomorph = f := rfl
  refine ⟨fun z => (h.isLocalDiffeomorph z).comp _ _ (f.isLocalDiffeomorph _),
    f.injective.comp h.injective, fun p t => (f.injective.mem_set_image).trans (h.mem_iff p t),
    he ▸ (f.toHomeomorph.isOpenMap _ h.isOpen), ?_⟩
  rw [← he, ← f.toHomeomorph.image_frontier, h.frontier_eq, he, image_comp]

/-- A node has maximal cut systems bounding disjoint discs in the two sides. -/
theorem SplittingNode.exists_systems {M : ClosedOrientedManifold 3} (N : SplittingNode M) :
    ∃ x y : CutVertex N.genus N.middle.surface.carrier,
      BoundDisjointDiscsIn N.middle.lowSide
        (fun i => (fun p => N.middle.collar (p, 0)) '' (x.curve i).range) ∧
      BoundDisjointDiscsIn (closure N.middle.lowSide)ᶜ
        fun i => (fun p => N.middle.collar (p, 0)) '' (y.curve i).range := by
  have := N.middle.connectedSpace
  obtain ⟨B⟩ := N.middle.nonempty_saddleBands
  obtain ⟨B'⟩ := N.middle.reverse.nonempty_saddleBands
  have h2 : (N.flow.reverse.zeros 1).card = N.genus := by
    rw [show N.flow.reverse.zeros 1 = N.flow.zeros 2 from
      N.flow.toLinearZeroFlow.reverse_zeros (by norm_num)]
    refine N.middle.card_zeros_two_eq fun n x y hx hy => ?_
    obtain ⟨T, hT, h⟩ := exists_isTwistGenerated_image_eq N.middle.surface.orientation hx hy
    exact ⟨T, hT.contMDiff.continuous, hT.bijective, h⟩
  set e : Fin N.genus ≃ N.flow.zeros 1 := (Finset.equivFinOfCardEq rfl).symm
  set e' : Fin N.genus ≃ N.flow.reverse.zeros 1 := (Finset.equivFinOfCardEq h2).symm
  refine ⟨B.cutVertex e, B'.cutVertex e', B.boundDisjointDiscsIn_lowSide e.injective, ?_⟩
  rw [N.middle.closure_lowSide.2]
  exact HeegaardFlow.MiddleSurface.boundDisjointDiscsIn_highSide B' e'.injective

end Canon

end
