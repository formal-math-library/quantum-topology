import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.TwistedBundle.SlabCuts
import Canon.Other.Proofs.Lemmas.Topology.IndexTwoPaths

/-!
# A ball meets the outer colour in two pieces at most

When the group of the connected boundary has index two in that of the manifold, of three points
of the outer colour in one ball two are joined in the boundary along a path homotopic to one in
the ball. If the band is boundary incompressible and the colour reaches each face along one arc,
these two are then in one piece of the colour in the ball.

## Main results

* `Canon.Carving.encard_outer_pieces_le`
-/

noncomputable section

open Set Metric Function Topology
open scoped Manifold unitInterval
open Path.Homotopic (Quotient)
open Path.Homotopic.Quotient renaming mk → qmk

namespace Canon.Carving

variable {W : Type} [TopologicalSpace W] [T2Space W] [CompactSpace W] {K : Carving W}

/-- Points of the outer colour in one ball that are joined in the boundary along a path homotopic
to one in the ball are in one piece of the colour in the ball. -/
theorem IsFaceUniqueIn.mem_connectedComponentIn_ball_inter_outer [ConnectedSpace W]
    (hW : IsTopologicalManifoldWithBoundary 3 W) [PreconnectedSpace (manifoldBoundary 3 W)]
    (hface : K.IsFaceUniqueIn K.outer) (ht : K.IsTransverse) (hbi : K.IsBoundaryIncompressible)
    {z : W} {x y : manifoldBoundary 3 W} (hx : x.1 ∈ connectedComponentIn K.balls z ∩ K.outer)
    (hy : y.1 ∈ connectedComponentIn K.balls z ∩ K.outer) {γ : Path x.1 y.1}
    (hγ : ∀ t, γ t ∈ connectedComponentIn K.balls z) {η : Quotient x y}
    (hη : η.map ⟨Subtype.val, continuous_subtype_val⟩ = qmk γ) :
    y.1 ∈ connectedComponentIn (connectedComponentIn K.balls z ∩ K.outer) x.1 := by
  induction η using Path.Homotopic.Quotient.ind with | mk α => ?_
  have hsub := connectedComponentIn_subset K.balls z
  let β : Path (⟨x.1, hx.2.2⟩ : K.body) ⟨y.1, hy.2.2⟩ :=
    ⟨⟨fun t => ⟨γ t, (hsub (hγ t)).1⟩, γ.continuous.subtype_mk _⟩,
      Subtype.ext γ.source, Subtype.ext γ.target⟩
  obtain ⟨α', hα', h'⟩ := hbi.exists_path_outer hW hx.2 hy.2 (α.map continuous_subtype_val)
    (fun t => (α t).2) β (Path.Homotopic.Quotient.exact hη)
  obtain ⟨δ, hδ⟩ := hface.exists_path_outer_balls hW ht hx.2 hy.2 (hsub hx.1) (hsub hy.1) α' β
    hα' (fun t => hsub (hγ t)) h'
  refine (isPreconnected_range δ.continuous).subset_connectedComponentIn ⟨0, δ.source⟩ ?_
    ⟨1, δ.target⟩
  have h1 := (isPreconnected_range δ.continuous).subset_connectedComponentIn ⟨0, δ.source⟩
    (range_subset_iff.2 fun t => (hδ t).2)
  rintro _ ⟨t, rfl⟩
  exact ⟨connectedComponentIn_eq hx.1 ▸ h1 (mem_range_self t), (hδ t).1⟩

/-- When the band is boundary incompressible, the outer colour reaches each face along one arc and
the boundary is connected with group of index two, a ball meets the outer colour in two pieces at
most. -/
theorem encard_outer_pieces_le [ConnectedSpace W] (hW : IsTopologicalManifoldWithBoundary 3 W)
    [PreconnectedSpace (manifoldBoundary 3 W)]
    (hidx : ∀ x : manifoldBoundary 3 W, (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(manifoldBoundary 3 W, W)) x).range.index = 2)
    (ht : K.IsTransverse) (hface : K.IsFaceUniqueIn K.outer) (hbi : K.IsBoundaryIncompressible) :
    ∀ z ∈ K.balls, ∀ s : Set W, s ⊆ connectedComponentIn K.balls z ∩ K.outer →
      (∀ x ∈ s, ∀ y ∈ s, y ∈ connectedComponentIn (connectedComponentIn K.balls z ∩ K.outer) x →
        x = y) → s.encard ≤ 2 := by
  intro z hz s hs hsep
  by_contra hlt
  obtain ⟨t, hts, ht3⟩ := exists_subset_encard_eq
    (k := 3) (Order.add_one_le_of_lt (not_le.1 hlt))
  obtain ⟨x, y, w, hxy, hxw, hyw, rfl⟩ := encard_eq_three.1 ht3
  simp only [insert_subset_iff, singleton_subset_iff] at hts
  obtain ⟨hx, hy, hw⟩ := hts
  have hpc : IsPathConnected (connectedComponentIn K.balls z) := by
    obtain ⟨ψ⟩ := K.nonempty_homeomorph_ball z hz
    have : PathConnectedSpace (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
      isPathConnected_iff_pathConnectedSpace.1
        ((convex_closedBall _ 1).isPathConnected ⟨0, mem_closedBall_self zero_le_one⟩)
    exact isPathConnected_iff_pathConnectedSpace.2
      (ψ.symm.surjective.pathConnectedSpace ψ.symm.continuous)
  obtain ⟨γ, hγ⟩ := hpc.joinedIn x (hs hx).1 y (hs hy).1
  obtain ⟨γ', hγ'⟩ := hpc.joinedIn x (hs hx).1 w (hs hw).1
  let x' : manifoldBoundary 3 W := ⟨x, (hs hx).2.1⟩
  let y' : manifoldBoundary 3 W := ⟨y, (hs hy).2.1⟩
  let w' : manifoldBoundary 3 W := ⟨w, (hs hw).2.1⟩
  have := (hW.isClosedTopologicalManifold_boundary (m := 1)).isTopologicalManifoldWithBoundary
    |>.locallyPathConnectedSpace
  have : Nonempty (manifoldBoundary 3 W) := ⟨x'⟩
  have : PathConnectedSpace (manifoldBoundary 3 W) :=
    pathConnectedSpace_iff_connectedSpace.2 { toNonempty := inferInstance }
  rcases exists_map_eq_of_index_two _ (hidx x') (b := y') (c := w') (qmk γ) (qmk γ') with
    ⟨η, hη⟩ | ⟨η, hη⟩ | ⟨η, hη⟩
  · exact hxy (hsep x hx y hy
      (hface.mem_connectedComponentIn_ball_inter_outer hW ht hbi (hs hx) (hs hy) hγ hη))
  · exact hxw (hsep x hx w hw
      (hface.mem_connectedComponentIn_ball_inter_outer hW ht hbi (hs hx) (hs hw) hγ' hη))
  · rw [← Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.mk_trans] at hη
    exact hyw (hsep y hy w hw
      (hface.mem_connectedComponentIn_ball_inter_outer hW ht hbi (x := y') (y := w') (hs hy)
        (hs hw)
        (fun t => by
          have : γ.symm.trans γ' t ∈ range (γ.symm.trans γ') := mem_range_self t
          rw [Path.trans_range, Path.symm_range] at this
          rcases this with ⟨u, e⟩ | ⟨u, e⟩ <;> simp only [← e, hγ, hγ']) hη))

end Canon.Carving

end
