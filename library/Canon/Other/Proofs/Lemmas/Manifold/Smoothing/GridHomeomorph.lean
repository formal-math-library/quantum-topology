import Canon.Other.Proofs.Lemmas.Manifold.Smoothing.EdgeFill
import Canon.Other.Proofs.Lemmas.Manifold.Smoothing.GridFrame
import Canon.Other.Proofs.Lemmas.Manifold.Smoothing.PieceAssembly
import Canon.Other.Proofs.Lemmas.Manifold.Smoothing.ArcSqueeze
import Canon.Other.Proofs.Lemmas.Topology.BoundedDisplacement

/-!
# The homeomorphism of space of a periodic system of walls

Discs in the rounded rectangles between the walls give, in the line times the torus, thickened
discs and hence a frame map near the frontiers of the pieces of space cut by the grid. Filled in
over the pieces, it is a homeomorphism of space at a bounded distance from the identity, the
identity at the ends and equal to the frame map near the axis.

## Main results

* `Canon.Smoothing.exists_gridFrame_of_walls`
* `Canon.Smoothing.exists_homeomorph_of_frame`
-/

noncomputable section

open Set Function Filter Metric Topology
open scoped Manifold ContDiff

namespace Canon.Smoothing

attribute [-simp] Cone.planeProj_apply Cone.join_apply

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable [ChartedSpace E3 holeFreeTorus] [IsManifold (𝓡 3) ∞ holeFreeTorus]

/-- A periodic system of walls has a frame map. -/
theorem exists_gridFrame_of_walls {W : ∀ k, CellWall (cellMap k)} (hW : IsPeriodicWalls W)
    (hreg : ∀ x ∈ holeFree, 1 ≤ |x 0| → x ∈ regularSet holeQuot) :
    ∃ (U : Set E3) (g : E3 → E3) (C : ℝ), IsOpen U ∧ (∀ i, frontier (gridPiece i) ⊆ U) ∧
      {x | 4 ≤ |x 0|} ⊆ U ∧ ContinuousOn g U ∧ InjOn g U ∧ (∀ x, 4 ≤ |x 0| → g x = x) ∧
      (∀ x ∈ U, |x 0| ≤ 4 → |g x 0| ≤ 4) ∧ (∀ x ∈ U, ‖g x - x‖ ≤ C) ∧
      ∀ x, Cone.planeProj x = 0 → g =ᶠ[𝓝 x] gridChart gridCentre W := by
  obtain ⟨H, hH, hHx⟩ := exists_gridTorusLevel hW hreg
  have : LocallyCompactSpace holeFreeTorus := ChartedSpace.locallyCompactSpace E3 holeFreeTorus
  have : SigmaCompactSpace holeFreeTorus :=
    sigmaCompactSpace_of_locallyCompact_secondCountable
  obtain ⟨d, hd⟩ := exists_discFamily hH
    (ι := fun c : (Fin 2 → Fin 2) × Fin 2 => gridCollar W (edgeRep c.1) c.2)
    (fun c p hp => isLocalDiffeomorphAt_gridCollar hreg _ _ hp)
    (fun c => injOn_gridCollar hW _ _) (pairwise_disjoint_gridCollar hW)
    (fun c p hp => (hHx _ (gridChart_edgePlace_collarPoint_mem _ _ hp)).trans
      (gridLevel_gridCollar _ _ hp))
    (fun c => by
      obtain ⟨F, hF, hFs, hFb, hFo⟩ := exists_edgeFill W (edgeRep c.1) c.2
      have hm : MapsTo F (closedBall 0 1) holeFree := fun z hz =>
        gridOutside_subset_holeFree (hFo z hz)
      refine ⟨holeQuot ∘ F, continuousOn_holeQuot.comp hF hm, fun z hz => ?_, fun z hz => ?_⟩
      · rw [comp_apply, hFs z hz]
        rfl
      · rw [comp_apply, hHx _ (hm (ball_subset_closedBall hz))]
        exact hFb z hz)
  exact exists_gridFrame hW hHx d hd

omit [ChartedSpace E3 holeFreeTorus] [IsManifold (𝓡 3) ∞ holeFreeTorus] in
/-- The frame map fills in to a homeomorphism at a bounded distance from the identity. -/
theorem exists_homeomorph_of_frame {U : Set E3} {g : E3 → E3} {C : ℝ} (hU : IsOpen U)
    (hfr : ∀ i, frontier (gridPiece i) ⊆ U) (hEU : {x | 4 ≤ |x 0|} ⊆ U) (hgc : ContinuousOn g U)
    (hgi : InjOn g U) (hend : ∀ x, 4 ≤ |x 0| → g x = x)
    (hslab : ∀ x ∈ U, |x 0| ≤ 4 → |g x 0| ≤ 4) (hbd : ∀ x ∈ U, ‖g x - x‖ ≤ C) :
    ∃ (G : E3 ≃ₜ E3) (C' : ℝ), (∀ x, ‖G x - x‖ ≤ C') ∧ (∀ x, 4 ≤ |x 0| → G x = x) ∧
      ∀ x, Cone.planeProj x = 0 → (G : E3 → E3) =ᶠ[𝓝 x] g := by
  set p₀ : E3 →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 3)
  have h0 : Continuous fun x : E3 => |x 0| := p₀.continuous.abs
  have hslabeq : {x : E3 | |x 0| ≤ 4} = p₀ ⁻¹' Icc (-4) 4 := by
    ext x; simp [p₀, abs_le]
  have hint : ∀ y : E3, 4 ≤ |y 0| → y ∉ interior {x : E3 | |x 0| ≤ 4} := fun y hy h => by
    rw [hslabeq, ← (p₀.isOpenMap fun t => ⟨EuclideanSpace.single 0 t, by simp [p₀]⟩
      ).preimage_interior_eq_interior_preimage p₀.continuous, interior_Icc] at h
    exact (abs_lt.2 (h : y 0 ∈ Ioo (-4 : ℝ) 4)).not_ge hy
  have hconv : Convex ℝ {x : E3 | |x 0| ≤ 4} := by
    rw [hslabeq]
    exact (convex_Icc _ _).linear_preimage p₀.toLinearMap
  have hp₀ : p₀ ≠ 0 := fun h => by
    simpa [p₀] using congrArg (fun f : E3 →L[ℝ] ℝ => f (EuclideanSpace.single 0 1)) h
  have hin : ∀ i, g '' (U ∩ gridPiece i) ⊆ {x : E3 | |x 0| ≤ 4} := by
    rintro i _ ⟨x, ⟨hxU, hxK⟩, rfl⟩
    exact hslab x hxU hxK.1
  have htop : ∀ i, ∀ x ∈ U ∩ gridPiece i,
      p₀ (g x) ≤ p₀ (g (Cone.join (4, gridFaceCentre i))) := fun i x hx => by
    rw [hend (Cone.join (4, gridFaceCentre i)) (by simp [Cone.join_apply])]
    exact ((le_abs_self _).trans (hslab x hx.1 hx.2.1)).trans_eq (by simp [p₀, Cone.join_apply])
  obtain ⟨G, hG, hGi, ⟨V, hV, hVsub, hVeq⟩, hGK⟩ :=
    exists_injective_extension_of_pieces (E := E3)
      (by rw [rank_eq_card_basis (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis]; norm_num)
      (K := gridPiece) (c := gridPieceCentre) isCompact_gridPiece gridPieceCentre_mem_interior
      lineMap_mem_interior_gridPiece locallyFinite_gridPiece disjoint_interior_gridPiece
      (isClosed_le continuous_const h0) iUnion_gridPiece_union hU hfr hEU hgc hgi
      hconv (isClosed_le h0 continuous_const) hin (fun y hy => by rw [hend y hy]; exact hint y hy)
      (fun i => ⟨p₀, hp₀, Cone.join (4, gridFaceCentre i), join_four_mem_frontier_gridPiece i,
        htop i⟩) exists_reach_gridPiece
  -- the bound
  have hpiece : ∀ i, ∀ x ∈ gridPiece i, ‖x - gridPieceCentre i‖ ≤ 24 := fun i x hx => by
    have h1 : ‖Cone.planeProj x - gridFaceCentre i‖ ≤ 20 := by
      have := gridFace_subset_closedBall i hx.2
      have := gridFace_subset_closedBall i (gridFaceCentre_mem i)
      rw [mem_closedBall, dist_eq_norm] at *
      linarith [norm_sub_le_norm_sub_add_norm_sub (Cone.planeProj x)
        (gridCentre (Sum.elim id id i)) (gridFaceCentre i),
        norm_sub_rev (gridCentre (Sum.elim id id i)) (gridFaceCentre i)]
    refine (norm_le_abs_add_norm_planeProj _).trans ?_
    rw [gridPieceCentre, map_sub, Cone.planeProj_join, PiLp.sub_apply]
    simp only [Cone.join_apply, Matrix.cons_val_zero, sub_zero]
    linarith [hx.1]
  have hbound : ∀ x, ‖G x - x‖ ≤ 2 * (|C| + 30) := fun x => by
    rcases iUnion_gridPiece_union.ge (mem_univ x) with hx | hx
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hx
      have h := hGK i (closedBall (gridPieceCentre i) (|C| + 24)) (convex_closedBall _ _)
        isClosed_closedBall (by
          rintro _ ⟨y, hy, rfl⟩
          rw [mem_closedBall, dist_eq_norm]
          linarith [norm_sub_le_norm_sub_add_norm_sub (g y) y (gridPieceCentre i),
            hbd y (hfr i hy), hpiece i y ((isClosed_gridPiece i).frontier_subset hy),
            le_abs_self C]) ⟨x, hi, rfl⟩
      rw [mem_closedBall, dist_eq_norm] at h
      linarith [norm_sub_le_norm_sub_add_norm_sub (G x) (gridPieceCentre i) x,
        norm_sub_rev (gridPieceCentre i) x, hpiece i x hi, abs_nonneg C]
    · rw [hVeq (hVsub (.inr hx)), hend x hx, sub_self, norm_zero]
      positivity
  obtain ⟨e, he⟩ := Canon.exists_homeomorph_of_bounded_displacement hG hGi hbound
  refine ⟨e, 2 * (|C| + 30), fun x => by rw [he]; exact hbound x, fun x hx => ?_, fun x hx => ?_⟩
  · rw [he, hVeq (hVsub (.inr hx)), hend x hx]
  · rw [he]
    refine eventually_of_mem (hV.mem_nhds (hVsub ?_)) hVeq
    rcases le_total 4 |x 0| with ht | ht
    · exact .inr ht
    · exact .inl (mem_iUnion.2 ⟨_, mem_frontier_gridPiece_of_norm_eq (k := 0) ht
        (by rw [hx, zero_sub, norm_neg, norm_gridCentre_zero])⟩)

end Canon.Smoothing

end
