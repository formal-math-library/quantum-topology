import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Curves.Reparam
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Pockets.Groups
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Reroute.HalfDisc

/-!
# A patch with one arc is a half disc

A patch of a pocket without discs at which only one arc of the piece lies is a half disc of the
sheet beside the disc of the piece, on the side of the pocket, with that arc as straight side.

## Main results

* `Canon.Sutured.Frame.IsPocket.exists_halfDisc`
-/

noncomputable section

open Set Filter Topology Function Metric
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N] [SimplyConnectedSpace N]
  {O : Set N} {P : Piece N} {φ : N → ℂ} {F : Frame O P} {z : N} {s σ : ℝ} {R : Set N}
  {n : ℕ} {arc part : Fin n → Set N}

/-- A patch with one arc is a half disc of the sheet. -/
theorem Frame.IsPocket.exists_halfDisc (h : F.IsPocket φ z s σ R) (hφ : P.IsSheet φ)
    (hpos : F.IsTransversal φ) (hd : Disjoint R (discSet P F.core F.disc))
    (A : F.HasOuterParts φ z arc part) (hm : P.MeetsEdge φ)
    (hinc : ∀ a : {y | 0 < P.height y ∧ φ y = 1}, Injective (FundamentalGroup.map
      (⟨Set.inclusion fun _ h => h.1, continuous_inclusion _⟩ :
        C({y | 0 < P.height y ∧ φ y = 1}, {y | 0 < P.height y})) a)) {x : N} {j : Fin n}
    (hx : x ∈ arc j)
    (honly : ∀ k, arc k ⊆ connectedComponentIn (closure R ∩ φ ⁻¹' {1}) x → k = j) :
    ∃ f : ℂ → N, F.IsHalfDisc φ (connectedComponentIn (discSet P F.core F.disc) z) s f ∧
      f '' closedBall 0 1 = connectedComponentIn (closure R ∩ φ ⁻¹' {1}) x ∧
      f '' {w | ‖w‖ = 1 ∧ 0 ≤ w.im} = arc j := by
  set C := connectedComponentIn (closure R ∩ φ ⁻¹' {1}) x
  have hxG := h.arc_subset_patches hφ A j hx
  have hjC : arc j ⊆ C := h.arc_subset_patch hφ A hx (mem_connectedComponentIn hxG)
  have hCG : C ⊆ closure R ∩ φ ⁻¹' {1} := connectedComponentIn_subset _ _
  have hCside : ∀ y ∈ C, 0 ≤ P.height y := fun y hy =>
    closure_minimal (fun v hv => (Piece.pos_of_mem_openCut (h.subset hv).1).le)
      (isClosed_le continuous_const P.continuous_height) (hCG hy).1
  have hCneg : ∀ y ∈ C, ∀ i, F.core i y < 0 := fun y hy =>
    h.core_neg_of_mem_closure hφ hpos (hCG hy).1
  have hCK : C ∩ closure (F.openPiece φ z) = arc j := by
    refine Subset.antisymm (fun y hy => ?_) fun y hy => ⟨hjC hy, A.arc_subset_closure j hy⟩
    obtain ⟨k, hk, hkC⟩ := h.exists_arc_of_mem_patch hφ A hy.1 hy.2
    exact honly k hkC ▸ hk
  obtain ⟨g, hg, hgi, hgr⟩ := h.exists_patch hφ hpos hm hinc hxG
  obtain ⟨q, hq, hqi, hqu, hql⟩ := A.exists_discMap j
  obtain ⟨f, hf, hfi, hfr, hfq⟩ := hg.exists_reparam_upper hq (by
    rw [hqu, hgr]
    exact fun y hy => ⟨hjC hy, .inr (A.arc_subset_closure j hy)⟩)
  have hfU : f '' {w | ‖w‖ = 1 ∧ 0 ≤ w.im} = arc j := hfq.image_eq.trans hqu
  have hfC : f '' closedBall 0 1 = C := hfi.trans hgi
  have hfS : f '' sphere 0 1 = C ∩ (P.edge ∪ closure (F.openPiece φ z)) := hfr.trans hgr
  have hlower : f '' {w | ‖w‖ = 1 ∧ w.im ≤ 0} = C ∩ P.edge := by
    refine Subset.antisymm ?_ fun y hy => ?_
    · rintro _ ⟨w, ⟨hw1, hw0⟩, rfl⟩
      obtain ⟨hwC, hwE | hwK⟩ := hfS.le (mem_image_of_mem f (mem_sphere_zero_iff_norm.2 hw1))
      · exact ⟨hwC, hwE⟩
      obtain ⟨v, ⟨hv1, hv0⟩, hvw⟩ := hfU.ge (hCK.le ⟨hwC, hwK⟩)
      obtain rfl : v = w := hf.injOn (mem_closedBall_zero_iff.2 hv1.le)
        (mem_closedBall_zero_iff.2 hw1.le) hvw
      refine ⟨hwC, (hql.le ⟨v, ⟨hv1, hw0⟩, (hfq ⟨hv1, hv0⟩).symm⟩).2.resolve_right fun hc => ?_⟩
      obtain ⟨i, hi⟩ := mem_iUnion.1 hc
      exact (hCneg _ hwC i).ne hi
    · obtain ⟨w, hw, rfl⟩ := hfS.ge ⟨hy.1, .inl hy.2⟩
      rw [mem_sphere_zero_iff_norm] at hw
      refine ⟨w, ⟨hw, not_lt.1 fun hlt => ?_⟩, rfl⟩
      have he : f w = q w := hfq ⟨hw, hlt.le⟩
      have hwp : f w ∈ part j :=
        A.arc_subset_part j (hfU.le (mem_image_of_mem f ⟨hw, hlt.le⟩))
      obtain ⟨v, ⟨hv1, hv0⟩, hvw⟩ := hql.ge ⟨hwp, .inl hy.2⟩
      obtain rfl : v = w := hq.injOn (mem_closedBall_zero_iff.2 hv1.le)
        (mem_closedBall_zero_iff.2 hw.le) (hvw.trans he)
      exact absurd hv0 hlt.not_ge
  refine ⟨f, ⟨⟨z, h.mem.1, rfl⟩, h.sign_eq, hf, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hfC,
    hfU⟩
  · exact hfC.trans_subset fun y hy => ⟨hCside y hy, (hCG hy).2⟩
  · rw [hfC, hfU]
    exact Subset.antisymm (fun y hy => hCK.le ⟨hy.1,
      h.mem_closure_piece_of_mem_discSet hφ hpos hd (hCG hy.1).1 hy.2⟩)
      fun y hy => ⟨hjC hy, A.part_subset_discSet j (A.arc_subset_part j hy)⟩
  · exact hfU.trans_subset ((A.arc_subset_part j).trans (A.part_subset j))
  · rw [hfC, hlower]
  · exact fun y hy => hCneg y (hfC.le hy)
  · rw [hfC]
    exact disjoint_left.2 fun y hy hys => by
      simpa [hys.2] using h.sign_pos_of_mem_closure hφ hpos (hCG hy).1 hys.1
  · rw [hfU]
    exact fun y hy => hpos.transverse y (A.part_subset_discSet j (A.arc_subset_part j hy))
      (A.eq_one_of_mem_arc hy)
  · rw [hfU]
    exact fun y hy h0 => hpos.transverse_edge y (A.part_subset_discSet j (A.arc_subset_part j hy))
      h0 (A.eq_one_of_mem_arc hy)
  · intro y hy hyU
    rw [hfC] at hy
    rw [hfU] at hyU
    filter_upwards [h.eventually_mem_patches hφ hpos (hCG hy) fun hK => hyU (hCK.le ⟨hy, hK⟩),
      h.eventually_mem_patch hφ hpos hy] with v hv hvC hvs
    rw [hfC]
    exact hvC (hv.2 ⟨by simp [show φ v = 1 from hvs.2], hvs.1⟩)
  · rw [hfU, hfC]
    intro y hy
    filter_upwards [h.eventually_mem_patches_arc hφ hpos (A.arc_subset_closure j hy)
      (A.eq_one_of_mem_arc hy), h.eventually_mem_patch hφ hpos (hjC hy)] with v hv hvC hvs
    exact ⟨fun hvC' => (hv.1 (hCG hvC')).2.2,
      fun hvd => hvC (hv.2 ⟨by simp [show φ v = 1 from hvs.2], hvs.1, hvd⟩)⟩

end Canon.Sutured

end
