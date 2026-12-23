import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.BandPush
import Canon.Other.Proofs.Lemmas.Topology.ClosedUnionConnected

/-!
# The cores of a frame at cuts of small width

Let a sheet be transversal to a frame. At small widths each core meets the cut in a connected set
and the edge of the cut in a disc off the new sutures; its edge in the cut, less the discs, is
connected, and what of the bottom of each square lies in the cut is connected and not empty.

## Main results

* `Canon.Sutured.Frame.IsTransversal.eventually_cut_cores`
-/

noncomputable section

open Set Metric Filter Topology Function
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [T2Space N] [IsManifold (𝓡 3) ∞ N] {O : Set N} {P : Piece N} {φ : N → ℂ} {F : Frame O P}

omit [T2Space N] [IsManifold (𝓡 3) ∞ N] in
/-- The part of a core in the piece is connected. -/
theorem Frame.isConnected_core_side (F : Frame O P) (i : Fin F.card) :
    IsConnected {x | 0 ≤ P.height x ∧ 0 ≤ F.core i x} := by
  obtain ⟨e⟩ := F.mouth i
  have hconn : IsConnected {x | P.height x = 0 ∧ 0 ≤ F.core i x} := by
    have : ConnectedSpace (closedBall (0 : ℂ) 1) := isConnected_iff_connectedSpace.1
      ((convex_closedBall (0 : ℂ) 1).isConnected (nonempty_closedBall.2 zero_le_one))
    have : ConnectedSpace {x | P.height x = 0 ∧ 0 ≤ F.core i x} :=
      e.symm.surjective.connectedSpace e.symm.continuous
    exact isConnected_iff_connectedSpace.2 this
  refine ⟨hconn.1.mono fun x hx => ⟨hx.1.ge, hx.2⟩,
    isPreconnected_of_union_of_inter (B := {x | P.height x ≤ 0 ∧ 0 ≤ F.core i x}) ?_ ?_ ?_ ?_⟩
  · exact (isClosed_le continuous_const P.continuous_height).inter
      (isClosed_le continuous_const (F.continuous_core i))
  · exact (isClosed_le P.continuous_height continuous_const).inter
      (isClosed_le continuous_const (F.continuous_core i))
  · convert (F.isStage i).isConnected.2 using 1
    ext x
    exact ⟨fun h => h.elim (·.2) (·.2), fun h =>
      (le_total 0 (P.height x)).imp (fun h' => ⟨h', h⟩) fun h' => ⟨h', h⟩⟩
  · convert hconn.2 using 1
    ext x
    exact ⟨fun h => ⟨le_antisymm h.2.1 h.1.1, h.1.2⟩, fun h => ⟨⟨h.1.ge, h.2⟩, h.1.le, h.2⟩⟩

namespace Frame.IsTransversal

variable [SigmaCompactSpace N] (hφ : P.IsSheet φ) (hpos : F.IsTransversal φ)
include hφ hpos

omit hφ [SigmaCompactSpace N] [T2Space N] [IsManifold (𝓡 3) ∞ N] in
/-- In a core the new suture function vanishes only where the height of the cuts is positive. -/
private theorem pos_of_cutSign_eq_zero {i : Fin F.card} {x : N} (hx : 0 ≤ P.height x)
    (hk : 0 ≤ F.core i x) (h0 : P.cutSign φ x = 0) :
    0 < Piece.cutGauge φ x * P.height x := by
  have hg : 0 < Piece.cutGauge φ x :=
    Complex.normSq_pos.2 (sub_ne_zero.2 (hpos.off_cores i x hx hk))
  refine mul_pos hg (hx.lt_of_ne fun h => F.mouth_off_sutures i x h.symm hk ?_)
  rw [Piece.cutSign, ← h, zero_mul, sub_zero, mul_eq_zero] at h0
  exact h0.resolve_left hg.ne'

/-- At small widths: in the cut each core is connected and has a disc off the new sutures as its
mouth, its edge off the discs is connected, and the bottom of each square is in the cut
connected and not empty. -/
theorem eventually_cut_cores :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      (∀ i, IsConnected {x | 0 ≤ P.height x ∧ 0 ≤ F.core i x ∧ 0 ≤ P.cutHeight φ δ x}) ∧
      (∀ i, Nonempty ({x | P.cutHeight φ δ x = 0 ∧ 0 ≤ P.height x ∧ 0 ≤ F.core i x} ≃ₜ
        closedBall (0 : ℂ) 1)) ∧
      (∀ i x, 0 ≤ P.height x → 0 ≤ F.core i x → P.cutHeight φ δ x = 0 → P.cutSign φ x ≠ 0) ∧
      (∀ i, IsPreconnected {x | 0 < P.cutHeight φ δ x ∧ F.core i x = 0 ∧ F.disc x ≠ 1}) ∧
      ∀ x ∈ discSet P F.core F.disc,
        IsPreconnected (connectedComponentIn (discSet P F.core F.disc) x ∩
          {y | 0 ≤ P.cutHeight φ δ y} ∩ {y | ∃ i, F.core i y = 0}) ∧
        ((connectedComponentIn (discSet P F.core F.disc) x ∩ {y | ∃ i, F.core i y = 0}).Nonempty →
          (connectedComponentIn (discSet P F.core F.disc) x ∩
            {y | 0 ≤ P.cutHeight φ δ y} ∩ {y | ∃ i, F.core i y = 0}).Nonempty) := by
  obtain ⟨η, hη, hdef⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 (hpos.eventually_deformation_core hφ)
  have hu : Continuous fun y => Piece.cutGauge φ y * P.height y :=
    (Piece.contMDiff_cutGauge hφ.contMDiff).continuous.mul P.continuous_height
  -- the new sutures stay away from the cores
  have hsig : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ i x, 0 ≤ P.height x → 0 ≤ F.core i x →
      P.cutSign φ x = 0 → δ < Piece.cutGauge φ x * P.height x := by
    refine eventually_all.2 fun i => ?_
    have hK : IsCompact ({x | 0 ≤ P.height x ∧ 0 ≤ F.core i x} ∩ {x | P.cutSign φ x = 0}) :=
      (P.isCompact_side.inter_right (isClosed_le continuous_const (F.continuous_core i))
        ).inter_right
        (isClosed_eq (Piece.contMDiff_cutSign hφ.contMDiff).continuous continuous_const)
    obtain ⟨m, hm, hmK⟩ := hK.exists_forall_le' hu.continuousOn
      fun x hx => hpos.pos_of_cutSign_eq_zero hx.1.1 hx.1.2 hx.2
    filter_upwards [Ioo_mem_nhdsGT hm] with δ hδ x h1 h2 h3
    exact hδ.2.trans_le (hmK x ⟨⟨h1, h2⟩, h3⟩)
  filter_upwards [hsig, Ioo_mem_nhdsGT hη] with δ hs hδ
  have hside : ∀ {x}, 0 < Piece.cutGauge φ x * P.height x → 0 < P.height x := fun h =>
    pos_of_mul_pos_right h (Complex.normSq_nonneg _)
  have hmem : ∀ {x}, 0 ≤ P.cutHeight φ δ x ↔ δ ≤ Piece.cutGauge φ x * P.height x :=
    fun {x} => sub_nonneg
  refine ⟨fun i => ?_, fun i => ?_, fun i x h1 h2 h0 h3 => ?_, fun i => ?_, fun x hx => ?_⟩
  · obtain ⟨H, hH, -, hfix, hmove, -⟩ := hdef ⟨hη, le_rfl⟩ i δ hδ.1.le hδ.2.le
    convert (F.isConnected_core_side i).image (fun y => H (1, y))
      (hH.comp (continuous_const.prodMk continuous_id)).continuousOn using 1
    ext y
    refine ⟨fun hy => ⟨y, ⟨hy.1, hy.2.1⟩, hfix y (hmem.1 hy.2.2) 1⟩, ?_⟩
    rintro ⟨z, hz, rfl⟩
    obtain ⟨h1, h2⟩ := hmove z hz.1 hz.2
    exact ⟨(h2 1 ⟨zero_le_one, le_rfl⟩).1, (h2 1 ⟨zero_le_one, le_rfl⟩).2.1, hmem.2 h1⟩
  · obtain ⟨H, -, -, -, -, ⟨e⟩⟩ := hdef ⟨hη, le_rfl⟩ i δ hδ.1.le hδ.2.le
    obtain ⟨d⟩ := F.mouth i
    refine ⟨((Homeomorph.setCongr ?_).trans e.symm).trans d⟩
    ext y
    simp only [mem_ofPred_eq, Piece.cutHeight, sub_eq_zero]
  · exact ((hs i x h1 h2 h3).ne' (sub_eq_zero.1 h0))
  · -- the edge of the core is swept onto its part above each higher level
    refine isPreconnected_of_forall_pair fun y hy z hz => ?_
    obtain ⟨b, hbδ, hbη, hby, hbz⟩ : ∃ b, δ < b ∧ b ≤ η ∧
        b ≤ Piece.cutGauge φ y * P.height y ∧ b ≤ Piece.cutGauge φ z * P.height z :=
      ⟨min η (min (Piece.cutGauge φ y * P.height y) (Piece.cutGauge φ z * P.height z)),
        lt_min hδ.2 (lt_min (sub_pos.1 hy.1) (sub_pos.1 hz.1)), min_le_left _ _,
        (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
    obtain ⟨H, hH, -, hfix, hmove, -⟩ := hdef ⟨hη, le_rfl⟩ i b (hδ.1.trans hbδ).le hbη
    have hpre : ∀ w, w ∈ {x | 0 < P.cutHeight φ δ x ∧ F.core i x = 0 ∧ F.disc x ≠ 1} →
        w ∈ {x | 0 < P.height x ∧ F.core i x = 0 ∧ F.disc x ≠ 1} := fun w hw =>
      ⟨hside (hδ.1.trans (sub_pos.1 hw.1)), hw.2⟩
    refine ⟨(fun w => H (1, w)) '' {x | 0 < P.height x ∧ F.core i x = 0 ∧ F.disc x ≠ 1}, ?_,
      ⟨y, hpre y hy, hfix y hby 1⟩, ⟨z, hpre z hz, hfix z hbz 1⟩,
      (F.isPreconnected_collar i).image _
        (hH.comp (continuous_const.prodMk continuous_id)).continuousOn⟩
    rintro _ ⟨w, ⟨hw0, hwk, hwd⟩, rfl⟩
    obtain ⟨h1, h2⟩ := hmove w hw0.le hwk.ge
    obtain ⟨h3, -, h4, h5⟩ := h2 1 ⟨zero_le_one, le_rfl⟩
    refine ⟨sub_pos.2 (hbδ.trans_le h1), h4.2 hwk, fun h => hwd ?_⟩
    have hoff : H (1, w) ∈ offCores P F.core := ⟨h3, fun j => by
      rcases eq_or_ne j i with rfl | hne
      · exact (h4.2 hwk).le
      · exact le_of_not_gt fun hj => (F.disjoint hne).le_bot ⟨hj.le, (h4.2 hwk).ge⟩⟩
    exact ((h5 hwk).1 ⟨hoff, h⟩).2
  · set D := connectedComponentIn (discSet P F.core F.disc) x
    set V := {y | 0 ≤ P.cutHeight φ δ y}
    set Z := {y | ∃ i, F.core i y = 0}
    rcases (D ∩ Z).eq_empty_or_nonempty with he | ⟨x₁, hx₁, i, hi⟩
    · have : D ∩ V ∩ Z = ∅ := subset_empty_iff.1 (he ▸ fun y hy => ⟨hy.1.1, hy.2⟩)
      exact ⟨this ▸ isPreconnected_empty, fun h => absurd h (by simp [he])⟩
    have hDZ : D ∩ Z ⊆ {y | F.core i y = 0} := fun y ⟨hy, j, hj⟩ =>
      F.eq_of_core_eq_zero_of_mem_disc ⟨x, hx, rfl⟩ hx₁ hi hy hj ▸ hj
    obtain ⟨H, hH, hH0, hfix, hmove, -⟩ := hdef ⟨hη, le_rfl⟩ i δ hδ.1.le hδ.2.le
    set r := fun w => H (1, w)
    have himage : r '' (D ∩ Z) ⊆ D ∩ V ∩ Z := by
      rintro _ ⟨w, hw, rfl⟩
      have hwD := connectedComponentIn_subset _ _ hw.1
      have hwi : F.core i w = 0 := hDZ hw
      obtain ⟨h1, h2⟩ := hmove w hwD.1.1 hwi.ge
      have hpath : (fun t => H (t, w)) '' Icc (0 : ℝ) 1 ⊆ discSet P F.core F.disc :=
        image_subset_iff.2 fun t ht => ((h2 t ht).2.2.2 hwi).2 hwD
      refine ⟨⟨?_, hmem.2 h1⟩, i, (h2 1 ⟨zero_le_one, le_rfl⟩).2.2.1.2 hwi⟩
      rw [show D = connectedComponentIn (discSet P F.core F.disc) w from
        connectedComponentIn_eq hw.1]
      refine (isPreconnected_Icc.image _ (hH.comp
        (continuous_id.prodMk continuous_const)).continuousOn).subset_connectedComponentIn
          ⟨0, ⟨le_rfl, zero_le_one⟩, hH0 w⟩ hpath ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
    have hpre : IsPreconnected (r '' (D ∩ Z)) := (F.isPreconnected_bottom x hx).image _
      (hH.comp (continuous_const.prodMk continuous_id)).continuousOn
    refine ⟨?_, fun _ => ⟨r x₁, himage ⟨x₁, ⟨hx₁, i, hi⟩, rfl⟩⟩⟩
    rw [← Subset.antisymm himage fun w hw => ⟨w, ⟨hw.1.1, hw.2⟩, hfix w (hmem.1 hw.1.2) 1⟩]
    exact hpre

end Frame.IsTransversal

end Canon.Sutured

end
