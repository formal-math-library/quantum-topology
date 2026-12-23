import Canon.Other.Proofs.Lemmas.Knot.Flyping.Extraction.CellsDrawing
import Canon.Other.Proofs.Lemmas.Knot.Flyping.Extraction.Correspondence.Graph

/-!
# Going round a white face past the items of a drawn system

At each item a white face has two directions along its boundary, to the next point of the
vertical arc or of the trace on either side. Round the face the gaps have marks, joined to the
beginnings of these directions and across the seams by parts of the boundary free of items.

## Main definitions

* `Canon.Flyping.FrameCells.sideTarget`: the point that a side of an item looks to.
* `Canon.Flyping.Marks.sideGap`: the gap on a side of an item.
* `Canon.Flyping.FrameCells.FaceRound`: the marks round a face.

## Main results

* `Canon.Flyping.FrameCells.IsDrawn.nonempty_faceRound`
-/

noncomputable section

namespace Canon.Flyping

open Finset TriangleSurface PLDisc Relation Filter Topology

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- The gap on a side of an item: `true` for the gap after it. -/
def Marks.sideGap {C : Type} {F : Frame C} (M : Marks F) (i : M.FaceItem) (b : Bool) : M.Gap :=
  bif b then M.faceAfter i else M.faceBefore i

namespace FrameCells

variable [DecidableEq E] {C : Type} {F : Frame C} {S : FrameCells F E} {T R : Finset (Finset E)}

/-- The point that a side of an item looks to: along the vertical arc of an event, or along the
trace at an endpoint. -/
def sideTarget {M : Marks F} (Tr : S.Trace T M) (node : M.FaceItem → E) :
    M.FaceItem → Bool → E
  | .inl p, b => Tr.rim p.1 (bif b then Tr.endPlace p - 1 else Tr.endPlace p + 1)
  | .inr v, b =>
    S.axis v.1.1 (⌊S.axisPlace v.1.1 (node (.inr v))⌋₊ + bif b then 1 else 0)

/-- Marks in the gaps round a white face, joined along free parts of its boundary. -/
structure FaceRound {M : Marks F} (Tr : S.Trace T M) (node : M.FaceItem → E) (l : C × Bool) where
  /-- A mark in each gap. -/
  mid : M.Gap → E
  node_injective : ∀ p q, EqvGen (fun a b => F.whiteNext a = b) (M.faceCorner p) l →
    EqvGen (fun a b => F.whiteNext a = b) (M.faceCorner q) l → node p = node q → p = q
  mid_mem : ∀ g, M.WhiteGapOn l g → mid g ∈ edgeSpace (boundary (S.white l)) ∧
    ∀ q, EqvGen (fun a b => F.whiteNext a = b) (M.faceCorner q) l → node q ≠ mid g
  path : ∀ p, EqvGen (fun a b => F.whiteNext a = b) (M.faceCorner p) l → ∀ b,
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∃ K : Set E, IsPreconnected K ∧ K ⊆ edgeSpace (boundary (S.white l)) ∧
      (∀ q, EqvGen (fun a b => F.whiteNext a = b) (M.faceCorner q) l → node q ∉ K) ∧
      mid (M.sideGap p b) ∈ K ∧ node p + t • (sideTarget Tr node p b - node p) ∈ K
  seam : ∀ g g', M.FaceSeam g g' → M.WhiteGapOn l g → ∃ K : Set E, IsPreconnected K ∧
    K ⊆ edgeSpace (boundary (S.white l)) ∧
      (∀ q, EqvGen (fun a b => F.whiteNext a = b) (M.faceCorner q) l → node q ∉ K) ∧
      mid g ∈ K ∧ mid g' ∈ K

namespace IsDrawn

variable {A : ArcSystem F} {Tr : S.Trace T A.toMarks} {node : A.FaceItem → E}

/-- **The marks round a face.** -/
theorem nonempty_faceRound (hA : S.IsDrawn R A Tr node) (hred : F.IsReduced) (l : C × Bool) :
    Nonempty (FaceRound Tr node l) := by
  classical
  set node' : A.TopPoint → E := Sum.elim node fun q => Tr.rim q.1 (Tr.letterPlace q)
  have hend : ∀ p, node' (.inl (.inl p)) = Tr.rim p.1 (Tr.endPlace p) := hA.node_end
  have hmem : ∀ v : A.Event, node' (.inl (.inr v)) ∈ S.axisPoints R v.1.1 := hA.node_mem
  have hmono : ∀ k : C × Bool,
      StrictMono fun i => S.axisPlace k.1 (node' (.inl (.inr ⟨k, i⟩))) := hA.node_mono
  set B := hA.isCut.whiteSides hred Tr hmem hmono l
  have hnode : ∀ s j, node (B.item s j) = B.point s (B.place s j) :=
    hA.isCut.node_item_whiteSides hred Tr hmem hmono hend l
  obtain ⟨L⟩ := B.nonempty_landmarks hnode
  -- from the neighbour of a point on its track to the point
  have extend : ∀ {p a m u : E} {r : ℝ}, 0 < r → a = p + r • (u - p) → u ≠ p →
      segment ℝ a p ⊆ edgeSpace (boundary (S.white l)) →
      (∀ q, EqvGen (fun a b => F.whiteNext a = b) (A.faceCorner q) l →
        node q ∈ segment ℝ a p → node q = p) →
      (∃ K : Set E, IsPreconnected K ∧ K ⊆ edgeSpace (boundary (S.white l)) ∧
        (∀ q, EqvGen (fun a b => F.whiteNext a = b) (A.faceCorner q) l → node q ∉ K) ∧
        m ∈ K ∧ a ∈ K) →
      ∀ᶠ t : ℝ in 𝓝[>] 0, ∃ K : Set E, IsPreconnected K ∧
        K ⊆ edgeSpace (boundary (S.white l)) ∧
        (∀ q, EqvGen (fun a b => F.whiteNext a = b) (A.faceCorner q) l → node q ∉ K) ∧
        m ∈ K ∧ p + t • (u - p) ∈ K := by
    rintro p a m u r hr rfl hu hseg hfree ⟨K, hK, hKs, hKn, hmK, haK⟩
    filter_upwards [Ioo_mem_nhdsGT hr] with t ht
    set y := p + t • (u - p) with hy
    have hys : segment ℝ (p + r • (u - p)) y ⊆ segment ℝ (p + r • (u - p)) p := by
      refine (convex_segment _ _).segment_subset (left_mem_segment ℝ _ _) ?_
      refine ⟨t / r, 1 - t / r, (div_pos ht.1 hr).le,
        sub_nonneg.2 ((div_le_one hr).2 ht.2.le), add_sub_cancel _ _, ?_⟩
      rw [hy, smul_add, smul_smul, div_mul_cancel₀ _ hr.ne', add_right_comm, ← add_smul,
        add_sub_cancel, one_smul]
    refine ⟨K ∪ segment ℝ (p + r • (u - p)) y,
      hK.union _ haK (left_mem_segment ℝ _ _) (convex_segment _ _).isPreconnected,
      Set.union_subset hKs (hys.trans hseg), fun q hq hmemq => ?_, .inl hmK,
      .inr (right_mem_segment ℝ _ _)⟩
    rcases hmemq with hmemq | hmemq
    · exact hKn q hq hmemq
    have hqp := hfree q hq (hys hmemq)
    rw [hqp] at hmemq
    obtain ⟨c, c', hc, hc', hcc, e⟩ := hmemq
    have : (c * r + c' * t) • (u - p) = 0 := by
      have e' : (c * r + c' * t) • (u - p) = c • (p + r • (u - p)) + c' • y - (c + c') • p := by
        rw [hy]; module
      rw [e', e, hcc, one_smul, sub_self]
    rcases smul_eq_zero.1 this with h | h
    · rcases hc.lt_or_eq with hc0 | hc0
      · nlinarith [mul_pos hc0 hr, mul_nonneg hc' ht.1.le]
      · rw [← hc0] at hcc h
        rw [zero_add] at hcc
        simp [hcc] at h
        linarith [ht.1]
    · exact hu (sub_eq_zero.1 h)
  refine ⟨{
    mid := L.mid
    node_injective := L.node_injective
    mid_mem := L.mid_mem
    path := fun p hp b => ?_
    seam := ?_ }⟩
  · -- the neighbours of a point look to its targets
    have key : (∃ r : ℝ, 0 < r ∧
        L.back p = node p + r • (sideTarget Tr node p false - node p) ∧
          sideTarget Tr node p false ≠ node p) ∧
        ∃ r : ℝ, 0 < r ∧ L.front p = node p + r • (sideTarget Tr node p true - node p) ∧
          sideTarget Tr node p true ≠ node p := by
      obtain ⟨s, j, rfl, δ, hδ, hδnat, h⟩ := L.exists_offset p hp
      rcases s with ⟨k, hk⟩ | ⟨e, he⟩
      · -- an event
        obtain ⟨hb, hf, -, -⟩ := h.resolve_right fun h' => by
          have := h'.2.2.1
          change Marks.Gap.corner k j.castSucc = Marks.Gap.corner k j.succ at this
          have := congrArg Fin.val (eq_of_heq (Marks.Gap.corner.inj this).2)
          exact absurd this (Nat.ne_of_lt (Nat.lt_succ_self _))
        obtain ⟨ε, hε, hx, -⟩ := hA.exists_axis ⟨k, j⟩
        obtain ⟨i, a, ha, hi, hxa⟩ := S.exists_combo_of_mem_axis hε hx
        have hplace : S.axisPlace k.1 (node (.inr ⟨k, j⟩)) = i + a := by
          rw [hxa, S.axisPlace_eq hi ha]
        have hfl : ⌊(i : ℝ) + a⌋₊ = i := by
          rw [Nat.floor_eq_iff (by linarith [ha.1, (i.cast_nonneg : (0 : ℝ) ≤ i)])]
          constructor <;> linarith [ha.1, ha.2]
        have hd0 := hδnat i hi.le (by
          change (i : ℝ) ≠ S.axisPlace k.1 (node (.inr ⟨k, j⟩))
          rw [hplace]; linarith [ha.1])
        have hd1 := hδnat (i + 1) hi (by
          change ((i + 1 : ℕ) : ℝ) ≠ S.axisPlace k.1 (node (.inr ⟨k, j⟩))
          rw [hplace]; push_cast; linarith [ha.2])
        change δ < |S.axisPlace k.1 (node (.inr ⟨k, j⟩)) - _| at hd0 hd1
        rw [hplace] at hd0 hd1
        push_cast at hd1
        rw [abs_of_pos (by linarith [ha.1])] at hd0
        rw [abs_of_neg (by linarith [ha.2])] at hd1
        change L.back _ = chainPoint (S.axis k.1) (S.axisLength k.1)
          (S.axisPlace k.1 (node (.inr ⟨k, j⟩)) - δ) at hb
        change L.front _ = chainPoint (S.axis k.1) (S.axisLength k.1)
          (S.axisPlace k.1 (node (.inr ⟨k, j⟩)) + δ) at hf
        rw [hplace, chainPoint_eq_lineMap hi (by linarith) (by linarith [ha.2]),
          AffineMap.lineMap_apply_module] at hb hf
        change (∃ r : ℝ, 0 < r ∧ L.back (.inr ⟨k, j⟩) = _ ∧ _) ∧
          ∃ r : ℝ, 0 < r ∧ L.front (.inr ⟨k, j⟩) = _ ∧ _
        simp only [B, IsCut.whiteSides] at hb hf ⊢
        simp only [sideTarget, hplace, hfl, cond_false, cond_true, add_zero, hb, hf]
        refine ⟨⟨δ / a, div_pos hδ ha.1, ?_, fun e => ?_⟩, δ / (1 - a),
          div_pos hδ (sub_pos.2 ha.2), ?_, fun e => ?_⟩
        · rw [hxa]
          match_scalars <;> field_simp [ha.1.ne'] <;> ring
        · rw [hxa] at e
          have : a • (S.axis k.1 (i + 1) - S.axis k.1 i) = 0 := by
            rw [← sub_eq_zero] at e; rw [← neg_eq_zero, ← e]; module
          exact S.axis_ne hi (sub_eq_zero.1 ((smul_eq_zero.1 this).resolve_left ha.1.ne')).symm
        · rw [hxa]
          match_scalars <;> field_simp [(sub_pos.2 ha.2).ne'] <;> ring
        · rw [hxa] at e
          have : (1 - a) • (S.axis k.1 (i + 1) - S.axis k.1 i) = 0 := by
            rw [← sub_eq_zero] at e; rw [← e]; module
          exact S.axis_ne hi
            (sub_eq_zero.1 ((smul_eq_zero.1 this).resolve_left (sub_pos.2 ha.2).ne')).symm
      · -- an endpoint
        obtain ⟨hb, hf, -, -⟩ := h.resolve_left fun h' => by
          have := h'.2.2.1
          change Marks.Gap.whiteSide e j.succ = Marks.Gap.whiteSide e j.castSucc at this
          have := congrArg Fin.val (eq_of_heq (Marks.Gap.whiteSide.inj this).2)
          exact absurd this.symm (Nat.ne_of_lt (Nat.lt_succ_self _))
        obtain ⟨hj0, hj1⟩ := Tr.endPlace_mem ⟨e, j⟩
        obtain ⟨m, hm⟩ : ∃ m, Tr.endPlace ⟨e, j⟩ = m + 1 :=
          ⟨Tr.endPlace ⟨e, j⟩ - 1, by omega⟩
        rw [hm] at hj1
        change m + 1 < Tr.rimLength e at hj1
        have hδ1 := hδnat m (show m ≤ Tr.rimLength e by omega) (by
          change (m : ℝ) ≠ (Tr.endPlace ⟨e, j⟩ : ℕ); rw [hm]; push_cast; linarith)
        change δ < |((Tr.endPlace ⟨e, j⟩ : ℕ) : ℝ) - _| at hδ1
        rw [hm] at hδ1
        push_cast at hδ1
        rw [abs_of_pos (by linarith)] at hδ1
        change L.back _ = chainPoint (Tr.rim e) (Tr.rimLength e)
          ((Tr.endPlace ⟨e, j⟩ : ℕ) + δ) at hb
        change L.front _ = chainPoint (Tr.rim e) (Tr.rimLength e)
          ((Tr.endPlace ⟨e, j⟩ : ℕ) - δ) at hf
        rw [hm] at hb hf
        rw [chainPoint_eq_lineMap (i := m + 1) hj1 (by push_cast; linarith)
          (by push_cast; linarith), AffineMap.lineMap_apply_module] at hb
        rw [chainPoint_eq_lineMap (i := m) (by omega) (by push_cast; linarith)
          (by push_cast; linarith), AffineMap.lineMap_apply_module] at hf
        have hx : node (.inl ⟨e, j⟩) = Tr.rim e (m + 1) := hm ▸ hA.node_end ⟨e, j⟩
        simp only [B, IsCut.whiteSides] at hb hf ⊢
        simp only [sideTarget, hm, cond_false, cond_true, Nat.add_sub_cancel, hb, hf, hx]
        refine ⟨⟨δ, hδ, ?_, (Tr.rim_ne hj1).symm⟩, δ, hδ, ?_, Tr.rim_ne (by omega)⟩
        · push_cast
          module
        · push_cast
          module
    obtain ⟨⟨r, hr, hb, hne⟩, r', hr', hf, hne'⟩ := key
    cases b
    · refine extend hr hb hne (L.back_segment p hp).2.1 (fun q hq h => ?_) (L.path_before p hp)
      rw [(L.back_segment p hp).2.2 q hq h]
    · refine extend hr' hf hne' (L.front_segment p hp).2.1 (fun q hq h => ?_) (L.path_after p hp)
      rw [(L.front_segment p hp).2.2 q hq h]
  · -- round a corner
    intro g g' hgg hg
    obtain ⟨s, s', z, hsz, hs'z⟩ : ∃ s s' z, B.IsEndGap s g z ∧ B.IsEndGap s' g' z := by
      rcases hgg with ⟨k⟩ | ⟨k⟩
      · refine ⟨.inl ⟨k, hg⟩, .inr ⟨F.under.symm k, by simpa [Marks.WhiteGapOn] using hg⟩,
          S.axis k.1 (S.axisLength k.1), .inr ⟨rfl, rfl⟩, .inr ⟨rfl, ?_⟩⟩
        exact ((S.link_last (F.under.symm k)).trans (by simp)).symm
      · have hk : EqvGen (fun a b => F.whiteNext a = b) (F.under (Frame.flip k)) k :=
          .rel _ _ (by simp [Frame.whiteNext])
        exact ⟨.inr ⟨Frame.flip k, hg⟩, .inl ⟨k, hk.symm.trans _ _ _ hg⟩, S.axis k.1 0,
          .inl ⟨rfl, (S.link_zero (Frame.flip k)).symm⟩, .inl ⟨rfl, rfl⟩⟩
    obtain ⟨K, hK, hKs, hKn, hgK, hzK⟩ := L.path_corner s g z hsz
    obtain ⟨K', hK', hK's, hK'n, hgK', hzK'⟩ := L.path_corner s' g' z hs'z
    exact ⟨K ∪ K', hK.union z hzK hzK' hK', Set.union_subset hKs hK's,
      fun q hq h => h.elim (hKn q hq) (hK'n q hq), .inl hgK, .inr hgK'⟩

end IsDrawn

end FrameCells

end Canon.Flyping
