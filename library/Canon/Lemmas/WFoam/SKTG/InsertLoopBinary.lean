import Canon.Lemmas.WFoam.SKTG.InsertLoopStep
import Canon.Lemmas.WFoam.SKTG.SpliceOpened
import Canon.Lemmas.WFoam.SKTG.OpenedRotate
import Canon.Lemmas.WFoam.SKTG.InsertBinary

/-!
# An insertion into a closed component on the diagrams cut open

With the closed components cut open, an insertion into a closed component is the insertion at
the start of its pair followed by the step at that pair. So it acts by the bilinear map of the
first followed by the linear map of the second.

## Main results

* `WFoamB.SKTG.exists_actsAs₂_insertLoop`: the bilinear map.
-/

namespace WFoamB

open Diagram ArrowFlow ArrowSpace ArrowAlgebra SKTG ChordRel
open IsFoamOf (toFoam foamType)

namespace Diagram

variable {σ : Type}

/-- A change of each mark keeps a change of the starting points of closed components. -/
theorem relisted_mapMarks {X Y : Diagram σ} (h : Relisted X Y) (f : Mark → Mark) :
    Relisted (X.mapMarks f) (Y.mapMarks f) := by
  rw [ChordRel.mapMarks_eq_bindMarks, ChordRel.mapMarks_eq_bindMarks]
  have := relisted_reword_flatMap h (fun z => [f z]) X.chords
  rw [show Y.bindMarks (fun z => [f z]) = Y.reword (fun w => w.flatMap fun z => [f z]) Y.chords
    from rfl, h.2.2.2.1]
  exact this

/-- A splice has no wen when neither piece has one. -/
theorem wenFree_splice {A E : Diagram σ} (hA : A.WenFree) (hE : E.WenFree) (ε : End) (L i : ℕ) :
    (splice ε L i A E).WenFree := fun h => by
  have h' := (ChordRel.Closing.marks_finish_perm _ _).subset h
  rw [marks_mapEnds'] at h'
  rcases List.mem_append.1 ((marks_juxt_perm _ _).subset h') with h' | h'
  · exact hA ((marks_openEdge_perm ε A).subset h')
  · obtain ⟨z, hz, e⟩ := List.mem_map.1 h'
    rcases mark_cases z with ⟨c, rfl⟩ | ⟨c, rfl⟩ | rfl
    · cases e
    · cases e
    · exact hE hz

end Diagram

namespace ArrowSpace

variable {K : Type*} [Field K]

/-- The sum over the directions of a diagram cut open does not see the starting points of the
closed components. -/
theorem toOpened_orientSum_openLoops_relisted {X Y R : Diagram Unit} (hX : X.Valid)
    (hw : X.WenFree) (hn : 0 < X.ends) (h : Relisted X Y) (hR : R.Valid)
    (hS : Same (openLoops Y) R) :
    toOpened K (mk K true (Orientation.orientSum K (openLoops X))) =
      toOpened K (mk K true (Orientation.orientSum K R)) := by
  rw [← Orientation.mk_orientSum_same (valid_openLoops (valid_of_relisted h hX)) hR hS,
    Orientation.mk_orientSum, Orientation.mk_orientSum, map_sum, map_sum]
  refine Finset.sum_congr (congrArg (fun cs => (Finset.range (List.length cs)).powerset)
    h.2.2.2.1.symm) fun T _ => ?_
  rw [← openLoops_mapMarks, ← openLoops_mapMarks]
  refine toOpened_of_openLoops_relisted (K := K) (Orientation.valid_flip hX T) (fun hm => ?_) hn
    (relisted_mapMarks h _)
  rw [marks_mapMarks] at hm
  obtain ⟨z, hz, e⟩ := List.mem_map.1 hm
  exact Orientation.flipMark_ne_wen T (fun e' : z = Mark.wen => hw (e' ▸ hz)) e

end ArrowSpace

namespace SKTG

variable {K : Type*} [Field K] [CharZero K]

/-- **The insertion into a closed component acts** on the diagrams on two graphs. -/
theorem exists_actsAs₂_insertLoop (V : Series K 2) (C : Series K 1) {k : ℕ} {g f : Diagram Unit}
    (hg : IsChordDiagram g) (hf : IsChordDiagram f) (h : Fits (Sum.inl (Sum.inr k)) g f) :
    ∃ B : Opened K →ₗ[K] Opened K →ₗ[K] Opened K,
      ActsAs₂ (BoxValues.standard (fun _ => V) C) B (Sum.inl (Sum.inr k)) g f := by
  classical
  obtain ⟨hk, hins⟩ : k < g.loops.length ∧ Insertable f := h
  set G := openLoops (toFoam g) with hGd
  set F := openLoops (toFoam f) with hFd
  set L := g.loops.length with hLd
  set M := f.loops.length with hMd
  set p := L - 1 - k with hpd
  set q := g.ends + 2 * p with hqd
  set i : ℕ := if f.isOut (End.tangle 0) then 1 else 0 with hid
  have hp : p < L := by omega
  have hn0 : 0 < g.ends := by rcases hg.2.2.2 with h | h <;> omega
  have hn2 : g.ends ≤ 2 := by rcases hg.2.2.2 with h | h <;> omega
  obtain ⟨hi, hfi, hfj⟩ : i < 2 ∧ f.isOut (End.tangle i) = false ∧
      f.isOut (End.tangle (1 - i)) = true := by
    have := hins.2
    rw [hid]
    cases h0 : f.isOut (End.tangle 0) <;> cases h1 : f.isOut (End.tangle 1) <;> simp_all
  have hG : G.Valid := valid_openLoops_toFoam hg.1
  have hGw : G.WenFree := wenFree_openLoops (wenFree_toFoam hg.2.2.1)
  have hF : F.Valid := valid_openLoops_toFoam hf.1
  have hFw : F.WenFree := wenFree_openLoops (wenFree_toFoam hf.2.2.1)
  have hGe : G.ends = g.ends + 2 * L := rfl
  have hFe : F.ends = 2 + 2 * M := by
    show f.ends + 2 * M = _
    rw [hins.1]
  have hGo : ∀ j < G.ends, G.isOut (End.tangle j) =
      (g.boundary ++ Diagram.pairs L).getD j false := fun j hj => by
    rw [← getD_boundary hj, hGd, boundary_openLoops_toFoam hg.1]
  have hFo : ∀ j < F.ends, F.isOut (End.tangle j) =
      (f.boundary ++ Diagram.pairs M).getD j false := fun j hj => by
    rw [← getD_boundary hj, hFd, boundary_openLoops_toFoam hf.1]
  have hFo' : ∀ j < 2, F.isOut (End.tangle j) = f.isOut (End.tangle j) := fun j hj => by
    rw [hFo j (by omega), List.getD_append _ _ _ _ (by rw [length_boundary, hins.1]; exact hj),
      getD_boundary (by rw [hins.1]; exact hj)]
  have hFp : ∀ j < M, F.isOut (End.tangle (2 + 2 * j)) = true ∧
      F.isOut (End.tangle (2 + 2 * j + 1)) = false := fun j hj => by
    constructor <;>
      rw [hFo _ (by omega), Diagram.getD_append_pairs, length_boundary, hins.1,
        if_neg (by omega)]
    · exact decide_eq_true (by omega)
    · exact decide_eq_false (by omega)
  have hGq : G.isOut (End.tangle q) = true ∧ G.isOut (End.tangle (q + 1)) = false := by
    constructor <;>
      rw [hGo _ (by omega), Diagram.getD_append_pairs, length_boundary, if_neg (by omega)]
    · exact decide_eq_true (by omega)
    · exact decide_eq_false (by omega)
  -- the pair of the component
  have hsplit : ∀ {σ : Type} {a : Diagram σ}, a.loops.length = L →
      ∃ l₁ w l₂, a.loops = l₁ ++ w :: l₂ ∧ l₁.length = k ∧ l₂.length = p := fun {σ a} ha => by
    refine ⟨a.loops.take k, a.loops[k]'(by omega), a.loops.drop (k + 1), ?_, ?_, ?_⟩
    · rw [List.getElem_cons_drop, List.take_append_drop]
    · rw [List.length_take]
      omega
    · rw [List.length_drop]
      omega
  have hε : (G.strandAt (End.tangle (q + 1))).isSome := by
    obtain ⟨l₁, w, l₂, hl, -, hl2⟩ := hsplit (a := toFoam g) rfl
    have := strandAt_openLoops_pair (valid_relabel _ hg.1 : (toFoam g).Valid) hl
    rw [hl2] at this
    exact Option.isSome_iff_exists.2 ⟨_, this⟩
  obtain ⟨B₀, hB1, hB2, -⟩ := ArrowSpace.exists_openedSplicing (K := K) hG hg.2.1 (by omega) hε
    hF hf.2.1 hi hFe ((hFo' i hi).trans hfi) ((hFo' (1 - i) (by omega)).trans hfj) hFp
  -- the first step on the two graphs
  set G₁ := Diagram.splice (End.tangle (q + 1)) M i G F with hG₁d
  have hG₁ : G₁.Valid := (hB1 G hG hGw (SameEdges.refl _) ⟨f, hf⟩ (SameEdges.refl _)).1
  obtain ⟨hA₀, hA₀b⟩ := hG.openEdge hε
  have hA₀e : (openEdge (End.tangle (q + 1)) G).ends = G.ends + 2 := by
    rw [← length_boundary, hA₀b, List.length_append, length_boundary]
    rfl
  have hA₀o : ∀ j < G.ends + 2, (openEdge (End.tangle (q + 1)) G).isOut (End.tangle j) =
      (G.boundary ++ [true, false]).getD j false :=
    fun j hj => by rw [← getD_boundary (hA₀e ▸ hj), hA₀b]
  have h₀ : Spliceable G.ends M i (openEdge (End.tangle (q + 1)) G) F := by
    refine ⟨hi, hA₀.1, (caps_openEdge _ G).trans hg.2.1, hA₀e, ?_, ?_, hF.1, hf.2.1, hFe,
      (hFo' i hi).trans hfi, (hFo' (1 - i) (by omega)).trans hfj⟩
    · rw [hA₀o _ (by omega), List.getD_append_right _ _ _ _ (by rw [length_boundary]),
        length_boundary, Nat.sub_self]
      rfl
    · rw [hA₀o _ (by omega), List.getD_append_right _ _ _ _ (by rw [length_boundary]; omega),
        length_boundary, Nat.add_sub_cancel_left]
      rfl
  set μ₀ := spliceEnd G.ends i with hμ₀
  have hready₀ : (spliceClosing G.ends M (G.vertices ++ F.vertices) i).Ready
      ((Diagram.juxt (openEdge (End.tangle (q + 1)) G) F).mapEnds μ₀) := by
    have := h₀.joinsAt.ready
    rwa [juxt_mapEnds_spliceEnd _ F hA₀e, vertices_openEdge] at this
  have hkeep : ∀ j < G.ends, G₁.isOut (End.tangle j) = G.isOut (End.tangle j) := fun j hj => by
    have hren : (spliceClosing G.ends M (G.vertices ++ F.vertices) i).ren (End.tangle j) =
        End.tangle j := congrArg End.tangle (if_pos hj)
    have hst := h₀.stays (vs := G.vertices ++ F.vertices) (Or.inl hj)
    rw [juxt_mapEnds_spliceEnd _ F hA₀e] at hst
    show ((spliceClosing G.ends M (G.vertices ++ F.vertices) i).finish
      ((Diagram.juxt (openEdge (End.tangle (q + 1)) G) F).mapEnds μ₀)).isOut _ = _
    conv_lhs => rw [← hren]
    rw [Closing.isOut_finish hready₀ hst, hμ₀, isOut_mapEnds_spliceEnd hj,
      isOut_juxt_left (by omega), hA₀o j (by omega),
      List.getD_append _ _ _ _ (by rw [length_boundary]; exact hj), getD_boundary hj]
  have hG₁e : G₁.ends = g.ends + 2 * (L + M) := by
    show G.ends + 2 * M = _
    omega
  have hG₁c : G₁.caps = 0 := by
    show ((spliceClosing G.ends M (G.vertices ++ F.vertices) i).finish
      ((Diagram.juxt (openEdge (End.tangle (q + 1)) G) F).mapEnds μ₀)).caps = 0
    rw [Closing.caps_finish]
    show (openEdge (End.tangle (q + 1)) G).caps + F.caps = 0
    rw [h₀.capsFst, h₀.capsSnd]
  set direct := decide ((End.tangle i, End.tangle (1 - i)) ∈ (toFoam f).arcs) with hdd
  set P := pairClosing g.ends L p M G₁.vertices direct with hPd
  set μ := pairJoin q direct with hμd
  -- the opened insertion is the step after the first step
  have hcut : ∀ {σ : Type} {a b : Diagram σ}, a.Valid → b.Valid → SameEdges g a → SameEdges f b →
      let C₁ := Diagram.splice (End.tangle (q + 1)) M i (openLoops (toFoam a))
        (openLoops (toFoam b))
      SameEdges G₁ C₁ ∧ (C₁.HasSkeleton → C₁.loops = [] ∧
        (direct = false → (End.tangle (q + 1), End.tangle q) ∉ C₁.arcs) ∧
        ∃ Y, Relisted (toFoam (insertLoop k a b)) Y ∧
          Same (openLoops Y) (P.finish (C₁.mapEnds μ))) := by
    intro σ a b ha hb hga hfb C₁
    have hA : SameEdges G (openLoops (toFoam a)) := hga.toFoam.openLoops
    have hE : SameEdges F (openLoops (toFoam b)) := hfb.toFoam.openLoops
    have hs : SameEdges G₁ C₁ := by
      show SameEdges (ChordRel.Closing.finish _ _) (ChordRel.Closing.finish _ _)
      rw [hA.1, hA.2.1, hE.2.1]
      exact Closing.sameEdges_finish
        (((hA.openEdge (valid_openLoops_toFoam ha).1 _).juxt hE).mapEnds _) hready₀
    refine ⟨hs, fun hC₁ => ?_⟩
    have hout : ∀ j < 2, (toFoam b).isOut (End.tangle j) = f.isOut (End.tangle j) := fun j hj => by
      rw [← getD_boundary (show j < (toFoam b).ends by
          rw [show (toFoam b).ends = f.ends from hfb.1, hins.1]; exact hj),
        boundary_toFoam, hfb.boundary_eq, getD_boundary (by rw [hins.1]; exact hj)]
    have hins' : Insertable (toFoam b) := ⟨hfb.1.trans hins.1, by
      rw [hout 0 (by omega), hout 1 (by omega)]
      exact hins.2⟩
    have hinsb : Insertable b := ⟨hfb.1.trans hins.1, by
      rw [hfb.isOut_eq, hfb.isOut_eq]
      exact hins.2⟩
    have hav : (toFoam a).Valid := valid_relabel _ ha
    have hbv : (toFoam b).Valid := valid_relabel _ hb
    obtain ⟨l₁, w, l₂, hl, hl1, hl2⟩ := hsplit (a := toFoam a) hga.toFoam.2.2.2.2
    have hq' : (toFoam a).ends + 2 * l₂.length = q := by
      rw [hl2, hqd, show (toFoam a).ends = g.ends from hga.1]
    have hM : (toFoam b).loops.length = M := hfb.toFoam.2.2.2.2
    have key := exists_openLoops_insertLoop (i := i) (C₁ := C₁) (direct := direct)
      hav hbv hins' hl
      (by rw [hout 0 (by omega)]) (by rw [hq', hM]; rfl) hC₁
      (by
        rw [hdd, decide_eq_true_iff]
        exact hfb.toFoam.2.2.2.1.mem_iff.symm)
    obtain ⟨k1, k2, Y, hY, hYs⟩ := key
    rw [hq'] at k2 hYs
    rw [show (toFoam a).ends = g.ends from hga.1, hl2, hM, hga.toFoam.2.2.2.2,
      show (toFoam a).vertices ++ (toFoam b).vertices = G₁.vertices by
        rw [hga.toFoam.2.1, hfb.toFoam.2.1]
        rfl] at hYs
    refine ⟨k1, k2, Y, ?_, hYs⟩
    rw [toFoam_insertLoop ha.1 hb.1 (by rw [hga.2.2.2.2]; exact hk) hinsb, ← hl1]
    exact hY
  obtain ⟨-, hcut₁⟩ := hcut hg.1 hf.1 (SameEdges.refl g) (SameEdges.refl f)
  obtain ⟨hG₁l, hharc, -⟩ := hcut₁ hG₁.1
  obtain ⟨U, hU, hUv⟩ := exists_openedPairStep (K := K) (p := p) (M := M) direct hG₁ hG₁c hG₁e
    hG₁l hn0 hn2 hp ((hkeep q (by omega)).trans hGq.1)
    ((hkeep (q + 1) (by omega)).trans hGq.2) hharc
  refine ⟨B₀.compr₂ U, fun a b ha hb hga hfb => ?_, fun a b ha hb haw hbw hga hfb m hm => ?_,
    fun a b ha hb hga hfb hgl hfl hab => absurd hk (by rw [hLd, hgl]; exact Nat.not_lt_zero k)⟩
  · -- chord diagrams
    have hjd := ChordRel.isChordDiagram_glue (Sum.inl (Sum.inr k)) ha hb
      ⟨by rw [hga.2.2.2.2]; exact hk, hfb.1.trans hins.1, by
        rw [hfb.isOut_eq, hfb.isOut_eq]; exact hins.2⟩
    rw [openedAlphaMap_of ha, openedAlphaMap_of hb, openedAlphaMap_of hjd, LinearMap.compr₂_apply]
    rw [show glue (Sum.inl (Sum.inr k)) a b = SKTG.insertLoop k a b from rfl] at hjd ⊢
    have hA : (openLoops (toFoam a)).Valid := valid_openLoops_toFoam ha.1
    have hAw : (openLoops (toFoam a)).WenFree := wenFree_openLoops (wenFree_toFoam ha.2.2.1)
    obtain ⟨hC, e1⟩ := hB1 _ hA hAw hga.toFoam.openLoops ⟨b, hb⟩ hfb.toFoam.openLoops
    obtain ⟨hs, hc⟩ := hcut ha.1 hb.1 hga hfb
    obtain ⟨-, -, Y, hY, hYs⟩ := hc hC.1
    have hCw := wenFree_splice hAw (wenFree_openLoops (wenFree_toFoam hb.2.2.1))
      (End.tangle (q + 1)) M i
    obtain ⟨-, hR, e2⟩ := hU _ hC hCw hs
    rw [e1, e2]
    exact (toOpened_orientSum_openLoops_relisted (valid_relabel _ hjd.1) (wenFree_toFoam hjd.2.2.1)
      (show 0 < (SKTG.insertLoop k a b).ends by rcases hjd.2.2.2 with h | h <;> omega) hY hR
      hYs).symm
  · -- values
    set X := BoxValues.standard (fun _ => V) C
    set A := openLoops (toFoam a)
    set E := openLoops (toFoam b)
    have hA : A.Valid := valid_openLoops_toFoam ha
    have hAw : A.WenFree := wenFree_openLoops (wenFree_toFoam haw)
    have hE : E.Valid := valid_openLoops_toFoam hb
    have hEw : E.WenFree := wenFree_openLoops (wenFree_toFoam hbw)
    obtain ⟨hC, hval⟩ := hB2 A E hA hAw hga.toFoam.openLoops hE hEw hfb.toFoam.openLoops
    obtain ⟨hs, hc⟩ := hcut ha hb hga hfb
    obtain ⟨-, -, Y, hY, hYs⟩ := hc hC.1
    have hCw := wenFree_splice hAw hEw (End.tangle (q + 1)) M i
    obtain ⟨hR, hUm⟩ := hUv _ hC hCw hs
    have hYv : Y.Valid := valid_of_openLoops (hYs.symm.valid hR)
    have hXv : (toFoam (insertLoop k a b)).Valid := valid_of_relisted (relisted_symm' hY) hYv
    have hst : (SKTG.insertLoop k a b).Valid :=
      valid_of_relabel (foamType _) (by rw [← toFoam_eq_relabel]; exact hXv)
    have hRw : (P.finish ((Diagram.splice (End.tangle (q + 1)) M i A E).mapEnds μ)).WenFree :=
      fun hm => hCw (marks_mapEnds' μ _ ▸ (Closing.marks_finish_perm _ _).subset hm)
    have hXw : (toFoam (insertLoop k a b)).WenFree := fun hm =>
      hRw (hYs.marks_perm.symm.subset ((marks_openLoops_perm Y).symm.subset
        ((same_of_relisted hY).marks_perm.symm.subset hm)))
    have hXe : 0 < (toFoam (insertLoop k a b)).ends := by
      show 0 < (insertLoop k a b).ends
      rw [show (insertLoop k a b).ends = a.ends by
        unfold SKTG.insertLoop; cases a.loops[k]? <;> [rfl; (simp only []; split_ifs <;> rfl)],
        hga.1]
      exact hn0
    show toOpened K (value K true X (openLoops (toFoam (SKTG.insertLoop k a b))) m) = _
    rw [toOpened_value_openLoops_relisted K X hXv hXw hXe hY m,
      value_same K true X (valid_openLoops hYv) hR hYs, ← hUm X m,
      hval X (fun _ => rfl) m fun l hl => by
        have h2 := (hm l hl).2
        rwa [openedAlphaMap, Submodule.range_liftQ] at h2, map_sum]
    rfl

end SKTG

end WFoamB
