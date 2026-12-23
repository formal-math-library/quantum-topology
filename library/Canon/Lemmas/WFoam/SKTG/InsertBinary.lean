import Canon.Lemmas.WFoam.SKTG.InsertFoam
import Canon.Lemmas.WFoam.SKTG.StickActs
import Canon.Lemmas.WFoam.SKTG.UnionBinary

/-!
# The insertion into an edge on the diagrams with the closed components cut open

The insertion into an edge is a splice at the cut edge followed by a renumbering of the pairs.
Both respect the slides across the pairs, so the insertion of one diagram into an edge of
another is a bilinear map of the diagrams with the closed components cut open.

## Main results

* `WFoamB.ArrowSpace.exists_openedRenumberOne`: renumbering the ends of one diagram.
* `WFoamB.SKTG.exists_actsAs₂_insert`: the bilinear map of an insertion.
-/

namespace WFoamB

open Diagram ArrowFlow SKTG ChordRel
open IsFoamOf (toFoam foamType)

namespace ChordRel.Closing

variable {σ τ : Type}

/-- A closing step keeps diagrams on one skeleton on one skeleton. -/
theorem sameEdges_finish {P : Closing} {C : Diagram σ} {C' : Diagram τ} (h : SameEdges C C')
    (hC : P.Ready C) : SameEdges (P.finish C) (P.finish C') := by
  set φ : List Mark → List Mark := fun _ => [] with hφ
  have happ : ∀ u v, φ (u ++ v) = φ u ++ φ v := fun _ _ => rfl
  have hbare : ∀ {ρ : Type} (d : Diagram ρ), SameEdges d (d.reword φ ([] : List Unit)) :=
    fun d => ⟨rfl, rfl, rfl, List.Perm.of_eq (by simp [Diagram.reword, Function.comp_def]),
      by simp [Diagram.reword]⟩
  have hR : P.Ready (C.reword φ ([] : List Unit)) := by
    obtain ⟨h1, h2, h3, h4⟩ := hC
    have e1 : (C.reword φ ([] : List Unit)).starts = C.starts := by
      simp [Diagram.reword, Diagram.starts, Function.comp_def]
    have e2 : (C.reword φ ([] : List Unit)).stops = C.stops := by
      simp [Diagram.reword, Diagram.stops, Function.comp_def]
    exact ⟨e1 ▸ h1, e2 ▸ h2, h3, e1 ▸ e2 ▸ h4⟩
  have hS : Same (C.reword φ ([] : List Unit)) (C'.reword φ ([] : List Unit)) := by
    refine ⟨h.1, h.2.1, h.2.2.1, rfl, ?_, ?_⟩
    · have := h.2.2.2.1.map fun p : End × End => ((p.1, [], p.2) : Strand)
      simpa [Diagram.reword, hφ, Function.comp_def] using this
    · simp only [Diagram.reword, loops_mk, hφ, List.map_const',
        h.2.2.2.2]
      exact List.Perm.refl _
  have h2 := (same_finish hS hR).sameEdges
  rw [finish_reword P happ, finish_reword P happ] at h2
  exact ((hbare _).trans h2).trans (hbare _).symm

end ChordRel.Closing

namespace ArrowSpace

variable {K : Type*} [Field K]

/-- **A renumbering of the ends of the diagrams cut open on one skeleton**, on diagrams, sums
over the directions and values. -/
theorem exists_openedRenumberOne {G : Diagram Unit} {out : List Bool} {π π' : ℕ → ℕ}
    (h : IsRenumbering [G.boundary] out π π')
    (hG : ∀ k, 0 < k → k + 2 ≤ G.ends → Even (G.ends - k) →
      π (k + 1) = π k + 1 ∧ 0 < π k ∧ π k + 2 ≤ out.length ∧ Even (out.length - π k)) :
    ∃ R : Opened K →ₗ[K] Opened K,
      (∀ A : Diagram Unit, A.Valid → A.WenFree → SameEdges G A →
        (A.mapEnds (End.map π id id)).Valid ∧
        R (toOpened K (of K true A)) = toOpened K (of K true (A.mapEnds (End.map π id id))) ∧
        R (toOpened K (mk K true (Orientation.orientSum K A))) =
          toOpened K (mk K true (Orientation.orientSum K (A.mapEnds (End.map π id id))))) ∧
      ∀ A : Diagram Bool, A.Valid → A.WenFree → SameEdges G A →
        (A.mapEnds (End.map π id id)).Valid ∧ ∀ (X : BoxValues K) (m : ℕ),
          R (toOpened K (value K true X A m)) =
            toOpened K (value K true X (A.mapEnds (End.map π id id)) m) := by
  classical
  have hje : (Diagram.juxt G Diagram.empty).boundary = G.boundary := by rw [juxt_empty]
  obtain ⟨B, hB⟩ := exists_openedRenumber (K := K) (G := G) (F := Diagram.empty)
    (π := π) (π' := π') (out := out) (by rw [hje]; exact h) hG
    fun k _ hk _ => by
      exfalso
      have : k + 2 ≤ 0 := hk
      omega
  set W := passWiring [G.boundary] out π π' h
  set R := B.flip (toOpened K (of K true (Diagram.empty : Diagram Unit)))
  have hw0 : (Diagram.empty : Diagram Unit).WenFree := by
    simp [Diagram.WenFree, Diagram.empty, Diagram.marks, Diagram.words]
  have hR : ∀ A : Diagram Unit, A.Valid → A.WenFree → SameEdges G A →
      (A.mapEnds (End.map π id id)).Valid ∧
      R (toOpened K (of K true A)) = toOpened K (of K true (A.mapEnds (End.map π id id))) :=
    fun A hA hAw hAG => by
      have := hB A Diagram.empty hA valid_empty hAw hw0 hAG (SameEdges.refl _)
      rwa [juxt_empty] at this
  have hW : ∀ A : Diagram Unit, A.Valid → A.WenFree → SameEdges G A →
      R (toOpened K (of K true A)) = toOpened K (ArrowSpace.rewire K true W (of K true A)) :=
    fun A hA hAw hAG => by
      have hb : A.boundary = [G.boundary].flatten := hAG.boundary_eq.trans (by simp)
      obtain ⟨hv, e⟩ := hR A hA hAw hAG
      rw [e, rewire_of K true W hA]
      exact congrArg _ (of_eq_of_same K true hv (hA.rewire W)
        (strandPerm_rewire_passWiring h hA hb).same)
  refine ⟨R, fun A hA hAw hAG => ⟨(hR A hA hAw hAG).1, (hR A hA hAw hAG).2, ?_⟩,
    fun A hA hAw hAG => ?_⟩
  · refine (map_orientSum_eq hA hAw (f := R ∘ₗ toOpened K)
      (g := toOpened K ∘ₗ ArrowSpace.rewire K true W)
      fun D hD hDw hAD => hW D hD hDw (hAG.trans hAD)).trans ?_
    refine congrArg (toOpened K) ?_
    rw [Orientation.mk_orientSum, Orientation.mk_orientSum, map_sum,
      show (A.mapEnds (End.map π id id)).chords = A.chords from rfl]
    refine Finset.sum_congr rfl fun T _ => ?_
    have hTv := Orientation.valid_flip hA T
    have hTb : (A.mapMarks (flipMark T)).boundary = [G.boundary].flatten :=
      ((hAG.trans (sameEdges_mapMarks _ _)).boundary_eq).trans (by simp)
    rw [rewire_of K true W hTv]
    refine of_eq_of_same K true (hTv.rewire W)
      (Orientation.valid_flip (hR A hA hAw hAG).1 T) ?_
    have := (strandPerm_rewire_passWiring h hTv hTb).symm.same
    rwa [show (A.mapMarks (flipMark T)).mapEnds (End.map π id id) =
      (A.mapEnds (End.map π id id)).mapMarks (flipMark T) by
        rw [ChordRel.mapMarks_eq_bindMarks, ChordRel.mapMarks_eq_bindMarks,
          ← bindMarks_mapEnds]] at this
  · have hb : A.boundary = [G.boundary].flatten := hAG.boundary_eq.trans (by simp)
    have hsp := strandPerm_rewire_passWiring h hA hb
    have hv := hsp.symm.valid (hA.rewire W)
    refine ⟨hv, fun X m => ?_⟩
    rw [value_same K true X hv (hA.rewire W) hsp.same, value_rewire K true X hA W]
    exact map_value_eq X hA hAw m (f := R ∘ₗ toOpened K)
      (g := toOpened K ∘ₗ ArrowSpace.rewire K true W)
      fun D hD hDw hAD => hW D hD hDw (hAG.trans hAD)

end ArrowSpace

namespace SKTG

open ArrowSpace ArrowAlgebra ChordSpace

variable {K : Type*} [Field K] [CharZero K]

/-- A piece that can be inserted has an end at which an edge starts and one at which one
stops. -/
theorem isOut_of_insertable {σ : Type} {f : Diagram σ} (h : Insertable f) {i : ℕ}
    (hi : i = if f.isOut (End.tangle 0) then 1 else 0) :
    f.isOut (End.tangle i) = false ∧ f.isOut (End.tangle (1 - i)) = true := by
  obtain ⟨-, hne⟩ := h
  rw [hi]
  cases h0 : f.isOut (End.tangle 0) <;> cases h1 : f.isOut (End.tangle 1) <;> simp_all

/-- **The insertion into an edge acts** on the diagrams on two graphs. -/
theorem exists_actsAs₂_insert (V : Series K 2) (C : Series K 1) {ε : End} {g f : Diagram Unit}
    (hg : IsChordDiagram g) (hf : IsChordDiagram f) (h : Fits (Sum.inl (Sum.inl ε)) g f) :
    ∃ B : Opened K →ₗ[K] Opened K →ₗ[K] Opened K,
      ActsAs₂ (BoxValues.standard (fun _ => V) C) B (Sum.inl (Sum.inl ε)) g f := by
  obtain ⟨hε, hins⟩ : (g.strandAt ε).isSome ∧ Insertable f := h
  set G := openLoops (toFoam g) with hGd
  set F := openLoops (toFoam f) with hFd
  set δ := flipEnd (foamType g) ε
  set L := g.loops.length with hL
  set M := f.loops.length with hM
  set n := g.ends with hn
  set i := if f.isOut (End.tangle 0) then 1 else 0 with hi
  have hi2 : i < 2 := by rw [hi]; split <;> omega
  have hn0 : 0 < n ∧ n ≤ 2 := by rcases hg.2.2.2 with h | h <;> omega
  have hG : G.Valid := valid_openLoops_toFoam hg.1
  have hF : F.Valid := valid_openLoops_toFoam hf.1
  have hGe : G.ends = n + 2 * L := rfl
  have hFe : F.ends = 2 + 2 * M := by
    show f.ends + 2 * f.loops.length = _
    rw [hins.1]
  have hδ : (G.strandAt δ).isSome := isSome_strandAt_openLoops_toFoam hε
  have hFout : ∀ k < F.ends, F.isOut (End.tangle k) =
      (f.boundary ++ Diagram.pairs M).getD k false :=
    fun k hk => by rw [← getD_boundary hk, hFd, boundary_openLoops_toFoam hf.1]
  obtain ⟨hfi, hfj⟩ := isOut_of_insertable hins hi
  have hFi : F.isOut (End.tangle i) = false := by
    rw [hFout i (by omega), List.getD_append _ _ _ _ (by rw [length_boundary, hins.1]; omega),
      getD_boundary (by rw [hins.1]; omega), hfi]
  have hFj : F.isOut (End.tangle (1 - i)) = true := by
    rw [hFout _ (by omega), List.getD_append _ _ _ _ (by rw [length_boundary, hins.1]; omega),
      getD_boundary (by rw [hins.1]; omega), hfj]
  have hFp : ∀ j < M, F.isOut (End.tangle (2 + 2 * j)) = true ∧
      F.isOut (End.tangle (2 + 2 * j + 1)) = false := fun j hj => by
    rw [hFout _ (by omega), hFout _ (by omega), Diagram.getD_append_pairs,
      Diagram.getD_append_pairs, length_boundary, hins.1, if_neg (by omega), if_neg (by omega)]
    simp only [decide_eq_true_eq, decide_eq_false_iff_not]
    omega
  obtain ⟨B₀, hBα, hBv, hBc⟩ := exists_openedSplicing (K := K) hG
    (show g.caps = 0 from hg.2.1) (by omega : 0 < G.ends) hδ hF (show f.caps = 0 from hf.2.1)
    hi2 hFe hFi hFj hFp
  -- the splices are on the skeleton of the splice of the graphs
  set S₀ := Diagram.splice δ M i G F with hS₀
  have hS : ∀ {σ : Type} {A E : Diagram σ}, A.Valid → SameEdges G A → SameEdges F E →
      SameEdges S₀ (Diagram.splice δ M i A E) := fun {σ A E} hA hAG hEF => by
    have hAc : SameEdges (openEdge δ G) (openEdge δ A) := hAG.openEdge hA.1 δ
    obtain ⟨hc, hcb⟩ := hG.openEdge hδ
    have hce : (openEdge δ G).ends = G.ends + 2 := by
      rw [← length_boundary, hcb, List.length_append, length_boundary]
      rfl
    have ho : ∀ k < G.ends + 2, (openEdge δ G).isOut (End.tangle k) =
        (G.boundary ++ [true, false]).getD k false :=
      fun k hk => by rw [← getD_boundary (hce ▸ hk), hcb]
    have h₀ : Spliceable G.ends M i (openEdge δ G) F := by
      refine ⟨hi2, hc.1, (caps_openEdge δ G).trans hg.2.1, hce, ?_, ?_, hF.1, hf.2.1, hFe,
        hFi, hFj⟩
      · rw [ho _ (by omega), List.getD_append_right _ _ _ _ (by rw [length_boundary]),
          length_boundary, Nat.sub_self]
        rfl
      · rw [ho _ (by omega), List.getD_append_right _ _ _ _ (by rw [length_boundary]; omega),
          length_boundary, Nat.add_sub_cancel_left]
        rfl
    have hready := h₀.joinsAt.ready
    rw [juxt_mapEnds_spliceEnd _ F hce, vertices_openEdge] at hready
    rw [hS₀]
    unfold Diagram.splice
    rw [hAG.1, hAG.2.1, hEF.2.1]
    exact Closing.sameEdges_finish ((hAc.juxt hEF).mapEnds _) hready
  -- the renumbering of the pairs
  set π := insertPerm n L M with hπ
  set bd := S₀.boundary with hbd
  have hlen : bd.length = n + 2 * L + 2 * M := by
    rw [hbd, length_boundary, hS₀]
    rfl
  set out : List Bool := (List.range bd.length).map fun p => bd.getD (insertPerm n M L p) false
  have hol : out.length = bd.length := by simp [out]
  have hinv : ∀ L M k, k < n + 2 * L + 2 * M →
      insertPerm n M L (insertPerm n L M k) = k := fun L M k hk => by
    unfold insertPerm
    split_ifs <;> omega
  have hren : IsRenumbering [bd] out π (insertPerm n M L) := by
    refine ⟨by simp [out], fun k hk => ?_, fun k hk => ?_, fun k hk => hinv L M k (by omega),
      fun k hk => hinv M L k (by omega), fun k hk => ?_⟩
    · have := insertPerm_lt (n := n) (L := L) (M := M) (k := k) (by omega)
      rw [hπ]
      omega
    · have := insertPerm_lt (n := n) (L := M) (M := L) (k := k) (by omega)
      omega
    · have h1 := insertPerm_lt (n := n) (L := L) (M := M) (k := k) (by omega)
      simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
      rw [List.getElem?_range (by rw [hπ]; omega)]
      simp [hπ, hinv L M k (by omega)]
  obtain ⟨R, hR, hRv⟩ := exists_openedRenumberOne (K := K) hren fun k h0 hk hev => by
    rw [← length_boundary, ← hbd, hlen] at hk hev
    rw [hol, hlen, hπ, Nat.even_iff]
    rw [Nat.even_iff] at hev
    unfold insertPerm
    refine ⟨?_, ?_, ?_, ?_⟩ <;> split_ifs <;> omega
  -- the insertion cut open
  have hshape : ∀ {σ : Type} {a b : Diagram σ}, a.Valid → b.Valid → SameEdges g a →
      SameEdges f b → Same (openLoops (toFoam (SKTG.insert ε a b)))
        ((Diagram.splice δ M i (openLoops (toFoam a)) (openLoops (toFoam b))).mapEnds
          (End.map π id id)) := by
    intro σ a b ha hb hga hfb
    have hbins : Insertable b := by
      refine ⟨hfb.1.trans hins.1, ?_⟩
      rw [hfb.isOut_eq, hfb.isOut_eq]
      exact hins.2
    have hae := (hga.isSome_strandAt ε).trans hε
    rw [toFoam_insert ha.1 hb.1 hae hbins, hga.foamType_eq]
    have hbo : ∀ q, (toFoam b).isOut (End.tangle q) = f.isOut (End.tangle q) := fun q => by
      rw [← hfb.isOut_eq]
      show (b.mapEnds (flipEnd (foamType b))).isOut (flipEnd (foamType b) (End.tangle q)) = _
      exact isOut_mapEnds (flipEnd_injective _) _ b
    have hat : ((toFoam a).strandAt δ).isSome := by
      obtain ⟨s, hs⟩ := Option.isSome_iff_exists.1 hae
      show ((a.mapEnds (flipEnd (foamType a))).strandAt (flipEnd (foamType g) ε)).isSome
      rw [← hga.foamType_eq, strandAt_mapEnds (flipEnd_injective _), hs]
      rfl
    have := same_openLoops_insert (a := toFoam a) (b := toFoam b) (ε := δ)
      (hasSkeleton_toFoam ha.1) (hasSkeleton_toFoam hb.1) hat
      ⟨hbins.1, by rw [hbo, hbo]; exact hins.2⟩
    rwa [show (toFoam b).loops.length = M from hfb.2.2.2.2,
      show (toFoam a).loops.length = L from hga.2.2.2.2,
      show (toFoam a).ends = n from hga.1, hbo, ← hi] at this
  have hwf : ∀ {σ : Type} {A E : Diagram σ}, A.WenFree → E.WenFree →
      (Diagram.splice δ M i A E).WenFree := fun {σ A E} hA hE hm => by
    have hm' := (Closing.marks_finish_perm _ _).subset hm
    rw [marks_mapEnds'] at hm'
    rcases List.mem_append.1 ((marks_juxt_perm _ _).subset hm') with h | h
    · exact hA ((marks_openEdge_perm δ _).subset h)
    · obtain ⟨z, hz, hze⟩ := List.mem_map.1 h
      exact hE ((Mark.map_eq_wen _ z).1 hze ▸ hz)
  refine ⟨B₀.compr₂ R, fun a b ha hb hga hfb => ?_,
    fun a b ha hb haw hbw hga hfb m hm => ?_, fun a b ha hb hga hfb hgl hfl hab => ?_⟩
  · -- chord diagrams
    have hjd := ChordRel.isChordDiagram_glue (Sum.inl (Sum.inl ε)) ha hb
      ⟨(hga.isSome_strandAt ε).trans hε, hfb.1.trans hins.1,
        by rw [hfb.isOut_eq, hfb.isOut_eq]; exact hins.2⟩
    rw [openedAlphaMap_of ha, openedAlphaMap_of hb, openedAlphaMap_of hjd]
    rw [show glue (Sum.inl (Sum.inl ε)) a b = SKTG.insert ε a b from rfl] at hjd ⊢
    have hA := valid_openLoops_toFoam ha.1
    have hAw : (openLoops (toFoam a)).WenFree := wenFree_openLoops (wenFree_toFoam ha.2.2.1)
    have hEw : (openLoops (toFoam b)).WenFree := wenFree_openLoops (wenFree_toFoam hb.2.2.1)
    have hAG : SameEdges G (openLoops (toFoam a)) := hga.toFoam.openLoops
    have hEF : SameEdges F (openLoops (toFoam b)) := hfb.toFoam.openLoops
    obtain ⟨hv, e⟩ := hBα _ hA hAw hAG ⟨b, hb⟩ hEF
    set Sp := Diagram.splice δ M i (openLoops (toFoam a)) (openLoops (toFoam b))
    have hSw : Sp.WenFree := hwf hAw hEw
    obtain ⟨hpv, -, e2⟩ := hR Sp hv hSw (hS hA hAG hEF)
    rw [LinearMap.compr₂_apply, e, e2, Orientation.mk_orientSum_same
      (valid_openLoops_toFoam hjd.1) hpv (hshape ha.1 hb.1 hga hfb)]
  · -- values
    set X := BoxValues.standard (fun _ => V) C
    have hA : (openLoops (toFoam a)).Valid := valid_openLoops_toFoam ha
    have hAw : (openLoops (toFoam a)).WenFree := wenFree_openLoops (wenFree_toFoam haw)
    have hE : (openLoops (toFoam b)).Valid := valid_openLoops_toFoam hb
    have hEw : (openLoops (toFoam b)).WenFree := wenFree_openLoops (wenFree_toFoam hbw)
    have hAG : SameEdges G (openLoops (toFoam a)) := hga.toFoam.openLoops
    have hEF : SameEdges F (openLoops (toFoam b)) := hfb.toFoam.openLoops
    obtain ⟨hv, hval⟩ := hBv _ _ hA hAw hAG hE hEw hEF
    set Sp := Diagram.splice δ M i (openLoops (toFoam a)) (openLoops (toFoam b))
    have hSw : Sp.WenFree := hwf hAw hEw
    obtain ⟨hpv, hRval⟩ := hRv Sp hv hSw (hS hA hAG hEF)
    have hins' : (SKTG.insert ε a b).Valid := valid_of_relabel (foamType _) (by
      rw [← toFoam_eq_relabel]
      exact valid_of_openLoops ((hshape ha hb hga hfb).symm.valid hpv))
    show toOpened K (value K true X (openLoops (toFoam (SKTG.insert ε a b))) m) = _
    have hq : ∀ l < m, toOpened K (value K true X (openLoops (toFoam b)) l) ∈
        LinearMap.range (openedAlpha K) := fun l hl => by
      have h2 := (hm l hl).2
      rwa [openedAlphaMap, Submodule.range_liftQ] at h2
    rw [value_same K true X (valid_openLoops_toFoam hins') hpv (hshape ha hb hga hfb), ← hRval,
      hval X (fun k => BoxValues.shift_standard _ _ _) m hq, map_sum]
    rfl
  · -- without closed components
    have hal : (toFoam a).loops = [] := List.length_eq_zero_iff.1 (by
      rw [show (toFoam a).loops.length = g.loops.length from hga.2.2.2.2, hgl]; rfl)
    have hbl : (toFoam b).loops = [] := List.length_eq_zero_iff.1 (by
      rw [show (toFoam b).loops.length = f.loops.length from hfb.2.2.2.2, hfl]; rfl)
    have hjd := ChordRel.isChordDiagram_glue (Sum.inl (Sum.inl ε)) ha hb
      ⟨(hga.isSome_strandAt ε).trans hε, hfb.1.trans hins.1,
        by rw [hfb.isOut_eq, hfb.isOut_eq]; exact hins.2⟩
    have hA := valid_openLoops_toFoam ha.1
    have hAw : (openLoops (toFoam a)).WenFree := wenFree_openLoops (wenFree_toFoam ha.2.2.1)
    have hE := valid_openLoops_toFoam hb.1
    have hEw : (openLoops (toFoam b)).WenFree := wenFree_openLoops (wenFree_toFoam hb.2.2.1)
    have hAG : SameEdges G (openLoops (toFoam a)) := hga.toFoam.openLoops
    have hEF : SameEdges F (openLoops (toFoam b)) := hfb.toFoam.openLoops
    obtain ⟨hv, -⟩ := hBα _ hA hAw hAG ⟨b, hb⟩ hEF
    set Sp := Diagram.splice δ M i (openLoops (toFoam a)) (openLoops (toFoam b))
    have hSw : Sp.WenFree := hwf hAw hEw
    obtain ⟨hpv, e2, -⟩ := hR Sp hv hSw (hS hA hAG hEF)
    rw [← openLoops_of_loops_eq_nil hal, ← openLoops_of_loops_eq_nil hbl, LinearMap.compr₂_apply,
      hBc _ _ hA hAw hAG hE hEw hEF ?_, e2]
    · exact congrArg _ (of_eq_of_same K true hpv (valid_openLoops_toFoam hjd.1)
        (hshape ha.1 hb.1 hga hfb).symm)
    · exact hab.imp id fun h => toOpened_toFoam_mem_range hb h

end SKTG

end WFoamB
