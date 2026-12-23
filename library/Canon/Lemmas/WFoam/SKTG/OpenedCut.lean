import Canon.Lemmas.WFoam.SKTG.OpenedSwitch
import Canon.Lemmas.WFoam.SKTG.Cut

/-!
# Cutting an edge open in the diagrams with the closed components cut open

A closed component that an unzip makes out of an edge is cut open at the end where the edge
began. So the unzip needs the cuts of edges in the diagrams with the closed components cut
open: they respect the slides, as the new pair of ends is one more pair to slide across.

## Main results

* `WFoamB.ArrowSpace.exists_openedCuts`: cutting some edges open, as a linear map, on the
  diagrams and on the values.
-/

namespace WFoamB

open Diagram ArrowFlow

namespace Diagram

variable {σ : Type} {d : Diagram σ}

/-- The ends of edges stay ends of edges when an edge is cut open. -/
theorem isSome_strandAt_openEdge (ε : End) {δ : End} (h : (d.strandAt δ).isSome) :
    ((Diagram.openEdge ε d).strandAt δ).isSome := by
  unfold strandAt at h ⊢
  simp only [List.find?_isSome, decide_eq_true_eq] at h ⊢
  obtain ⟨t, ht, htδ⟩ := h
  unfold Diagram.openEdge
  cases hs : d.strandAt ε with
  | none => exact ⟨t, ht, htδ⟩
  | some s =>
    simp only [strands_mk, List.mem_cons]
    rcases eq_or_ne t s with rfl | hts
    · exact htδ.elim (fun h => ⟨_, Or.inl rfl, Or.inl h⟩)
        fun h => ⟨_, Or.inr (Or.inl rfl), Or.inr h⟩
    · exact ⟨t, Or.inr (Or.inr ((List.mem_erase_of_ne hts).2 ht)), htδ⟩

/-- Cutting open keeps diagrams on one skeleton on one skeleton. -/
theorem SameEdges.openEdge {τ : Type} {d' : Diagram τ} (h : SameEdges d d')
    (hd' : d'.HasSkeleton) (ε : End) :
    SameEdges (Diagram.openEdge ε d) (Diagram.openEdge ε d') := by
  have hn : d'.ends = d.ends := h.1
  unfold Diagram.openEdge
  cases hs : d.strandAt ε with
  | none =>
    have hs' : d'.strandAt ε = none := Option.isNone_iff_eq_none.1 (by
      simpa [Option.isNone_iff_eq_none, hs] using h.isSome_strandAt ε)
    rw [hs']
    exact ⟨congrArg (· + 2) hn, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩
  | some s =>
    obtain ⟨hsm, hse⟩ := ArrowFlow.strandAt_some hs
    obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1
      ((h.isSome_strandAt ε).trans (Option.isSome_iff_exists.2 ⟨s, hs⟩))
    obtain ⟨htm, hte⟩ := ArrowFlow.strandAt_some ht
    rw [ht]
    obtain ⟨u, hu, hue⟩ := List.mem_map.1 (h.2.2.2.1.mem_iff.2
      (List.mem_map.2 ⟨s, hsm, rfl⟩ : (s.1, s.2.2) ∈ d.strands.map fun x => (x.1, x.2.2)))
    simp only [Prod.mk.injEq] at hue
    obtain rfl : u = t := eq_of_common_end (HasSkeleton.nodup_strandEnds hd') hu htm
      (hse.imp (fun e => hue.1.trans e) fun e => hue.2.trans e) hte
    refine ⟨congrArg (· + 2) hn, h.2.1, h.2.2.1, ?_, h.2.2.2.2⟩
    simp only [strands_mk, List.map_cons, hn, hue.1, hue.2]
    refine (List.Perm.cons_inv (a := (s.1, s.2.2)) ?_).cons _ |>.cons _
    have e1 := (List.perm_cons_erase htm).map fun x : Strand => (x.1, x.2.2)
    have e2 := (List.perm_cons_erase hsm).map fun x : Strand => (x.1, x.2.2)
    rw [List.map_cons, hue.1, hue.2] at e1
    rw [List.map_cons] at e2
    exact e1.symm.trans (h.2.2.2.1.trans e2)

/-- Cutting open some edges of diagrams on one skeleton gives valid diagrams without wens on one
skeleton. -/
theorem SameEdges.foldr_openEdge {τ : Type} {F : Diagram τ} (C : List End)
    (hC : ∀ δ ∈ C, (F.strandAt δ).isSome) {D : Diagram σ} (hD : D.Valid) (hw : D.WenFree)
    (h : SameEdges F D) :
    (C.foldr Diagram.openEdge D).Valid ∧ (C.foldr Diagram.openEdge D).WenFree ∧
      SameEdges (C.foldr Diagram.openEdge F) (C.foldr Diagram.openEdge D) := by
  induction C with
  | nil => exact ⟨hD, hw, h⟩
  | cons δ C ih =>
    obtain ⟨hV, hW, hS⟩ := ih fun a ha => hC a (List.mem_cons_of_mem _ ha)
    have hδ : ((C.foldr Diagram.openEdge F).strandAt δ).isSome := by
      have : ∀ C : List End, ((C.foldr Diagram.openEdge F).strandAt δ).isSome := fun C => by
        induction C with
        | nil => exact hC δ List.mem_cons_self
        | cons a C ih => exact isSome_strandAt_openEdge a ih
      exact this C
    exact ⟨(hV.openEdge ((hS.isSome_strandAt δ).trans hδ)).1,
      fun hh => hW ((marks_openEdge_perm δ _).subset hh), hS.openEdge hV.1 δ⟩

/-- Diagrams on one skeleton have one boundary. -/
private theorem boundary_eq_of_sameEdges {τ : Type} {d' : Diagram τ} (h : SameEdges d d') :
    d'.boundary = d.boundary := by
  unfold boundary
  rw [h.1]
  exact List.map_congr_left fun i _ => h.isOut_eq _

end Diagram

namespace ArrowSpace

variable {K : Type*} [Field K]

/-- The value of a diagram is that of the diagram cut open at an edge, glued there. -/
theorem value_openEdge (X : BoxValues K) {D : Diagram Bool} (hD : D.Valid) {δ : End}
    (hδ : (D.strandAt δ).isSome) {bd : List Bool} (hb : D.boundary = bd) (m : ℕ) :
    value K true X D m = rewire K true (glueLastWiring _ _ (isGlueLast_append bd))
      (value K true X (Diagram.openEdge δ D) m) := by
  obtain ⟨hDc, hDcb⟩ := hD.openEdge hδ
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.1 hδ
  have hlen : bd.length = D.ends := by rw [← hb, length_boundary]
  have hp : (Diagram.openEdge δ D).strands.Perm ((s.1, [], End.tangle D.ends) ::
      (End.tangle (D.ends + 1), s.2.1, s.2.2) :: D.strands.erase s) := by
    unfold Diagram.openEdge
    rw [hs]
    rfl
  let glue := glueLastWiring _ _ (isGlueLast_append bd)
  have hR := strandPerm_rewire_glueLastWiring (isGlueLast_append bd) hDc
    (by simp [hDcb, hb]) hp (by rw [hlen]) (by rw [hlen])
  have hbase : Same D (Diagram.mk bd.length (Diagram.openEdge δ D).vertices
      (Diagram.openEdge δ D).caps ((s.1, [] ++ s.2.1, s.2.2) :: D.strands.erase s)
      (Diagram.openEdge δ D).loops (Diagram.openEdge δ D).chords) := by
    unfold Diagram.openEdge
    rw [hs]
    exact ⟨hlen, rfl, rfl, rfl, (List.perm_cons_erase (ArrowFlow.strandAt_some hs).1).symm,
      List.Perm.refl _⟩
  exact (congrFun (value_same K true X hD (hDc.rewire glue) (hbase.trans hR.same)) m).trans
    (congrFun (value_rewire K true X hDc glue) m)

/-- **Cutting an edge open** acts on the diagrams with the closed components cut open. -/
theorem exists_openedCut {F : Diagram Unit} (hn : 0 < F.ends) {δ : End}
    (hδ : (F.strandAt δ).isSome) :
    ∃ U : Opened K →ₗ[K] Opened K, (∀ D : Diagram Unit, D.Valid → D.WenFree → SameEdges F D →
      U (toOpened K (of K true D)) = toOpened K (of K true (Diagram.openEdge δ D))) ∧
      ∀ (X : BoxValues K) (D : Diagram Bool), D.Valid → D.WenFree → SameEdges F D → ∀ m,
        U (toOpened K (value K true X D m)) =
          toOpened K (value K true X (Diagram.openEdge δ D) m) := by
  have hψ : SlidesAt (toOpened K) F.boundary := fun D hD hw hb m hm => by
    have hk : D.ends = F.boundary.length + 2 := by
      rw [← length_boundary D, hb, List.length_append]
      rfl
    have hout : ∀ i < D.ends, D.isOut (End.tangle i) =
        (F.boundary ++ [true, false]).getD i false := fun i hi => by
      rw [← hb]
      simp [boundary, List.getD_eq_getElem?_getD, hi]
    refine toOpened_slide K hD hw (length_boundary F ▸ hn) (by omega) (by simp [hk]) ?_ ?_ hm
    · rw [hout _ (by omega)]
      simp [List.getD_eq_getElem?_getD]
    · rw [hout _ (by omega)]
      simp [List.getD_eq_getElem?_getD]
  obtain ⟨Φ, hΦ, -⟩ := exists_openEdge_desc hψ δ
  have hq : ∀ D D' : Diagram Unit, SameEdges D D' → (SameEdges F D' ↔ SameEdges F D) :=
    fun D D' h => ⟨fun h' => h'.trans h.symm, fun h' => h'.trans h⟩
  obtain ⟨U, hU⟩ := exists_opened_desc (M := Opened K) _ hq Φ
    fun D hD hw hDq k h0 hk hev h1 h2 m hm => by
      have hmw : m ≠ Mark.wen := fun e => hw (e ▸ hm)
      have hb : D.boundary = F.boundary := boundary_eq_of_sameEdges hDq
      have hδD : (D.strandAt δ).isSome := (hDq.isSome_strandAt δ).trans hδ
      have hB : (D.bindMarks (rmF m)).WenFree := (wenFree_bindMarks_iff _ D fun z => by
        unfold rmF
        split_ifs with h
        · simp [h, hmw]
        · simp [eq_comm]).2 hw
      have key : ∀ i, i < D.ends → Φ (of K true (insertAt (End.tangle i) m
          (D.bindMarks (rmF m)))) = toOpened K (of K true (insertAt (End.tangle i) m
            ((Diagram.openEdge δ D).bindMarks (rmF m)))) := fun i hi => by
        obtain ⟨t, ht, hte⟩ : ∃ t ∈ D.strands, t.1 = End.tangle i ∨ t.2.2 = End.tangle i := by
          have hmem : End.tangle i ∈ D.strandEnds :=
            hD.1.mem_iff.2 (by simpa [skeletonEnds] using Or.inl ⟨i, hi, rfl⟩)
          simp only [strandEnds, List.mem_flatMap, List.mem_cons, List.not_mem_nil,
            or_false] at hmem
          obtain ⟨t, ht, e⟩ := hmem
          exact ⟨t, ht, e.imp Eq.symm Eq.symm⟩
        rw [hΦ _ (valid_insertAt_rmF hD hmw hm ⟨t, ht, hte⟩)
          ((wenFree_insertAt_iff hmw _).2 hB) ((boundary_insertAt _ m _ δ).1.trans
            ((boundary_bindMarks (rmF m) D δ).1.trans hb))
          (((boundary_insertAt _ m _ δ).2).trans (by
            rw [(boundary_bindMarks (rmF m) D δ).2, Option.isSome_map, hδD]))]
        exact openEdge_insertAt_slide hψ hD hw hb hδD hm fun j hj e => by
          have := ChordRel.tangle_inj.1 e
          omega
      obtain ⟨e1, e2⟩ := slide_eq_insertAt hD h1 h2 m
      obtain ⟨hD', hDb⟩ := hD.openEdge hδD
      have hstop : ∀ a, (Diagram.openEdge δ D).isOut a =
          (decide (a = End.tangle D.ends) || D.isOut a) := fun a => by
        rw [Bool.eq_iff_iff, Bool.or_eq_true, decide_eq_true_eq, isOut_iff, isOut_iff,
          (stops_openEdge_perm hδD).mem_iff, List.mem_cons]
      have hends : (Diagram.openEdge δ D).ends = D.ends + 2 := by
        rw [← length_boundary, hDb, List.length_append, length_boundary]
        rfl
      rw [e1, e2, key k (by omega), key (k + 1) (by omega)]
      refine toOpened_insertAt_slide hD' (fun h => hw ((marks_openEdge_perm δ D).subset h)) h0
        (by omega) (by rw [hends, Nat.even_iff]; rw [Nat.even_iff] at hev; omega) ?_ ?_
        ((marks_openEdge_perm δ D).symm.subset hm)
      · rw [hstop, h1, Bool.or_true]
      · rw [hstop, h2, Bool.or_false, decide_eq_false_iff_not]
        exact fun e => by have := ChordRel.tangle_inj.1 e; omega
  refine ⟨U, fun D hD hw hDq => by
    rw [hU D hw hDq, hΦ D hD hw (boundary_eq_of_sameEdges hDq)
      ((hDq.isSome_strandAt δ).trans hδ)],
    fun X D hD hw hDq m => ?_⟩
  have hδD : (D.strandAt δ).isSome := (hDq.isSome_strandAt δ).trans hδ
  obtain ⟨hDc, hDcb⟩ := hD.openEdge hδD
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.1 hδD
  have hDcw : (Diagram.openEdge δ D).WenFree := fun h => hw ((marks_openEdge_perm δ D).subset h)
  have hb : D.boundary = F.boundary := boundary_eq_of_sameEdges hDq
  have hlen : F.boundary.length = D.ends := by rw [← hb, length_boundary]
  have hp : (Diagram.openEdge δ D).strands.Perm ((s.1, [], End.tangle D.ends) ::
      (End.tangle (D.ends + 1), s.2.1, s.2.2) :: D.strands.erase s) := by
    unfold Diagram.openEdge
    rw [hs]
    rfl
  let glue := glueLastWiring _ _ (isGlueLast_append F.boundary)
  have hval := value_openEdge X hD hδD hb m
  refine (map_value_eq X hD hw m (f := U ∘ₗ toOpened K) (g := Φ) fun D' _ hw' he => by
    rw [LinearMap.comp_apply, hU D' hw' (hDq.trans he)]).trans ?_
  rw [hval]
  refine map_value_eq X hDc hDcw m (f := Φ ∘ₗ rewire K true glue) (g := toOpened K)
    fun D' hD' hw' he => ?_
  have hpair := fun {a b : End} {w : List Mark}
      (h : (a, w, b) ∈ (Diagram.openEdge δ D).strands) =>
    List.mem_map.1 (he.2.2.2.1.mem_iff.2 (List.mem_map.2 ⟨_, h, rfl⟩ :
      (a, b) ∈ (Diagram.openEdge δ D).strands.map fun x => (x.1, x.2.2)))
  obtain ⟨u, hu, hue⟩ := hpair (hp.mem_iff.2 List.mem_cons_self)
  obtain ⟨v, hv, hve⟩ := hpair (hp.mem_iff.2 (List.mem_cons_of_mem _ List.mem_cons_self))
  simp only [Prod.mk.injEq] at hue hve
  have huv : u ≠ v := fun e => (HasSkeleton.tangle_not_mem hD.1 (Nat.le_succ _)).1
    (List.mem_map.2 ⟨s, (ArrowFlow.strandAt_some hs).1, by rw [← hue.1, e, hve.1]⟩)
  rw [LinearMap.comp_apply]
  refine desc_rewire_glueLast hψ hΦ hD' hw' (by rw [boundary_eq_of_sameEdges he, hDcb, hb])
    ((List.perm_cons_erase hu).trans
      ((List.perm_cons_erase ((List.mem_erase_of_ne huv.symm).2 hv)).cons _))
    (by rw [hue.2, hlen]) (by rw [hve.1, hlen])
    ((ArrowFlow.strandAt_some hs).2.imp (fun h => hue.1.trans h) fun h => hve.2.trans h)

/-- Cutting some edges open, one after the other, as one linear map. -/
theorem exists_openedCuts {F : Diagram Unit} (hn : 0 < F.ends) (C : List End)
    (hC : ∀ δ ∈ C, (F.strandAt δ).isSome) :
    ∃ U : Opened K →ₗ[K] Opened K, (∀ D : Diagram Unit, D.Valid → D.WenFree → SameEdges F D →
      U (toOpened K (of K true D)) = toOpened K (of K true (C.foldr Diagram.openEdge D))) ∧
      ∀ (X : BoxValues K) (D : Diagram Bool), D.Valid → D.WenFree → SameEdges F D → ∀ m,
        U (toOpened K (value K true X D m)) =
          toOpened K (value K true X (C.foldr Diagram.openEdge D) m) := by
  suffices ∃ U : Opened K →ₗ[K] Opened K,
      0 < (C.foldr Diagram.openEdge F).ends ∧
      (∀ δ, (F.strandAt δ).isSome → ((C.foldr Diagram.openEdge F).strandAt δ).isSome) ∧
      (∀ D : Diagram Unit, D.Valid → D.WenFree → SameEdges F D →
        U (toOpened K (of K true D)) = toOpened K (of K true (C.foldr Diagram.openEdge D))) ∧
      ∀ (X : BoxValues K) (D : Diagram Bool), D.Valid → D.WenFree → SameEdges F D → ∀ m,
        U (toOpened K (value K true X D m)) =
          toOpened K (value K true X (C.foldr Diagram.openEdge D) m) by
    obtain ⟨U, -, -, h⟩ := this
    exact ⟨U, h⟩
  induction C with
  | nil => exact ⟨LinearMap.id, hn, fun _ h => h, fun _ _ _ _ => rfl, fun _ _ _ _ _ _ => rfl⟩
  | cons δ C ih =>
    have hC' : ∀ a ∈ C, (F.strandAt a).isSome := fun a ha => hC a (List.mem_cons_of_mem _ ha)
    obtain ⟨U, hp, hkeep, hU, hUv⟩ := ih hC'
    have hδ := hkeep δ (hC δ List.mem_cons_self)
    obtain ⟨U', hU', hUv'⟩ := exists_openedCut (K := K) hp hδ
    refine ⟨U' ∘ₗ U, ?_, fun a ha => isSome_strandAt_openEdge δ (hkeep a ha),
      fun D hD hw h => ?_, fun X D hD hw h m => ?_⟩
    · rw [List.foldr_cons, Diagram.openEdge]
      cases (C.foldr Diagram.openEdge F).strandAt δ <;> exact Nat.succ_pos _
    · obtain ⟨hDv, hDw, hDs⟩ := SameEdges.foldr_openEdge C hC' hD hw h
      rw [List.foldr_cons, LinearMap.comp_apply, hU D hD hw h, hU' _ hDv hDw hDs]
    · obtain ⟨hDv, hDw, hDs⟩ := SameEdges.foldr_openEdge C hC' hD hw h
      rw [List.foldr_cons, LinearMap.comp_apply, hUv X D hD hw h m, hUv' X _ hDv hDw hDs m]

end ArrowSpace

end WFoamB
