import Canon.Lemmas.WFoam.SKTG.OpenedSkeleton
import Canon.Lemmas.WFoam.Eval.SwitchValue
import Canon.Lemmas.WFoam.RelSpan.SwitchDeleteWen

/-!
# The orientation switch on the diagrams with the closed components cut open

The switch of an edge commutes with cutting the closed components open and does not move the
pairs of ends, so it acts on the diagrams with the components cut open on the skeleton of a
graph, by the switch of arrow diagrams. It turns `α` and the values of the standard boxes into
those of the switched diagrams.

## Main results

* `WFoamB.ArrowSpace.exists_openedSwitch`: the switch.
-/

namespace WFoamB

open Diagram ArrowFlow SKTG
open IsFoamOf (toFoam foamType)

namespace Diagram

variable {σ : Type}

/-- The edge at an end of an edge is the same after cutting the closed components open. -/
theorem strandAt_openLoops {d : Diagram σ} {e : End} (he : (d.strandAt e).isSome) :
    (openLoops d).strandAt e = d.strandAt e := by
  unfold strandAt at he ⊢
  simp only [openLoops, strands_mk, List.find?_append]
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.1 he
  rw [hs]
  rfl

/-- Cutting the closed components open commutes with the switch of an edge. -/
theorem openLoops_switch {d : Diagram σ} (hd : d.HasSkeleton) (fl : σ → σ) {e : End}
    (he : (d.strandAt e).isSome) :
    openLoops (d.switch fl e) = (openLoops d).switch fl e := by
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.1 he
  have hsm : s ∈ d.strands := List.mem_of_find?_eq_some hs
  unfold Diagram.switch
  rw [strandAt_openLoops he, hs]
  simp only [openLoops, setChords, setStrands, strands_mk, loops_mk, ends_mk, vertices_mk,
    caps_mk, chords_mk, List.map_append, List.map_map]
  congr 2
  refine List.map_congr_left fun a _ => ?_
  rw [Function.comp_apply, if_neg]
  rintro rfl
  have := hd.lt_ends_of_mem hsm (Or.inr rfl)
  omega

/-- Two tangle ends form no old edge of a diagram cut open when one is new. -/
theorem SameEdges.ne_pair {F : Diagram σ} {D : Diagram Unit} (h : SameEdges (Diagram.openLoops F) D)
    (hF : F.HasSkeleton) (hD : D.HasSkeleton) {e : End} (he : (F.strandAt e).isSome)
    {s : Strand} (hs : D.strandAt e = some s) {k : ℕ} (hk : F.ends ≤ k) :
    s.1 ≠ End.tangle k ∧ s.2.2 ≠ End.tangle k := by
  obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1 he
  obtain ⟨htm, hte⟩ := ArrowFlow.strandAt_some ht
  obtain ⟨hsm, hse⟩ := ArrowFlow.strandAt_some hs
  have hp : (t.1, t.2.2) ∈ D.strands.map fun s => (s.1, s.2.2) := h.2.2.2.1.mem_iff.2 <| by
    simp only [Diagram.openLoops, strands_mk, List.map_append]
    exact List.mem_append_left _ (List.mem_map.2 ⟨t, htm, rfl⟩)
  obtain ⟨u, hu, hue⟩ := List.mem_map.1 hp
  simp only [Prod.mk.injEq] at hue
  obtain rfl : u = s := eq_of_common_end (HasSkeleton.nodup_strandEnds hD) hu hsm
    (hte.imp (fun h => hue.1.trans h) fun h => hue.2.trans h) hse
  rw [hue.1, hue.2]
  exact ⟨fun e' => by have := hF.lt_ends_of_mem htm (Or.inl e'); omega,
    fun e' => by have := hF.lt_ends_of_mem htm (Or.inr e'); omega⟩

/-- A slide starts after the old ends of a diagram with one or two of them, at a pair joined by
an edge. -/
theorem SameEdges.exists_pair {F : Diagram σ} {D : Diagram Unit}
    (h : SameEdges (Diagram.openLoops F) D) (hn : F.ends ≤ 2) {k : ℕ} (h0 : 0 < k)
    (hk : k + 2 ≤ D.ends) (hev : Even (D.ends - k)) :
    F.ends ≤ k ∧ (∃ j < F.loops.length, k = F.ends + 2 * j) ∧
      ∃ t ∈ D.strands, t.1 = End.tangle (k + 1) ∧ t.2.2 = End.tangle k := by
  have e : D.ends = F.ends + 2 * F.loops.length := h.1
  rw [Nat.even_iff] at hev
  obtain ⟨j, hj, rfl⟩ : ∃ j < F.loops.length, k = F.ends + 2 * j :=
    ⟨(k - F.ends) / 2, by omega, by omega⟩
  refine ⟨by omega, ⟨j, hj, rfl⟩, ?_⟩
  have hp : (End.tangle (F.ends + 2 * j + 1), End.tangle (F.ends + 2 * j)) ∈
      D.strands.map fun s => (s.1, s.2.2) := h.2.2.2.1.mem_iff.2 <| by
    simp only [Diagram.openLoops, strands_mk, List.map_append]
    refine List.mem_append_right _ ?_
    rw [map_pairs]
    exact List.mem_map.2 ⟨j, List.mem_range.2 (by simpa using hj), rfl⟩
  obtain ⟨t, ht, hte⟩ := List.mem_map.1 hp
  simp only [Prod.mk.injEq] at hte
  exact ⟨t, ht, hte⟩

end Diagram

namespace ArrowSpace

variable {K : Type*} [Field K]

/-- The edge at an end of a diagram with a skeleton is the only one there. -/
theorem strandAt_eq_of_mem {D : Diagram Unit} (hD : D.HasSkeleton) {e : End} {u : Strand}
    (hu : u ∈ D.strands) (he : u.1 = e ∨ u.2.2 = e) : D.strandAt e = some u := by
  cases hs : D.strandAt e with
  | none => exact absurd he (not_end_of_strandAt_eq_none hs hu)
  | some s =>
    rw [eq_of_common_end (HasSkeleton.nodup_strandEnds hD) (ArrowFlow.strandAt_some hs).1 hu
      (ArrowFlow.strandAt_some hs).2 he]

/-- The switch of an arrow diagram without wens. -/
theorem aux_switch_of {D : Diagram Unit} (hD : D.Valid) (hw : D.WenFree) (e : End) :
    aux K true (Sum.inl (Sum.inl e)) (of K true D) =
      ((-1 : ℤ) ^ (wordAt e D).length : ℤ) • of K true (D.switch id e) := by
  rw [aux_of K true _ hD, ← Int.cast_smul_eq_zsmul K]
  show ((ArrowOp.switch e D).map _).sum = _
  unfold ArrowOp.switch wordAt
  cases hs : D.strandAt e with
  | none => simp [ArrowFlow.switch_of_none e hs]
  | some s =>
    have h0 : wenCount s.2.1 = 0 := by
      unfold wenCount
      exact List.count_eq_zero.2 fun h => hw (mem_marks_of_mem_strand
        (ArrowFlow.strandAt_some hs).1 h)
    simp [h0]

/-- The two sides of a slide put the arrow end next to the two ends of the pair. -/
theorem slide_eq_insertAt {D : Diagram Unit} (hD : D.Valid) {k : ℕ}
    (h1 : D.isOut (End.tangle k) = true) (h2 : D.isOut (End.tangle (k + 1)) = false) (m : Mark) :
    appendAt (End.tangle k) m (D.bindMarks (rmF m)) =
        insertAt (End.tangle k) m (D.bindMarks (rmF m)) ∧
      prependAt (End.tangle (k + 1)) m (D.bindMarks (rmF m)) =
        insertAt (End.tangle (k + 1)) m (D.bindMarks (rmF m)) := by
  refine ⟨(insertAt_eq_appendAt (fun h => ?_) _).symm,
    (insertAt_eq_prependAt (fun h => ?_) _).symm⟩
  · exact HasSkeleton.not_mem_stops hD.1 ((sameEdges_bindMarks _ D).starts_perm.mem_iff.1 h)
      (isOut_iff.1 h1)
  · exact Bool.eq_false_iff.1 h2
      (isOut_iff.2 ((sameEdges_bindMarks _ D).stops_perm.mem_iff.1 h))

/-- An arrow end slides across a pair, in terms of the ends next to which it is put. -/
theorem toOpened_insertAt_slide {D : Diagram Unit} (hD : D.Valid) (hw : D.WenFree) {k : ℕ}
    (h0 : 0 < k) (hk : k + 2 ≤ D.ends) (he : Even (D.ends - k))
    (h1 : D.isOut (End.tangle k) = true) (h2 : D.isOut (End.tangle (k + 1)) = false) {m : Mark}
    (hm : m ∈ D.marks) :
    toOpened K (of K true (insertAt (End.tangle k) m (D.bindMarks (rmF m)))) =
      toOpened K (of K true (insertAt (End.tangle (k + 1)) m (D.bindMarks (rmF m)))) := by
  obtain ⟨e1, e2⟩ := slide_eq_insertAt hD h1 h2 m
  rw [← e1, ← e2]
  exact toOpened_slide K hD hw h0 hk he h1 h2 hm

/-- The switch of the diagrams with an arrow end put next to the two ends of one edge. -/
theorem exists_aux_switch_insertAt {D : Diagram Unit} (hD : D.Valid) (hw : D.WenFree)
    {t : Strand} (ht : t ∈ D.strands) {m : Mark} (hm : m ∈ D.marks) (e : End) :
    ∃ c : ℤ, ∀ a, t.1 = a ∨ t.2.2 = a →
      aux K true (Sum.inl (Sum.inl e)) (of K true (insertAt a m (D.bindMarks (rmF m)))) =
        c • of K true (insertAt a m ((D.switch id e).bindMarks (rmF m))) := by
  have hmw : m ≠ Mark.wen := fun h => hw (h ▸ hm)
  have hB : (D.bindMarks (rmF m)).WenFree := (wenFree_bindMarks_iff _ D fun z => by
    unfold rmF
    split_ifs with h
    · simp [h, hmw]
    · simp [eq_comm]).2 hw
  refine ⟨(-1) ^ ((wordAt e (D.bindMarks (rmF m))).length +
    if t.1 = e ∨ t.2.2 = e then 1 else 0), fun a ha => ?_⟩
  rw [aux_switch_of (valid_insertAt_rmF hD hmw hm ⟨t, ht, ha⟩)
    ((wenFree_insertAt_iff hmw _).2 hB) e, switch_insertAt_rmF hD]
  refine congrArg₂ (fun (l : ℕ) x => ((-1 : ℤ) ^ l) • x) ?_ rfl
  have hfix : ∀ s ∈ D.strands, (s.1 = a ∨ s.2.2 = a) → s = t := fun s hs h =>
    eq_of_common_end (HasSkeleton.nodup_strandEnds hD.1) hs ht h ha
  unfold wordAt
  rw [strandAt_insertAt]
  cases hs : (D.bindMarks (rmF m)).strandAt e with
  | none =>
    refine (Eq.symm ?_).trans (Nat.zero_add _).symm
    refine if_neg fun h => ?_
    rw [bindMarks_eq_reword, strandAt_reword, strandAt_eq_of_mem hD.1 ht h] at hs
    cases hs
  | some s =>
    rw [bindMarks_eq_reword, strandAt_reword, Option.map_eq_some_iff] at hs
    obtain ⟨u, hu, rfl⟩ := hs
    obtain ⟨hum, hue⟩ := ArrowFlow.strandAt_some hu
    rw [Option.map_some]
    by_cases h : u.1 = a ∨ u.2.2 = a
    · rw [if_pos (hfix u hum h ▸ hue)]
      exact (insS_perm m (s := (u.1, u.2.1.flatMap (rmF m), u.2.2)) h).length_eq
    · rw [if_neg fun h' => h (eq_of_common_end (HasSkeleton.nodup_strandEnds hD.1) hum ht hue h'
        ▸ ha)]
      exact congrArg (fun x : Strand => x.2.1.length)
        (insS_of_ne m (fun h' => h (Or.inl h')) fun h' => h (Or.inr h'))

variable [CharZero K]

/-- **The switch of an edge** of the graphs on the skeleton of `g` acts on the diagrams with the
closed components cut open as the switch of arrow diagrams, turns `α` of a chord diagram into
`α` of the switched one with its sign and the values of standard boxes into those of the
switched diagram. -/
theorem exists_openedSwitch {g : Diagram Unit} (hg : g.Valid) (hn : g.ends ≤ 2) {ε : End}
    (hε : (g.strandAt ε).isSome) :
    ∃ U : Opened K →ₗ[K] Opened K,
      (∀ D : Diagram Unit, D.Valid → D.WenFree → SameEdges (openLoops (toFoam g)) D →
        U (toOpened K (of K true D)) = toOpened K
          (aux K true (Sum.inl (Sum.inl (flipEnd (foamType g) ε))) (of K true D))) ∧
      (∀ d : Diagram Unit, d.Valid → d.WenFree → SameEdges g d →
        U (toOpened K (mk K true (Orientation.orientSum K (openLoops (toFoam d))))) =
          ((-1 : K) ^ (wordAt ε d).length) • toOpened K (mk K true
            (Orientation.orientSum K (openLoops (toFoam (switchWith id ε d)))))) ∧
      ∀ (W : ℕ → ArrowAlgebra.Series K 2) (C : ArrowAlgebra.Series K 1) (d : Diagram Bool),
        d.Valid → d.WenFree → SameEdges g d → ∀ m,
        U (openedValue K (BoxValues.standard W C) d m) =
          openedValue K (BoxValues.standard W C) (SKTG.switch ε d) m := by
  classical
  set e := flipEnd (foamType g) ε with he
  have hT : ∀ {σ : Type} (d : Diagram σ), SameEdges g d →
      foamType d = foamType g ∧ ((toFoam d).strandAt e).isSome ∧
        (toFoam d).strandAt e = (d.strandAt ε).map fun s =>
          (flipEnd (foamType d) s.1, s.2.1, flipEnd (foamType d) s.2.2) := fun d h => by
    have hT' := h.foamType_eq
    have e1 : (toFoam d).strandAt e = (d.strandAt ε).map fun s =>
        (flipEnd (foamType d) s.1, s.2.1, flipEnd (foamType d) s.2.2) := by
      rw [he, ← hT']
      exact strandAt_mapEnds (flipEnd_injective _) ε d
    exact ⟨hT', by rw [e1, Option.isSome_map, h.isSome_strandAt]; exact hε, e1⟩
  have heF := (hT g (SameEdges.refl g)).2.1
  have hgF : (toFoam g).Valid := valid_relabel _ hg
  have hq : ∀ D D' : Diagram Unit, SameEdges D D' →
      (SameEdges (openLoops (toFoam g)) D' ↔ SameEdges (openLoops (toFoam g)) D) :=
    fun D D' h => ⟨fun h' => h'.trans h.symm, fun h' => h'.trans h⟩
  obtain ⟨U, hU⟩ := exists_opened_desc (M := Opened K) _ hq
    (toOpened K ∘ₗ aux K true (Sum.inl (Sum.inl e))) fun D hD hw hDq k h0 hk hev h1 h2 m hm => by
      obtain ⟨hle, -, t, ht, htk⟩ :=
        hDq.exists_pair (show (toFoam g).ends ≤ 2 from hn) h0 hk hev
      have hte : ¬(t.1 = e ∨ t.2.2 = e) := fun hte =>
        (hDq.ne_pair hgF.1 hD.1 heF (strandAt_eq_of_mem hD.1 ht hte) hle).2 htk.2
      obtain ⟨c, hc⟩ := exists_aux_switch_insertAt (K := K) hD hw ht hm e
      obtain ⟨e1, e2⟩ := slide_eq_insertAt hD h1 h2 m
      rw [LinearMap.comp_apply, LinearMap.comp_apply, e1, e2, hc _ (Or.inr htk.2),
        hc _ (Or.inl htk.1), map_zsmul, map_zsmul]
      refine congrArg _ ?_
      have hnd := HasSkeleton.nodup_strandEnds hD.1
      have hends : (D.switch id e).ends = D.ends := by
        rw [switch_eq_map hnd]
        rfl
      refine toOpened_insertAt_slide ((valid_switch id e D).2 hD) ((wenFree_switch id e D).2 hw) h0
        (by omega) (by rwa [hends]) ?_ ?_ ((mem_marks_switch id e D m).2 hm)
      · rw [isOut_switch hnd ht (Or.inr htk.2), if_neg hte, h1]
      · rw [isOut_switch hnd ht (Or.inl htk.1), if_neg hte, h2]
  refine ⟨U, fun D _ hw hDq => hU D hw hDq, fun d hd hw hdg => ?_, fun W C d hd hw hdg m => ?_⟩
  · obtain ⟨hT', hsome, hat⟩ := hT d hdg
    have hFv := valid_openLoops_toFoam hd
    have hFw := wenFree_openLoops (wenFree_toFoam hw)
    have hFq : SameEdges (openLoops (toFoam g)) (openLoops (toFoam d)) := hdg.toFoam.openLoops
    refine (map_orientSum_eq hFv hFw (f := U ∘ₗ toOpened K)
      (g := toOpened K ∘ₗ aux K true (Sum.inl (Sum.inl e))) fun D _ hDw hDe =>
        hU D hDw (hFq.trans hDe)).trans ?_
    rw [LinearMap.comp_apply, Orientation.mk_orientSum, Orientation.mk_orientSum, map_sum,
      map_sum, map_sum,
      Finset.smul_sum]
    have hD₁ : openLoops (toFoam (switchWith id ε d)) = (openLoops (toFoam d)).switch id e := by
      rw [toFoam_switchWith id ε hd.1, hT', ← he,
        openLoops_switch (show (toFoam d).HasSkeleton from (valid_relabel _ hd).1) id hsome]
    have hc : (openLoops (toFoam (switchWith id ε d))).chords.length =
        (openLoops (toFoam d)).chords.length := by
      rw [hD₁, chords_switch]
    rw [hc]
    refine Finset.sum_congr rfl fun T _ => ?_
    have hTv := Orientation.valid_flip hFv T
    have hTw : ((openLoops (toFoam d)).mapMarks (flipMark T)).WenFree := fun hm => by
      rw [marks_mapMarks] at hm
      obtain ⟨z, hz, e'⟩ := List.mem_map.1 hm
      exact Orientation.flipMark_ne_wen T (fun e'' : z = Mark.wen => hFw (e'' ▸ hz)) e'
    rw [aux_switch_of hTv hTw, map_zsmul, ← Int.cast_smul_eq_zsmul K, switch_mapMarks hFv,
      hD₁, Int.cast_pow, Int.cast_neg, Int.cast_one]
    refine congrArg₂ (fun a b => a • b) (congrArg (fun l : ℕ => (-1 : K) ^ l) ?_) rfl
    rw [mapMarks_eq_reword, wordAt_reword rfl, List.length_map]
    unfold wordAt
    rw [strandAt_openLoops hsome, hat]
    cases d.strandAt ε <;> rfl
  · obtain ⟨hT', hsome, hat⟩ := hT d hdg
    have hFv := valid_openLoops_toFoam hd
    have hFq : SameEdges (openLoops (toFoam g)) (openLoops (toFoam d)) := hdg.toFoam.openLoops
    refine (map_value_eq (BoxValues.standard W C) hFv (wenFree_openLoops (wenFree_toFoam hw)) m
      (f := U ∘ₗ toOpened K) (g := toOpened K ∘ₗ aux K true (Sum.inl (Sum.inl e)))
      fun D _ hDw hDe => hU D hDw (hFq.trans hDe)).trans ?_
    unfold openedValue SKTG.switch
    rw [LinearMap.comp_apply, toFoam_switchWith not ε hd.1, hT', ← he,
      openLoops_switch (show (toFoam d).HasSkeleton from (valid_relabel _ hd).1) not hsome,
      show Diagram.switch not e (openLoops (toFoam d)) = switchEdge e (openLoops (toFoam d)) from
        rfl, value_switchEdge K true W C hFv e]

end ArrowSpace

end WFoamB
