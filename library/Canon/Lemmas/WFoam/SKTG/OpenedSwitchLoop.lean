import Canon.Lemmas.WFoam.SKTG.OpenedSwitch
import Canon.Lemmas.WFoam.WirePass

/-!
# The switch of a closed component on the diagrams with the components cut open

A reversed component cut open is the switch of its edge followed by the exchange of the two ends
of its pair, which a wiring diagram performs.

## Main results

* `WFoamB.ArrowSpace.exists_openedSwitchLoop`: the switch of a closed component.
-/

namespace WFoamB

open Diagram ArrowFlow SKTG
open IsFoamOf (toFoam foamType)

namespace Diagram

variable {σ : Type}

/-- The exchange of the tangle ends `p` and `p + 1`. -/
theorem swapTangles_injective (p : ℕ) :
    Function.Injective (End.map (Equiv.swap p (p + 1)) id id) :=
  End.map_injective (Equiv.injective _) Function.injective_id Function.injective_id

/-- The exchange of two neighbouring tangle ends of a diagram is a renumbering. -/
theorem isRenumbering_boundary (d : Diagram σ) {p : ℕ} (hp : p + 1 < d.ends) :
    IsRenumbering [d.boundary]
      (d.mapEnds (End.map (Equiv.swap p (p + 1)) id id)).boundary
      (Equiv.swap p (p + 1)) (Equiv.swap p (p + 1)) := by
  have hl : (d.mapEnds (End.map (Equiv.swap p (p + 1)) id id)).boundary.length = d.ends :=
    length_boundary _
  have hlt : ∀ k < d.ends, Equiv.swap p (p + 1) k < d.ends := fun k hk => by
    rw [Equiv.swap_apply_def]
    split_ifs <;> omega
  refine ⟨by simpa [length_boundary] using hl.symm, fun k hk => ?_, fun k hk => ?_,
    fun k _ => Equiv.swap_apply_self _ _ k, fun k _ => Equiv.swap_apply_self _ _ k,
    fun k hk => ?_⟩
  all_goals rw [hl] at hk
  · rw [hl]
    exact hlt k hk
  · rw [hl]
    exact hlt k hk
  · rw [List.flatten_singleton, getD_boundary (show _ < (d.mapEnds _).ends from hlt k hk),
      getD_boundary hk]
    exact isOut_mapEnds (swapTangles_injective p) (End.tangle k) d

/-- The exchanged tangle ends keep a valid diagram valid. -/
theorem valid_mapEnds_swap {d : Diagram σ} (hd : d.Valid) {p : ℕ} (hp : p + 1 < d.ends) :
    (d.mapEnds (End.map (Equiv.swap p (p + 1)) id id)).Valid := by
  refine hd.mapEnds ?_
  refine (List.perm_ext_iff_of_nodup ((nodup_skeletonEnds d).map (swapTangles_injective p))
    (nodup_skeletonEnds d)).2 fun e => ?_
  simp only [skeletonEnds, List.map_append, List.map_map, List.map_flatMap, List.mem_append]
  refine or_congr (or_congr ?_ ?_) ?_
  · simp only [List.mem_map, List.mem_range, Function.comp_apply]
    constructor
    · rintro ⟨i, hi, rfl⟩
      refine ⟨Equiv.swap p (p + 1) i, ?_, rfl⟩
      rw [Equiv.swap_apply_def]
      split_ifs <;> omega
    · rintro ⟨i, hi, rfl⟩
      refine ⟨Equiv.swap p (p + 1) i, ?_, ?_⟩
      · rw [Equiv.swap_apply_def]
        split_ifs <;> omega
      · exact congrArg End.tangle (Equiv.swap_apply_self _ _ i)
  · exact Iff.rfl
  · exact Iff.rfl

/-- Diagrams on one skeleton switched at one end lie on one skeleton. -/
theorem SameEdges.switch {τ : Type} {d : Diagram σ} {d' : Diagram τ} (h : SameEdges d d')
    (hd : d.HasSkeleton) (hd' : d'.HasSkeleton) {fl : σ → σ} {fl' : τ → τ} (b : End) :
    SameEdges (d.switch fl b) (d'.switch fl' b) := by
  have key : ∀ {υ : Type} (X : Diagram υ) (g : υ → υ), X.HasSkeleton →
      (X.switch g b).ends = X.ends ∧ (X.switch g b).vertices = X.vertices ∧
      (X.switch g b).caps = X.caps ∧ (X.switch g b).loops = X.loops ∧
      ((X.switch g b).strands.map fun s => (s.1, s.2.2)) =
        (X.strands.map fun s => (s.1, s.2.2)).map fun p =>
          if p.1 = b ∨ p.2 = b then (p.2, p.1) else p := fun X g hX => by
    cases hs : X.strandAt b with
    | none =>
      simp only [Diagram.switch, hs, true_and]
      refine ((List.map_congr_left fun p hp => ?_).trans (List.map_id _)).symm
      obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hp
      exact if_neg (not_end_of_strandAt_eq_none hs ht)
    | some s =>
      simp only [Diagram.switch, hs, setChords, setStrands, ends_mk, vertices_mk, caps_mk, loops_mk,
        strands_mk, true_and, List.map_map]
      refine List.map_congr_left fun t ht => ?_
      obtain ⟨hsm, hse⟩ := ArrowFlow.strandAt_some hs
      simp only [Function.comp_apply]
      by_cases e : t = s
      · subst e
        rw [if_pos rfl, if_pos hse]
      · rw [if_neg e, if_neg fun h =>
          e (eq_of_common_end (HasSkeleton.nodup_strandEnds hX) ht hsm h hse)]
  obtain ⟨a1, a2, a3, a4, a5⟩ := key d fl hd
  obtain ⟨b1, b2, b3, b4, b5⟩ := key d' fl' hd'
  refine ⟨by rw [a1, b1]; exact h.1, by rw [a2, b2]; exact h.2.1, by rw [a3, b3]; exact h.2.2.1,
    ?_, by rw [a4, b4]; exact h.2.2.2.2⟩
  rw [a5, b5]
  exact h.2.2.2.1.map _

/-- The switch of a closed component keeps the skeleton. -/
theorem sameEdges_switchLoop (fl : σ → σ) (k : ℕ) (d : Diagram σ) :
    SameEdges d (SKTG.switchLoop fl k d) := by
  unfold SKTG.switchLoop
  cases d.loops[k]? with
  | none => exact SameEdges.refl d
  | some w => exact ⟨rfl, rfl, rfl, List.Perm.refl _, by simp⟩

/-- The edge of the closed component number `k` cut open. -/
theorem strandAt_openLoops_pair {d : Diagram σ} (hd : d.Valid) {k : ℕ} (hk : k < d.loops.length) :
    (openLoops d).strandAt (End.tangle (d.ends + 2 * (d.loops.length - 1 - k))) =
      some (End.tangle (d.ends + 2 * (d.loops.length - 1 - k) + 1), d.loops[k],
        End.tangle (d.ends + 2 * (d.loops.length - 1 - k))) := by
  have hm : (End.tangle (d.ends + 2 * (d.loops.length - 1 - k) + 1), d.loops[k],
      End.tangle (d.ends + 2 * (d.loops.length - 1 - k))) ∈ (openLoops d).strands := by
    simp only [openLoops, strands_mk]
    refine List.mem_append_right _ (List.mem_map.2
      ⟨(d.loops[k], d.loops.length - 1 - k), List.mem_zipIdx_iff_getElem?.2 ?_, rfl⟩)
    rw [List.getElem?_reverse (by omega), List.getElem?_eq_getElem (by omega)]
    congr 1
    exact getElem_congr_idx (by omega)
  cases hs : (openLoops d).strandAt (End.tangle (d.ends + 2 * (d.loops.length - 1 - k))) with
  | none => exact absurd (Or.inr rfl) (not_end_of_strandAt_eq_none hs hm)
  | some s =>
    obtain ⟨hsm, hse⟩ := ArrowFlow.strandAt_some hs
    rw [eq_of_common_end (HasSkeleton.nodup_strandEnds (valid_openLoops hd).1) hsm hm hse
      (Or.inr rfl)]

/-- **A reversed closed component cut open** is its edge switched, with the two ends of the pair
exchanged. -/
theorem openLoops_switchLoop (fl : σ → σ) {d : Diagram σ} (hd : d.Valid) {k : ℕ}
    (hk : k < d.loops.length) :
    openLoops (SKTG.switchLoop fl k d) =
      ((openLoops d).switch fl (End.tangle (d.ends + 2 * (d.loops.length - 1 - k)))).mapEnds
        (End.map (Equiv.swap (d.ends + 2 * (d.loops.length - 1 - k))
          (d.ends + 2 * (d.loops.length - 1 - k) + 1)) id id) := by
  unfold Diagram.switch
  rw [strandAt_openLoops_pair hd hk]
  simp only [SKTG.switchLoop, List.getElem?_eq_getElem hk, openLoops, mapEnds, setStrands,
    setChords, setLoops, strands_mk, loops_mk, ends_mk, vertices_mk, caps_mk, chords_mk,
    List.length_set, List.map_map]
  refine congrArg (fun S => Diagram.mk _ _ _ S _ _) ?_
  rw [List.map_append]
  refine congrArg₂ (· ++ ·) ?_ ?_
  · refine ((List.map_congr_left fun s hs => ?_).trans (List.map_id _)).symm
    have hlt : ∀ e, e = s.1 ∨ e = s.2.2 → ∀ i, e = End.tangle i → i < d.ends := fun e he i hi =>
      HasSkeleton.lt_ends_of_mem hd.1 hs
        (he.imp (fun h => h.symm.trans hi) fun h => h.symm.trans hi)
    have hfix : ∀ e, e = s.1 ∨ e = s.2.2 → End.map
        (Equiv.swap (d.ends + 2 * (d.loops.length - 1 - k))
          (d.ends + 2 * (d.loops.length - 1 - k) + 1)) id id e = e := fun e he => by
      rcases e with i | ⟨v, l⟩ | c
      · have := hlt _ he i rfl
        exact congrArg End.tangle (Equiv.swap_apply_of_ne_of_ne (by omega) (by omega))
      · rfl
      · rfl
    rw [Function.comp_apply, if_neg]
    · rw [hfix _ (Or.inl rfl), hfix _ (Or.inr rfl)]
      rfl
    · intro e
      have := hlt _ (Or.inr rfl) _ (congrArg (fun t : Strand => t.2.2) e)
      omega
  · refine List.ext_getElem (by simp) fun i h₁ h₂ => ?_
    have hi : i < d.loops.length := by simpa using h₁
    simp only [List.getElem_map, List.getElem_zipIdx, List.getElem_reverse, List.getElem_set,
      List.length_set, Nat.zero_add, Function.comp_apply]
    by_cases hik : k = d.loops.length - 1 - i
    · obtain rfl : i = d.loops.length - 1 - k := by omega
      simp only [if_pos hik]
      rw [if_pos (by simp [show d.loops.length - 1 - (d.loops.length - 1 - k) = k by omega])]
      simp [End.map]
    · rw [if_neg hik, if_neg fun e => ?_]
      · show _ = (End.tangle _, _, End.tangle _)
        rw [Equiv.swap_apply_of_ne_of_ne (by omega) (by omega),
          Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]
      · have := ChordRel.tangle_inj.1 (congrArg (fun t : Strand => t.2.2) e)
        omega

end Diagram

namespace ArrowSpace

variable {K : Type*} [Field K]

/-- The exchange of two ends acts on a valid diagram by renaming them. -/
theorem rewire_swap_of {D : Diagram Unit} (hD : D.Valid) {p : ℕ} (hp : p + 1 < D.ends)
    {ins out : List Bool} (hi : D.boundary = ins)
    (h : IsRenumbering [ins] out (Equiv.swap p (p + 1)) (Equiv.swap p (p + 1))) :
    rewire K true (passWiring [ins] out _ _ h) (of K true D) =
      of K true (D.mapEnds (End.map (Equiv.swap p (p + 1)) id id)) := by
  rw [rewire_of K true _ hD]
  exact (of_eq_of_same K true (valid_mapEnds_swap hD hp) (hD.rewire _)
    (strandPerm_rewire_passWiring h hD (by simpa using hi)).same).symm

variable [CharZero K]

/-- **The switch of a closed component** of the graphs on the skeleton of `g` acts on the diagrams
with the components cut open as the switch of the edge of its pair followed by the exchange of
the two ends, turns `α` of a chord diagram into `α` of the switched one with its sign and the
values of standard boxes into those of the switched diagram. -/
theorem exists_openedSwitchLoop {g : Diagram Unit} (hg : g.Valid) (hn : g.ends ≤ 2) {k : ℕ}
    (hk : k < g.loops.length) :
    ∃ U : Opened K →ₗ[K] Opened K,
      (∀ d : Diagram Unit, d.Valid → d.WenFree → SameEdges g d →
        U (toOpened K (mk K true (Orientation.orientSum K (openLoops (toFoam d))))) =
          ((-1 : K) ^ (d.loops.getD k []).length) • toOpened K (mk K true
            (Orientation.orientSum K (openLoops (toFoam (switchLoop id k d)))))) ∧
      ∀ (W : ℕ → ArrowAlgebra.Series K 2) (C : ArrowAlgebra.Series K 1) (d : Diagram Bool),
        d.Valid → d.WenFree → SameEdges g d → ∀ m,
        U (openedValue K (BoxValues.standard W C) d m) =
          openedValue K (BoxValues.standard W C) (switchLoop not k d) m := by
  classical
  set p := g.ends + 2 * (g.loops.length - 1 - k) with hp
  set F₀ := openLoops (toFoam g) with hF₀
  set b := End.tangle p with hb
  set f := End.map (Equiv.swap p (p + 1)) id id with hf
  have hgF : (toFoam g).Valid := valid_relabel _ hg
  have hF₀v : F₀.Valid := valid_openLoops hgF
  have hF₀e : F₀.ends = g.ends + 2 * g.loops.length := rfl
  have hswv : ∀ {D : Diagram Unit}, D.Valid → SameEdges F₀ D →
      (D.switch id b).Valid ∧ p + 1 < (D.switch id b).ends := fun {D} hD h => by
    refine ⟨(valid_switch id b D).2 hD, ?_⟩
    rw [(h.switch (fl := id) (fl' := id) hF₀v.1 hD.1 b).1,
      switch_eq_map (HasSkeleton.nodup_strandEnds hF₀v.1)]
    show p + 1 < F₀.ends
    omega
  have hren := isRenumbering_boundary (F₀.switch id b) (p := p) (hswv hF₀v (SameEdges.refl _)).2
  have hback : ∀ {D : Diagram Unit}, D.Valid → SameEdges F₀ D →
      SameEdges F₀ ((D.switch id b).mapEnds f) := fun {D} hD h => by
    have e : (F₀.switch id b).mapEnds f = openLoops (SKTG.switchLoop id k (toFoam g)) :=
      (openLoops_switchLoop id hgF hk).symm
    refine SameEdges.trans ?_ ((h.switch (fl := id) (fl' := id) hF₀v.1 hD.1 b).mapEnds f)
    rw [e]
    exact (sameEdges_switchLoop id k (toFoam g)).openLoops
  set L := rewire K true (passWiring _ _ _ _ hren) ∘ₗ aux K true (Sum.inl (Sum.inl b)) with hL
  have hLof : ∀ {D : Diagram Unit}, D.Valid → D.WenFree → SameEdges F₀ D →
      L (of K true D) = ((-1 : K) ^ (wordAt b D).length) •
        of K true ((D.switch id b).mapEnds f) := fun {D} hD hw h => by
    obtain ⟨hv, hlt⟩ := hswv hD h
    have hbd : (D.switch id b).boundary = (F₀.switch id b).boundary := by
      have hs := h.switch (fl := id) (fl' := id) hF₀v.1 hD.1 b
      unfold Diagram.boundary
      rw [hs.1]
      exact List.map_congr_left fun i _ => hs.isOut_eq _
    rw [hL, LinearMap.comp_apply, aux_switch_of hD hw, map_zsmul, rewire_swap_of hv hlt hbd,
      ← Int.cast_smul_eq_zsmul K]
    push_cast
    rfl
  have hq : ∀ D D' : Diagram Unit, SameEdges D D' → (SameEdges F₀ D' ↔ SameEdges F₀ D) :=
    fun D D' h => ⟨fun h' => h'.trans h.symm, fun h' => h'.trans h⟩
  obtain ⟨U, hU⟩ := exists_opened_desc (M := Opened K) _ hq (toOpened K ∘ₗ L)
    fun D hD hw hDq k' h0 hk' hev h1 h2 m hm => by
      obtain ⟨hle, ⟨i, hi, hki⟩, t, ht, htk⟩ :=
        hDq.exists_pair (show (toFoam g).ends ≤ 2 from hn) h0 hk' hev
      have hmw : m ≠ Mark.wen := fun h => hw (h ▸ hm)
      obtain ⟨c, hc⟩ := exists_aux_switch_insertAt (K := K) hD hw ht hm b
      obtain ⟨e1, e2⟩ := slide_eq_insertAt hD h1 h2 m
      set D' := D.switch id b with hD'
      obtain ⟨hv, hlt⟩ := hswv hD hDq
      have hw' : D'.WenFree := (wenFree_switch id b D).2 hw
      have hm' : m ∈ D'.marks := (mem_marks_switch id b D m).2 hm
      have hD'' := hback hD hDq
      have hrew : ∀ a, t.1 = a ∨ t.2.2 = a →
          rewire K true (passWiring _ _ _ _ hren)
              (of K true (insertAt a m (D'.bindMarks (rmF m)))) =
            of K true (insertAt (f a) m ((D'.mapEnds f).bindMarks (rmF m))) := fun a ha => by
        obtain ⟨s, hs, hsa⟩ : ∃ s ∈ D'.strands, s.1 = a ∨ s.2.2 = a := by
          rw [hD', switch_eq_map (HasSkeleton.nodup_strandEnds hD.1)]
          exact ⟨_, List.mem_map_of_mem ht, (revAt_end_iff b a t).2 ha⟩
        have he : SameEdges D' (insertAt a m (D'.bindMarks (rmF m))) :=
          (sameEdges_bindMarks _ _).trans (sameEdges_insertAt _ _ _)
        have hbd : (insertAt a m (D'.bindMarks (rmF m))).boundary =
            (F₀.switch id b).boundary := by
          have hs := (hDq.switch (fl := id) (fl' := id) hF₀v.1 hD.1 b).trans he
          unfold Diagram.boundary
          rw [hs.1]
          exact List.map_congr_left fun i _ => hs.isOut_eq _
        rw [rewire_swap_of (valid_insertAt_rmF hv hmw hm' ⟨s, hs, hsa⟩) (he.1.symm ▸ hlt) hbd,
          ← insertAt_mapEnds (swapTangles_injective p), ← bindMarks_mapEnds]
      simp only [LinearMap.comp_apply, hL, e1, e2, hc _ (Or.inr htk.2), hc _ (Or.inl htk.1),
        map_zsmul, hrew _ (Or.inr htk.2), hrew _ (Or.inl htk.1)]
      refine congrArg _ ?_
      have hv'' : (D'.mapEnds f).Valid := valid_mapEnds_swap hv hlt
      have hmk : (D'.mapEnds f).marks = D'.marks := congrArg List.flatten (words_mapEnds f D')
      have hw'' : (D'.mapEnds f).WenFree := fun h => hw' (hmk ▸ h)
      have hm'' : m ∈ (D'.mapEnds f).marks := hmk.symm ▸ hm'
      have hiso : ∀ x, (D'.mapEnds f).isOut x = D.isOut x := fun x =>
        (hD''.isOut_eq x).trans (hDq.isOut_eq x).symm
      have hk'' : k' + 2 ≤ (D'.mapEnds f).ends := by rw [hD''.1, ← hDq.1]; exact hk'
      have hev'' : Even ((D'.mapEnds f).ends - k') := by rw [hD''.1, ← hDq.1]; exact hev
      have hslide := toOpened_insertAt_slide (K := K) hv'' hw'' h0 hk'' hev''
        ((hiso _).trans h1) ((hiso _).trans h2) hm''
      have hfi : ∀ x, f (End.tangle x) = End.tangle (Equiv.swap p (p + 1) x) := fun _ => rfl
      have hge : (toFoam g).ends = g.ends := rfl
      rw [hfi, hfi]
      by_cases hkp : k' = p
      · subst hkp
        rw [Equiv.swap_apply_left, Equiv.swap_apply_right]
        exact hslide.symm
      · rw [Equiv.swap_apply_of_ne_of_ne hkp (by omega),
          Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]
        exact hslide
  refine ⟨U, fun d hd hw hdg => ?_, fun W C d hd hw hdg m => ?_⟩
  · have hFv := valid_openLoops_toFoam hd
    have hFw := wenFree_openLoops (wenFree_toFoam hw)
    have hFq : SameEdges F₀ (openLoops (toFoam d)) := hdg.toFoam.openLoops
    have hkd : k < (toFoam d).loops.length := lt_of_lt_of_eq hk hdg.2.2.2.2.symm
    have hpd : (toFoam d).ends + 2 * ((toFoam d).loops.length - 1 - k) = p := by
      rw [hp, show (toFoam d).ends = g.ends from hdg.1,
        show (toFoam d).loops.length = g.loops.length from hdg.2.2.2.2]
    refine (map_orientSum_eq hFv hFw (f := U ∘ₗ toOpened K) (g := toOpened K ∘ₗ L)
      fun D _ hDw hDe => hU D hDw (hFq.trans hDe)).trans ?_
    rw [LinearMap.comp_apply, Orientation.mk_orientSum, Orientation.mk_orientSum, map_sum,
      map_sum, map_sum, Finset.smul_sum]
    have hD₁ : openLoops (toFoam (switchLoop id k d)) =
        ((openLoops (toFoam d)).switch id b).mapEnds f := by
      rw [toFoam_switchLoop, openLoops_switchLoop id (show (toFoam d).Valid from valid_relabel _ hd)
        hkd, hpd]
    have hc : (openLoops (toFoam (switchLoop id k d))).chords.length =
        (openLoops (toFoam d)).chords.length := by
      rw [hD₁, chords_mapEnds, chords_switch]
    rw [hc]
    refine Finset.sum_congr rfl fun T _ => ?_
    have hTw : ((openLoops (toFoam d)).mapMarks (flipMark T)).WenFree := fun hm => by
      rw [marks_mapMarks] at hm
      obtain ⟨z, hz, e'⟩ := List.mem_map.1 hm
      exact Orientation.flipMark_ne_wen T (fun e'' : z = Mark.wen => hFw (e'' ▸ hz)) e'
    rw [hLof (Orientation.valid_flip hFv T) hTw (hFq.trans (sameEdges_mapMarks _ _)), map_smul,
      switch_mapMarks hFv, hD₁, mapMarks_mapEnds]
    refine congrArg₂ (fun a b => a • b) (congrArg (fun l : ℕ => (-1 : K) ^ l) ?_) rfl
    rw [mapMarks_eq_reword, wordAt_reword rfl, List.length_map]
    have hat := strandAt_openLoops_pair (show (toFoam d).Valid from valid_relabel _ hd) hkd
    rw [hpd] at hat
    unfold wordAt
    rw [hb, hat]
    exact congrArg List.length (List.getD_eq_getElem d.loops [] hkd).symm
  · have hFv := valid_openLoops_toFoam hd
    have hFq : SameEdges F₀ (openLoops (toFoam d)) := hdg.toFoam.openLoops
    have hkd : k < (toFoam d).loops.length := lt_of_lt_of_eq hk hdg.2.2.2.2.symm
    have hpd : (toFoam d).ends + 2 * ((toFoam d).loops.length - 1 - k) = p := by
      rw [hp, show (toFoam d).ends = g.ends from hdg.1,
        show (toFoam d).loops.length = g.loops.length from hdg.2.2.2.2]
    have hfl : SameEdges ((openLoops (toFoam d)).switch not b) (F₀.switch id b) :=
      hFq.symm.switch hFv.1 hF₀v.1 b
    have hv₁ : ((openLoops (toFoam d)).switch not b).Valid := (valid_switch not b _).2 hFv
    have hlt : p + 1 < ((openLoops (toFoam d)).switch not b).ends := by
      rw [← hfl.1]
      exact (hswv hF₀v (SameEdges.refl _)).2
    have hbd : ((openLoops (toFoam d)).switch not b).boundary = (F₀.switch id b).boundary := by
      unfold Diagram.boundary
      rw [hfl.1]
      exact List.map_congr_left fun i _ => (hfl.isOut_eq _).symm
    refine (map_value_eq (BoxValues.standard W C) hFv (wenFree_openLoops (wenFree_toFoam hw)) m
      (f := U ∘ₗ toOpened K) (g := toOpened K ∘ₗ L)
      fun D _ hDw hDe => hU D hDw (hFq.trans hDe)).trans ?_
    unfold openedValue
    rw [LinearMap.comp_apply, toFoam_switchLoop,
      openLoops_switchLoop not (show (toFoam d).Valid from valid_relabel _ hd) hkd, hpd,
      value_same K true _ (valid_mapEnds_swap hv₁ hlt) (hv₁.rewire _)
        (strandPerm_rewire_passWiring hren hv₁ (by simpa using hbd)).same,
      value_rewire K true _ hv₁,
      show Diagram.switch not b (openLoops (toFoam d)) = switchEdge b (openLoops (toFoam d)) from
        rfl, value_switchEdge K true W C hFv b]
    rfl

end ArrowSpace

end WFoamB
