import Canon.Lemmas.WFoam.RelSpan.Stable
import Canon.Lemmas.WFoam.EndWens
import Canon.Lemmas.WFoam.CongParity

/-!
# Freeing an edge of an arrow diagram from its wens

Bar-Natan and Dancso, *Finite type invariants of w-knotted objects II*, unzip an edge with wens
after moving the wens to other edges, or removing them, by the wen relations. This file shows
that this can always be done for the edge from the stem of a vertex to the stem of another vertex
or to a cap: the relations FR and W² move its wens to its end and leave at most one, and TV or CW
removes that one.

## Main results

* `WFoamB.ArrowSpace.exists_stem_without_wens`: the edge is freed from its wens, up to a sign.
* `WFoamB.ArrowSpace.formalSum_aux_sub_mem_span`: the auxiliary operations give the same result
  before and after.
-/

namespace WFoamB

open Diagram

namespace ArrowSpace

variable (K : Type*) [Field K]

/-- In a valid diagram the relations FR and W² move the wens of every edge and closed component
behind its other marks, up to a sign, and leave at most one of them. -/
theorem exists_mapWords_wens_last {d : Diagram Unit} (hd : d.Valid) :
    ∃ (s : ℤ) (g : List Mark → List Mark), (s = 1 ∨ s = -1) ∧ (d.mapWords g).Valid ∧
      (∀ w, wenCount (g w) % 2 = wenCount w % 2) ∧
      (∀ w ∈ (d.mapWords g).words, ∀ x, ¬ [Mark.wen, x] <:+: w) ∧
      Finsupp.single d (1 : K) - Finsupp.single (d.mapWords g) (s : K) ∈
        Submodule.span K (ArrowRel K false) := by
  induction hn : d.wenWeight using Nat.strong_induction_on generalizing d with
  | _ n ih =>
  by_cases h : ∃ w ∈ d.words, ∃ x, [Mark.wen, x] <:+: w
  · obtain ⟨w, hw, x, hx⟩ := h
    have hxm : x ∈ d.marks :=
      List.mem_flatten.2 ⟨w, hw, hx.subset (List.mem_cons_of_mem _ List.mem_cons_self)⟩
    obtain ⟨s, f, hs, hf, hlt, hv, hr⟩ : ∃ (s : ℤ) (f : List Mark → List Mark),
        (s = 1 ∨ s = -1) ∧ (∀ w, wenCount (f w) % 2 = wenCount w % 2) ∧
        (d.mapWords f).wenWeight < d.wenWeight ∧ (d.mapWords f).Valid ∧
        Finsupp.single d (1 : K) - Finsupp.single (d.mapWords f) (s : K) ∈
          Submodule.span K (ArrowRel K false) := by
      rcases x with (c | c) | u
      · refine ⟨-1, swapAdj Mark.wen (Mark.over c), Or.inr rfl,
          fun u => by rw [wenCount_swapAdj], wenWeight_mapWords_lt
            (wenWeight_swapAdj_le (over_ne_wen c)) hw (wenWeight_swapAdj_lt (over_ne_wen c) w hx),
          ArrowFlow.valid_mapWords_swapAdj hd _ _, ?_⟩
        have := single_add_single_swapAdj_over_mem_span K hd
          (hd.chord_lt (x := Mark.over c) hxm rfl) ⟨w, hw, hx⟩
        simpa [Finsupp.single_neg] using this
      · refine ⟨1, swapAdj Mark.wen (Mark.under c), Or.inl rfl,
          fun u => by rw [wenCount_swapAdj], wenWeight_mapWords_lt
            (wenWeight_swapAdj_le (under_ne_wen c)) hw (wenWeight_swapAdj_lt (under_ne_wen c) w hx),
          ArrowFlow.valid_mapWords_swapAdj hd _ _, ?_⟩
        simpa using single_sub_single_swapAdj_under_mem_span K hd
          (hd.chord_lt (x := Mark.under c) hxm rfl)
      · refine ⟨1, dropWens, Or.inl rfl, wenCount_dropWens, wenWeight_mapWords_lt
          wenWeight_dropWens_le hw (wenWeight_dropWens_lt w hx),
          hd.mapWords fun w => List.Perm.of_eq (filter_dropWens w), ?_⟩
        simpa using single_sub_single_dropWens_mem_span K hd
    obtain ⟨s', g, hs', hv', hg, hlast, hr'⟩ := ih _ (hn ▸ hlt) hv rfl
    rw [mapWords_mapWords] at hv' hlast hr'
    refine ⟨s * s', g ∘ f, ?_, hv', fun w => (hg _).trans (hf w), hlast, ?_⟩
    · rcases hs with rfl | rfl <;> rcases hs' with rfl | rfl <;> simp
    · have h2 := Submodule.add_mem _ hr (Submodule.smul_mem _ (s : K) hr')
      have e : ∀ a b c : Diagram Unit →₀ K, a - b + (b - c) = a - c := fun a b c => by abel
      rw [smul_sub, Finsupp.smul_single, Finsupp.smul_single, smul_eq_mul, smul_eq_mul, mul_one,
        e] at h2
      push_cast
      exact h2
  · push Not at h
    have e : d.mapWords id = d := mapWords_eq_self fun w _ => rfl
    refine ⟨1, id, Or.inl rfl, by rwa [e], fun _ => rfl, ?_, ?_⟩
    · rw [e]
      exact h
    · rw [e]
      simp

/-- Twisting a diagram at some vertices and caps (a wen on every edge next to each of them, and
the types of the vertices changed) is a consequence of the relations TV and CW. -/
theorem parityEq_and_single_twist_sub_single_mem_span {d : Diagram Unit} (hd : d.Valid)
    {V C : List ℕ} (hV : V.Nodup) (hVlt : ∀ v ∈ V, v < d.vertices.length) (hC : C.Nodup)
    (hClt : ∀ k ∈ C, k < d.caps) : ParityEq (twist (potOf false V C) d) d ∧
    Finsupp.single (twist (potOf false V C) d) (1 : K) - Finsupp.single d 1 ∈
      Submodule.span K (ArrowRel K false) := by
  have hU : ∀ l : List Unit, (l.map fun _ => true).map (fun _ => ()) = l :=
    fun l => by rw [List.map_map]; exact List.map_id l
  have he : (d.mapChords fun _ => true).Valid := by
    refine ⟨hd.1, ?_⟩
    rw [show (d.mapChords fun _ => true).chords.length = d.chords.length from List.length_map _]
    exact hd.2
  have h := reflTransGen_twist_potOf he false C hC hClt V hV hVlt
  rw [twist_potOf_false] at h
  have hinv : ∀ a b, Relation.ReflTransGen WenRel a b →
      ParityEq a b ∧ signedArrows K a = signedArrows K b := by
    intro a b h
    induction h with
    | refl => exact ⟨ParityEq.refl a, rfl⟩
    | tail _ h ih => exact ⟨ih.1.trans h.wRel.parityEq,
        ih.2.trans (signedArrows_eq_of_wenMoveRel K (Or.inl h))⟩
  obtain ⟨hp, hs⟩ := hinv _ _ h
  refine ⟨hp, ?_⟩
  have hc : ∀ D : Diagram Bool, D.chords = d.chords.map (fun _ => true) →
      signedArrows K D = of K false (D.mapChords fun _ => ()) := fun D hD => by
    unfold signedArrows
    rw [hD, List.count_eq_zero.2 fun h => by simp at h, pow_zero, one_smul]
  rw [hc _ rfl, hc _ rfl] at hs
  rw [← ideal_eq_span]
  refine (Submodule.Quotient.eq _).1 ?_
  have e : ∀ D : Diagram Unit, D.chords = d.chords →
      (D.mapChords fun _ => true).mapChords (fun _ => ()) = D := fun D _ =>
    Diagram.ext_of rfl rfl rfl rfl rfl (hU D.chords)
  have e1 := e (twist (potOf false V C) d) rfl
  have e2 := e d rfl
  change of K false ((twist (potOf false V C) d).mapChords (fun _ => true) |>.mapChords
    fun _ => ()) = of K false _ at hs
  rw [e1, e2] at hs
  exact hs

/-- The edge that starts at an end, after a change of the edges that keeps where they start. -/
theorem strandFrom_of_strands_eq_map {d d' : Diagram Unit} {E : Strand → Strand}
    (hE : ∀ s, (E s).1 = s.1) (h : d'.strands = d.strands.map E) (ε : End) :
    d'.strandFrom ε = (d.strandFrom ε).map E := by
  unfold Diagram.strandFrom
  rw [h, List.find?_map]
  simp only [Function.comp_def, hE]

/-- The edge from the stem of a vertex to the stem of another vertex or to a cap is freed from
its wens by the relations of arrow diagrams, up to a sign. -/
theorem exists_stem_without_wens {d : Diagram Unit} (hd : d.Valid) {v : ℕ} {w : List Mark}
    {b : End} (hs : d.strandFrom (End.leg v 0) = some (End.leg v 0, w, b))
    (hb : (∃ v', v ≠ v' ∧ b = End.leg v' 0) ∨ ∃ c, b = End.cap c) :
    ∃ (s : ℤ) (d' : Diagram Unit) (u : List Mark), (s = 1 ∨ s = -1) ∧ d'.Valid ∧
      ParityEq d d' ∧ d'.strandFrom (End.leg v 0) = some (End.leg v 0, u, b) ∧ Mark.wen ∉ u ∧
      Finsupp.single d (1 : K) - Finsupp.single d' (s : K) ∈
        Submodule.span K (ArrowRel K false) := by
  have hbs : b ∈ d.skeletonEnds := hd.1.subset (List.mem_flatMap.2
    ⟨_, List.mem_of_find?_eq_some hs, List.mem_cons_of_mem _ List.mem_cons_self⟩)
  obtain ⟨V, C, hV, hVlt, hC, hClt, hp0, hpb⟩ : ∃ V C : List ℕ, V.Nodup ∧
      (∀ v ∈ V, v < d.vertices.length) ∧ C.Nodup ∧ (∀ k ∈ C, k < d.caps) ∧
      potOf false V C (End.leg v 0) = false ∧
      potOf false V C b = decide (wenCount w % 2 = 1) := by
    by_cases h : wenCount w % 2 = 1
    · rcases hb with ⟨v', hv, rfl⟩ | ⟨c, rfl⟩
      · refine ⟨[v'], [], List.nodup_singleton v', ?_, List.nodup_nil, by simp, ?_, ?_⟩
        · simpa using lt_of_leg_mem_skeletonEnds hbs
        · simp [potOf_leg, hv]
        · simp [potOf_leg, h]
      · refine ⟨[], [c], List.nodup_nil, by simp, List.nodup_singleton c, ?_, ?_, ?_⟩
        · simpa using lt_of_cap_mem_skeletonEnds hbs
        · simp [potOf_leg]
        · simp [potOf_cap, h]
    · refine ⟨[], [], List.nodup_nil, by simp, List.nodup_nil, by simp, by simp [potOf_leg], ?_⟩
      rcases hb with ⟨v', hv, rfl⟩ | ⟨c, rfl⟩
      · simp [potOf_leg, h]
      · simp [potOf_cap, h]
  obtain ⟨hpar, hr⟩ := parityEq_and_single_twist_sub_single_mem_span K hd hV hVlt hC hClt
  set D := twist (potOf false V C) d with hDdef
  have hD : D.strandFrom (End.leg v 0) = some (End.leg v 0,
      w ++ if wenCount w % 2 = 1 then [Mark.wen] else [], b) := by
    rw [strandFrom_of_strands_eq_map (d := d) (d' := D) (E := fun s => (s.1,
      (if potOf false V C s.1 then [Mark.wen] else []) ++ s.2.1 ++
        (if potOf false V C s.2.2 then [Mark.wen] else []), s.2.2)) (fun _ => rfl) rfl, hs]
    simp [hp0, hpb]
  obtain ⟨s, g, hs', hv', hg, hlast, hr'⟩ := exists_mapWords_wens_last K (hd.twist _)
  have hu : (D.mapWords g).strandFrom (End.leg v 0) = some (End.leg v 0,
      g (w ++ if wenCount w % 2 = 1 then [Mark.wen] else []), b) := by
    rw [strandFrom_of_strands_eq_map (d := D) (d' := D.mapWords g)
      (E := fun s => (s.1, g s.2.1, s.2.2)) (fun _ => rfl) rfl, hD]
    rfl
  refine ⟨s, D.mapWords g, _, hs', hv', hpar.symm.trans
    (parityEq_of_wenSame (wenSame_mapWords D g hg) rfl rfl), hu, ?_, ?_⟩
  · refine wen_notMem_of_even _ ?_ (hlast _ (List.mem_append_left _
      (List.mem_map.2 ⟨_, List.mem_of_find?_eq_some hu, rfl⟩)))
    rw [hg]
    unfold wenCount
    rw [List.count_append]
    split_ifs <;> simp <;> omega
  · have := Submodule.sub_mem _ hr' hr
    rwa [sub_sub_sub_cancel_left] at this

/-- Where the relations turn a valid diagram into a multiple of another one, they turn the terms of
an auxiliary operation on the first into the same multiple of its terms on the second. -/
theorem formalSum_aux_sub_mem_span (o : Bool) (i : (End ⊕ End ⊕ End) ⊕ Unit) {d d' : Diagram Unit}
    (hd : d.Valid) (hd' : d'.Valid) {c : K}
    (h : Finsupp.single d (1 : K) - Finsupp.single d' c ∈ Submodule.span K (ArrowRel K o)) :
    ArrowRel.formalSum K (ArrowOp.aux i d) - c • ArrowRel.formalSum K (ArrowOp.aux i d') ∈
      Submodule.span K (ArrowRel K o) := by
  have hg : ∀ D : Diagram Unit, D.Valid → guard D (ArrowOp.aux i D) = ArrowOp.aux i D :=
    fun D hD => by rw [guard, if_pos hD, if_pos fun t ht => ArrowOp.valid_of_mem_aux hD i ht]
  have := (stable_span_arrowRel K o).2.2.2 i _ h
  rwa [map_sub, auxLin_eq_opLin, opLin_single, opLin_single, one_smul, hg d hd, hg d' hd'] at this

end ArrowSpace

end WFoamB
