import Canon.Lemmas.WFoam.RelSpan.Contract
import Canon.Lemmas.WFoam.RelSpan.Frame
import Canon.Lemmas.WFoam.RelSpan.Juxt

/-!
# The span of the relations of arrow diagrams: wiring diagrams

Gluing two tangle ends sends every relation of arrow diagrams on foam skeleta into the linear
span of the relations (`WFoamB.ArrowSpace.opLin_contract_mem_span_arrowRel`): each form of
relation is sent to a relation of the same form on the glued diagram, except that a pair of
neighbouring wens may be cut by the gluing, which is repaired by the cancellation of wens. The
action of a wiring diagram is a disjoint union with a fixed diagram followed by such gluings,
on all diagrams of a relation at once, so it sends every relation into the span as well
(`WFoamB.ArrowSpace.rewireLin_mem_span_arrowRel`).
-/

namespace WFoamB

open Diagram

namespace Mark

/-- Removing the first two neighbouring wens of the first of two words does not change their
concatenation with its wens cancelled. -/
private theorem cancelWens_dropWens_append (u v : List Mark) :
    cancelWens (dropWens u ++ v) = cancelWens (u ++ v) := by
  rcases OneArrow.dropWens_cases u with e | ⟨p, r, hu, e⟩
  · rw [e]
  · rw [e, hu, List.append_assoc, List.append_assoc]
    exact (cancelWensAux_append_wen_wen p false (r ++ v)).symm

/-- Removing the first two neighbouring wens of the second of two words does not change their
concatenation with its wens cancelled. -/
private theorem cancelWens_append_dropWens (u v : List Mark) :
    cancelWens (u ++ dropWens v) = cancelWens (u ++ v) := by
  rcases OneArrow.dropWens_cases v with e | ⟨p, r, hv, e⟩
  · rw [e]
  · rw [e, hv, ← List.append_assoc, ← List.append_assoc]
    exact (cancelWensAux_append_wen_wen (u ++ p) false r).symm

/-- Moving a wen across an arrow end that follows it respects the concatenation of two words,
when the arrow end occurs at most once on the two words and, on each of them, only after a
wen. -/
private theorem swapAdj_wen_append {y : Mark} (hy : y ≠ Mark.wen) {u v : List Mark}
    (hc : (u ++ v).count y ≤ 1) (hu : y ∈ u → [Mark.wen, y] <:+: u)
    (hv : y ∈ v → [Mark.wen, y] <:+: v) :
    swapAdj Mark.wen y (u ++ v) = swapAdj Mark.wen y u ++ swapAdj Mark.wen y v := by
  by_cases h1 : y ∈ u
  · obtain ⟨p, r, rfl⟩ := hu h1
    have hcnt := hc
    simp only [List.count_append, List.count_cons, List.count_nil, beq_iff_eq, Ne.symm hy,
      if_false, if_true] at hcnt
    have hp : y ∉ p := fun h => by have := List.count_pos_iff.2 h; omega
    have hr : y ∉ r := fun h => by have := List.count_pos_iff.2 h; omega
    have hv' : y ∉ v := fun h => by have := List.count_pos_iff.2 h; omega
    have e1 : p ++ [Mark.wen, y] ++ r ++ v = p ++ Mark.wen :: y :: (r ++ v) := by simp
    have e2 : p ++ [Mark.wen, y] ++ r = p ++ Mark.wen :: y :: r := by simp
    rw [e1, e2, swapAdj_append_of_not_mem p hp, swapAdj_append_of_not_mem p hp,
      ArrowFlow.swapAdj_of_not_mem _ _ v hv']
    simp
  · rw [ArrowFlow.swapAdj_of_not_mem _ _ u h1]
    by_cases h2 : y ∈ v
    · obtain ⟨p, r, rfl⟩ := hv h2
      have hcnt := hc
      simp only [List.count_append, List.count_cons, List.count_nil, beq_iff_eq, Ne.symm hy,
        if_false, if_true] at hcnt
      have hp : y ∉ p := fun h => by have := List.count_pos_iff.2 h; omega
      have e1 : u ++ (p ++ [Mark.wen, y] ++ r) = (u ++ p) ++ Mark.wen :: y :: r := by simp
      have e2 : p ++ [Mark.wen, y] ++ r = p ++ Mark.wen :: y :: r := by simp
      rw [e1, e2, swapAdj_append_of_not_mem (u ++ p) (by
        rw [List.mem_append]
        exact fun h => h.elim h1 hp), swapAdj_append_of_not_mem p hp, List.append_assoc]
    · rw [ArrowFlow.swapAdj_of_not_mem _ _ v h2, ArrowFlow.swapAdj_of_not_mem _ _ (u ++ v) (by
        rw [List.mem_append]
        exact fun h => h.elim h1 h2)]

end Mark

namespace Diagram

/-- In a diagram with its skeleton, a mark that is the nearest one to an end lies on the only
edge at this end, whose word is therefore not empty. -/
private theorem NextTo.ne_nil {σ : Type} {d : Diagram σ} {x : Mark} {ε : End} (h : NextTo x ε d)
    (hd : d.HasSkeleton) : ∀ s ∈ d.strands, s.1 = ε ∨ s.2.2 = ε → s.2.1 ≠ [] := by
  obtain ⟨s₀, hs₀, h₀⟩ := h
  intro s hs hε hnil
  have hss : s = s₀ := by
    rcases hε with e | e <;> rcases h₀ with ⟨e₀, -⟩ | ⟨e₀, -⟩
    · exact hd.eq_of_start hs hs₀ (e.trans e₀.symm)
    · exact absurd (List.mem_map.2 ⟨s₀, hs₀, e₀⟩)
        (hd.not_mem_stops (List.mem_map.2 ⟨s, hs, e⟩))
    · exact absurd (List.mem_map.2 ⟨s, hs, e⟩)
        (hd.not_mem_stops (List.mem_map.2 ⟨s₀, hs₀, e₀⟩))
    · exact List.inj_on_of_nodup_map hd.nodup_stops hs hs₀ (e.trans e₀.symm)
  subst hss
  rw [hnil] at h₀
  rcases h₀ with ⟨-, h₀⟩ | ⟨-, h₀⟩ <;> cases h₀

/-- In a valid diagram in which a wen stands immediately before an arrow end, moving the wen
across the arrow end respects the concatenation of the words of two different edges. -/
private theorem Valid.swapAdj_wen_append {d : Diagram Unit} (hd : d.Valid) {y : Mark}
    (hy : y ≠ Mark.wen) (hb : Before Mark.wen y d) {s s' : Strand} (hs : s ∈ d.strands)
    (hs' : s' ∈ d.strands) (hne : s ≠ s') :
    swapAdj Mark.wen y (s.2.1 ++ s'.2.1) =
      swapAdj Mark.wen y s.2.1 ++ swapAdj Mark.wen y s'.2.1 := by
  obtain ⟨w₀, hw₀, hin⟩ := hb
  have hy₀ : y ∈ w₀ := hin.subset (List.mem_cons_of_mem _ List.mem_cons_self)
  have hw : ∀ t ∈ d.strands, t.2.1 ∈ d.words := fun t ht =>
    List.mem_append_left _ (List.mem_map.2 ⟨t, ht, rfl⟩)
  refine Mark.swapAdj_wen_append hy ?_
    (fun h => by rw [hd.eq_of_mem_words (hw s hs) hw₀ hy h hy₀]; exact hin)
    (fun h => by rw [hd.eq_of_mem_words (hw s' hs') hw₀ hy h hy₀]; exact hin)
  rw [List.count_append]
  have h1 := hd.count_le_one (hw s hs) hy
  have h2 := hd.count_le_one (hw s' hs') hy
  by_cases hm : y ∈ s.2.1
  · have := List.count_eq_zero.2 (ArrowFlow.not_mem_of_mem_erase hd hs
      ((List.mem_erase_of_ne (Ne.symm hne)).2 hs') hy hm)
    omega
  · have := List.count_eq_zero.2 hm
    omega

end Diagram

namespace ArrowFlow

variable (K : Type*) [Field K]

/-- The linear map of an operation on diagrams sends a valid diagram with a coefficient to its
image with this coefficient. -/
private theorem opLin_single_of_valid (f : Diagram Unit → Diagram Unit) {d : Diagram Unit}
    (hd : d.Valid) (c : K) : opLin K f (Finsupp.single d c) = Finsupp.single (f d) c := by
  unfold opLin termLin
  rw [Finsupp.linearCombination_single]
  dsimp only
  rw [if_pos hd, formalSum_one, Finsupp.smul_single, smul_eq_mul, mul_one]

/-- The linear map of an operation on diagrams, on a formal sum of valid diagrams. -/
private theorem opLin_formalSum (f : Diagram Unit → Diagram Unit) {ts : List (ℤ × Diagram Unit)}
    (h : ∀ t ∈ ts, t.2.Valid) :
    opLin K f (ArrowRel.formalSum K ts) =
      ArrowRel.formalSum K (ts.map fun t => (t.1, f t.2)) := by
  induction ts with
  | nil => rw [List.map_nil, ArrowFlow.formalSum_nil, map_zero]
  | cons t ts ih =>
    rw [List.map_cons, ArrowSpace.formalSum_cons, ArrowSpace.formalSum_cons, map_add,
      opLin_single_of_valid K f (h t List.mem_cons_self),
      ih fun t' ht' => h t' (List.mem_cons_of_mem _ ht')]

/-- The linear maps of two operations that agree on the valid diagrams of a combination agree
on it. -/
private theorem opLin_congr {f g : Diagram Unit → Diagram Unit} {x : Diagram Unit →₀ K}
    (h : ∀ d ∈ x.support, d.Valid → f d = g d) : opLin K f x = opLin K g x := by
  unfold opLin termLin
  rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply]
  refine Finsupp.sum_congr fun d hd => ?_
  dsimp only
  by_cases hv : d.Valid
  · rw [if_pos hv, if_pos hv, h d hd hv]
  · rw [if_neg hv, if_neg hv]

/-- The linear map of an operation that fixes the diagrams of a combination of valid diagrams
fixes the combination. -/
private theorem opLin_eq_self {f : Diagram Unit → Diagram Unit} {x : Diagram Unit →₀ K}
    (h : ∀ d ∈ x.support, d.Valid ∧ f d = d) : opLin K f x = x := by
  unfold opLin termLin
  rw [Finsupp.linearCombination_apply]
  conv_rhs => rw [← Finsupp.sum_single x]
  refine Finsupp.sum_congr fun d hd => ?_
  dsimp only
  rw [if_pos (h d hd).1, formalSum_one, (h d hd).2, Finsupp.smul_single, smul_eq_mul, mul_one]

end ArrowFlow

namespace ArrowSpace

variable (K : Type*) [Field K] (o : Bool)

/-- Gluing two tangle ends commutes with moving a mark next to another mark. -/
theorem contract_reattach (i j : ℕ) (d : Diagram Unit) (m m' : Mark) (b : Bool) :
    contract i j (ArrowRel.reattach d m m' b) = ArrowRel.reattach (contract i j d) m m' b :=
  contract_bindMarks _ i j d

/-- Gluing two tangle ends sends every relation of arrow diagrams into the span of the
relations. -/
theorem opLin_contract_mem_span_arrowRel (i j : ℕ) {r : Diagram Unit →₀ K}
    (hr : r ∈ ArrowRel K o) :
    ArrowFlow.opLin K (contract i j) r ∈ Submodule.span K (ArrowRel K o) := by
  have ho : ∀ {a b : ℕ}, a ≠ b → Mark.over a ≠ Mark.over b := fun hab h =>
    hab (Sum.inl.inj (Sum.inl.inj h))
  have hu : ∀ {a b : ℕ}, a ≠ b → Mark.under a ≠ Mark.under b := fun hab h =>
    hab (Sum.inr.inj (Sum.inl.inj h))
  have hleg : ∀ (v : ℕ) (l : Leg) (k : ℕ), End.leg v l ≠ End.tangle k := fun v l k h => by
    cases h
  have hcap : ∀ (c : ℕ) (k : ℕ), End.cap c ≠ End.tangle k := fun c k h => by cases h
  refine forall_mem_arrowRel K o
    (P := fun r => ArrowFlow.opLin K (contract i j) r ∈ Submodule.span K (ArrowRel K o))
    ?same ?rename ?tc ?fourT ?ri ?vi ?cp ?frHead ?w2 ?cw ?tv ?frTail hr
  case same =>
    intro d d' hd hd' h
    rw [map_sub, ArrowFlow.opLin_single_of_valid K _ hd, ArrowFlow.opLin_single_of_valid K _ hd']
    exact single_sub_single_mem_span_of_same K o (hd.contract i j) (hd'.contract i j)
      (h.contract hd.1 i j)
  case rename =>
    intro d σ hd hd'
    rw [map_sub, ArrowFlow.opLin_single_of_valid K _ hd, ArrowFlow.opLin_single_of_valid K _ hd',
      contract_mapMarks]
    refine single_sub_single_mem_span_of_rename K o (hd.contract i j) σ ?_
    rw [← contract_mapMarks]
    exact hd'.contract i j
  case tc =>
    intro d a b hd ha hb hab
    have hval : ∀ t ∈ ArrowRel.tcTerms d a b, t.2.Valid := by
      intro t ht
      unfold ArrowRel.tcTerms at ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl <;>
        exact ArrowFlow.valid_reattach hd (ho hab) (over_ne_wen a) (over_ne_wen b)
          (ArrowFlow.over_mem_marks hd ha) (ArrowFlow.over_mem_marks hd hb) _
    have e : (ArrowRel.tcTerms d a b).map (fun t => (t.1, contract i j t.2)) =
        ArrowRel.tcTerms (contract i j d) a b := by
      simp only [ArrowRel.tcTerms, List.map_cons, List.map_nil, contract_reattach]
    rw [ArrowFlow.opLin_formalSum K _ hval, e]
    exact formalSum_tcTerms_mem_span K o (hd.contract i j) (by rwa [chords_contract])
      (by rwa [chords_contract]) hab
  case fourT =>
    intro d a b hd ha hb hab
    have hval : ∀ t ∈ ArrowRel.fourTTerms d a b, t.2.Valid := by
      intro t ht
      unfold ArrowRel.fourTTerms at ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl
      · exact ArrowFlow.valid_reattach hd (ArrowFlow.over_ne_under b a).symm (under_ne_wen a)
          (over_ne_wen b) (ArrowFlow.under_mem_marks hd ha) (ArrowFlow.over_mem_marks hd hb) _
      · exact ArrowFlow.valid_reattach hd (ArrowFlow.over_ne_under b a).symm (under_ne_wen a)
          (over_ne_wen b) (ArrowFlow.under_mem_marks hd ha) (ArrowFlow.over_mem_marks hd hb) _
      · exact ArrowFlow.valid_reattach hd (hu hab) (under_ne_wen a) (under_ne_wen b)
          (ArrowFlow.under_mem_marks hd ha) (ArrowFlow.under_mem_marks hd hb) _
      · exact ArrowFlow.valid_reattach hd (hu hab) (under_ne_wen a) (under_ne_wen b)
          (ArrowFlow.under_mem_marks hd ha) (ArrowFlow.under_mem_marks hd hb) _
    have e : (ArrowRel.fourTTerms d a b).map (fun t => (t.1, contract i j t.2)) =
        ArrowRel.fourTTerms (contract i j d) a b := by
      simp only [ArrowRel.fourTTerms, List.map_cons, List.map_nil, contract_reattach]
    rw [ArrowFlow.opLin_formalSum K _ hval, e]
    exact formalSum_fourTTerms_mem_span K o (hd.contract i j) (by rwa [chords_contract])
      (by rwa [chords_contract]) hab
  case ri =>
    intro d a hd ha
    have hval : ∀ t ∈ ArrowRel.riTerms d a, t.2.Valid := by
      intro t ht
      unfold ArrowRel.riTerms at ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl <;>
        exact ArrowFlow.valid_reattach hd (ArrowFlow.over_ne_under a a).symm (under_ne_wen a)
          (over_ne_wen a) (ArrowFlow.under_mem_marks hd ha) (ArrowFlow.over_mem_marks hd ha) _
    have e : (ArrowRel.riTerms d a).map (fun t => (t.1, contract i j t.2)) =
        ArrowRel.riTerms (contract i j d) a := by
      simp only [ArrowRel.riTerms, List.map_cons, List.map_nil, contract_reattach]
    rw [ArrowFlow.opLin_formalSum K _ hval, e]
    exact formalSum_riTerms_mem_span K o (hd.contract i j) (by rwa [chords_contract])
  case vi =>
    intro d v m hd hv hm hw
    have hval : ∀ t ∈ ArrowRel.viTerms d v m, t.2.Valid := by
      intro t ht
      unfold ArrowRel.viTerms at ht
      obtain ⟨l, -, rfl⟩ := List.mem_map.1 ht
      exact ArrowFlow.valid_insertAt_rmF hd hw hm (hd.exists_strand_leg hv l)
    have hsk : (d.bindMarks fun e => if e = m then [] else [e]).HasSkeleton := by
      unfold HasSkeleton
      rw [strandEnds_bindMarks]
      exact hd.1
    have e : (ArrowRel.viTerms d v m).map (fun t => (t.1, contract i j t.2)) =
        ArrowRel.viTerms (contract i j d) v m := by
      unfold ArrowRel.viTerms
      rw [List.map_map]
      refine List.map_congr_left fun l _ => ?_
      simp only [Function.comp_apply]
      rw [isOut_contract hd.1 i j (hleg v l) (mem_skeletonEnds_leg hv l),
        contract_insertAt hsk i j (hleg v l) m, contract_bindMarks]
    rw [ArrowFlow.opLin_formalSum K _ hval, e]
    exact formalSum_viTerms_mem_span K o (hd.contract i j) (by rwa [vertices_contract])
      ((mem_marks_contract i j d m).2 hm) hw
  case cp =>
    intro d k a hd hk ha
    have hval : (ArrowRel.cpTerm d k a).Valid :=
      ArrowFlow.valid_insertAt_rmF hd (under_ne_wen a) (ArrowFlow.under_mem_marks hd ha)
        (hd.exists_strand_cap hk)
    have hsk : (d.bindMarks fun e => if e = Mark.under a then [] else [e]).HasSkeleton := by
      unfold HasSkeleton
      rw [strandEnds_bindMarks]
      exact hd.1
    have e : contract i j (ArrowRel.cpTerm d k a) = ArrowRel.cpTerm (contract i j d) k a := by
      unfold ArrowRel.cpTerm
      rw [contract_insertAt hsk i j (hcap k) _, contract_bindMarks]
    rw [ArrowFlow.opLin_single_of_valid K _ hval, e]
    exact single_cpTerm_mem_span K o (hd.contract i j) (by rwa [caps_contract])
      (by rwa [chords_contract])
  case frHead =>
    intro ho' d c hd hc hd'
    subst ho'
    rw [map_sub, ArrowFlow.opLin_single_of_valid K _ hd, ArrowFlow.opLin_single_of_valid K _ hd']
    by_cases hb : Before Mark.wen (Mark.under c) d
    · rw [contract_mapWords hd.1 i j _ fun x hx y hy hxy =>
        hd.swapAdj_wen_append (under_ne_wen c) hb hx hy hxy]
      exact single_sub_single_swapAdj_under_mem_span K (hd.contract i j)
        (by rwa [chords_contract])
    · have e : d.mapWords (swapAdj Mark.wen (Mark.under c)) = d :=
        mapWords_eq_self fun w hw => by
          rcases OneArrow.swapAdj_cases Mark.wen (Mark.under c) w with ⟨-, e⟩ | ⟨p, t, hw', -⟩
          · exact e
          · exact absurd ⟨w, hw, p, t, by rw [hw']; simp⟩ hb
      rw [e, sub_self]
      exact Submodule.zero_mem _
  case w2 =>
    intro ho' d hd hd'
    subst ho'
    rw [map_sub, ArrowFlow.opLin_single_of_valid K _ hd, ArrowFlow.opLin_single_of_valid K _ hd']
    refine single_sub_single_mem_span_of_cancelWens_eq K (hd.contract i j) (hd'.contract i j) ?_
    have h := edit_contract_edit (E := fun s : Strand => (s.1, dropWens s.2.1, s.2.2)) dropWens
      (G := fun s : Strand => (s.1, Mark.cancelWens s.2.1, s.2.2))
      (G' := fun s : Strand => (s.1, Mark.cancelWens s.2.1, s.2.2))
      (γ := Mark.cancelWens) (γ' := Mark.cancelWens) hd.1 i j (fun s => ⟨rfl, rfl⟩)
      (fun s _ => by simp only [Mark.cancelWens_dropWens])
      (fun x _ y _ _ a b _ _ => by
        simp only [Mark.cancelWens_dropWens_append, Mark.cancelWens_append_dropWens])
      (fun x _ a b _ _ => Mark.cancelWens_dropWens _)
      (fun w _ => Mark.cancelWens_dropWens w)
      (fun s _ => by simp only [Mark.cancelWens_dropWens])
    exact h.symm
  case cw =>
    intro ho' d k hd hk hn hd'
    subst ho'
    have e : contract i j (dropAt (End.cap k) d) = dropAt (End.cap k) (contract i j d) :=
      contract_dropAt hd.1 i j (hcap k) (hn.ne_nil hd.1)
    rw [map_sub, ArrowFlow.opLin_single_of_valid K _ hd, ArrowFlow.opLin_single_of_valid K _ hd',
      e]
    refine single_sub_single_dropAt_cap_mem_span K (hd.contract i j) (by rwa [caps_contract])
      (hn.contract hd.1 i j (hcap k)) ?_
    rw [← e]
    exact hd'.contract i j
  case tv =>
    intro ho' d v hd hv h0 h1 h2 hd'
    subst ho'
    have s1 : (dropAt (End.leg v 0) d).HasSkeleton := HasSkeleton.dropAt hd.1 _
    have s2 : (dropAt (End.leg v 1) (dropAt (End.leg v 0) d)).HasSkeleton := s1.dropAt _
    have e0 : contract i j (dropAt (End.leg v 0) d) = dropAt (End.leg v 0) (contract i j d) :=
      contract_dropAt hd.1 i j (hleg v 0) (h0.ne_nil hd.1)
    have e1 : contract i j (dropAt (End.leg v 1) (dropAt (End.leg v 0) d)) =
        dropAt (End.leg v 1) (dropAt (End.leg v 0) (contract i j d)) := by
      rw [contract_dropAt s1 i j (hleg v 1) (h1.ne_nil s1), e0]
    have e2 : contract i j
        (dropAt (End.leg v 2) (dropAt (End.leg v 1) (dropAt (End.leg v 0) d))) =
        dropAt (End.leg v 2) (dropAt (End.leg v 1) (dropAt (End.leg v 0) (contract i j d))) := by
      rw [contract_dropAt s2 i j (hleg v 2) (h2.ne_nil s2), e1]
    have e : contract i j
        ((dropAt (End.leg v 2) (dropAt (End.leg v 1) (dropAt (End.leg v 0) d))).setVertices
          (d.vertices.modify v not)) =
        (dropAt (End.leg v 2) (dropAt (End.leg v 1)
          (dropAt (End.leg v 0) (contract i j d)))).setVertices
            ((contract i j d).vertices.modify v not) := by
      rw [contract_setVertices, e2, vertices_contract]
    rw [map_sub, ArrowFlow.opLin_single_of_valid K _ hd, ArrowFlow.opLin_single_of_valid K _ hd',
      e]
    refine single_sub_single_dropAt_legs_mem_span K (hd.contract i j)
      (by rwa [vertices_contract]) (h0.contract hd.1 i j (hleg v 0)) ?_ ?_ ?_
    · rw [← e0]
      exact h1.contract s1 i j (hleg v 1)
    · rw [← e1]
      exact h2.contract s2 i j (hleg v 2)
    · rw [← e]
      exact hd'.contract i j
  case frTail =>
    intro ho' d c hd hc hb
    subst ho'
    rw [map_add, ArrowFlow.opLin_single_of_valid K _ hd,
      ArrowFlow.opLin_single_of_valid K _ (ArrowFlow.valid_mapWords_swapAdj hd _ _),
      contract_mapWords hd.1 i j _ fun x hx y hy hxy =>
        hd.swapAdj_wen_append (over_ne_wen c) hb hx hy hxy]
    exact single_add_single_swapAdj_over_mem_span K (hd.contract i j)
      (by rwa [chords_contract]) (hb.contract hd.1 i j)

/-- Gluing the last tangle ends in pairs sends the span of the relations of arrow diagrams into
itself. -/
theorem opLin_contractLast_mem_span_arrowRel (n m : ℕ) {x : Diagram Unit →₀ K}
    (hx : x ∈ Submodule.span K (ArrowRel K o)) :
    ArrowFlow.opLin K (contractLast n m) x ∈ Submodule.span K (ArrowRel K o) := by
  induction m generalizing x with
  | zero =>
    have e : ArrowFlow.opLin K (contractLast n 0) x = x :=
      ArrowFlow.opLin_eq_self K fun d hd =>
        ⟨ArrowFlow.mem_validSpan.1
          (Submodule.span_le.2 (ArrowFlow.rel_subset_validSpan K o) hx) d hd, rfl⟩
    rwa [e]
  | succ m ih =>
    have e : (contractLast n (m + 1) : Diagram Unit → Diagram Unit) =
        contractLast n m ∘ contract (n + m) (n + 2 * m + 1) := rfl
    rw [e, ArrowFlow.opLin_comp fun d hd => hd.contract _ _]
    exact ih (map_mem_span_arrowRel K o
      (fun r hr => opLin_contract_mem_span_arrowRel K o _ _ hr) hx)

/-- The action of a wiring diagram sends every relation of arrow diagrams into the span of the
relations. -/
theorem rewireLin_mem_span_arrowRel {ins : List (List Bool)} {out : List Bool}
    (W : WiringDiagram ins out) {r : Diagram Unit →₀ K} (hr : r ∈ ArrowRel K o) :
    rewireLin K W r ∈ Submodule.span K (ArrowRel K o) := by
  obtain ⟨d₀, -, hp⟩ := exists_parityEq_of_mem_arrowRel K o hr
  have hv : ∀ d ∈ r.support, d.Valid :=
    ArrowFlow.mem_validSpan.1 (ArrowFlow.rel_subset_validSpan K o hr)
  rw [ArrowFlow.rewireLin_eq]
  by_cases hb : d₀.boundary = ins.flatten
  · have e : ArrowFlow.opLin K (Diagram.rewire W) r =
        ArrowFlow.opLin K
          (contractLast out.length ins.flatten.length ∘ Diagram.juxt (ofWiring W)) r :=
      ArrowFlow.opLin_congr K fun d hd _ => by
        unfold Diagram.rewire
        rw [if_pos ((hp d hd).boundary_eq.symm.trans hb)]
        rfl
    have hj : ArrowFlow.opLin K (Diagram.juxt (ofWiring W)) =
        juxtLin K (Finsupp.single (ofWiring W) 1) := by
      rw [ArrowFlow.juxtLin_single]
      unfold ArrowFlow.opLin
      congr 1
      funext b
      by_cases hbv : b.Valid
      · rw [if_pos hbv, if_pos ⟨valid_ofWiring W, hbv⟩]
      · rw [if_neg hbv, if_neg fun h => hbv h.2]
    rw [e, ArrowFlow.opLin_comp fun d hd => (valid_ofWiring W).juxt hd, LinearMap.comp_apply,
      hj]
    exact opLin_contractLast_mem_span_arrowRel K o _ _
      (juxtLin_single_mem_span_arrowRel K o _ (Submodule.subset_span hr))
  · have e : ArrowFlow.opLin K (Diagram.rewire W) r = r :=
      ArrowFlow.opLin_eq_self K fun d hd => ⟨hv d hd, by
        unfold Diagram.rewire
        rw [if_neg fun h => hb ((hp d hd).boundary_eq.trans h)]⟩
    rw [e]
    exact Submodule.subset_span hr

end ArrowSpace

end WFoamB
