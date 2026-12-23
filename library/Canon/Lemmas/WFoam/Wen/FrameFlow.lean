import Canon.Lemmas.WFoam.Wen.Flow
import Canon.Lemmas.WFoam.Eval.SwitchValue

/-!
# Moving the wens of a frame

When the wens of a frame move along its edges, keeping their parity on every word, a series
inserted in the frame changes by the sign `-1` for every tail on a slot that is passed by an odd
number of them. Wens at the three legs of a vertex or at a cap, next to the end, are removed by
TV and CW without a sign.

## Main definitions

* `WFoamB.Diagram.flowSigns`.

## Main results

* `WFoamB.ArrowSpace.fillSeries_eq_of_filter_eq`, `WFoamB.ArrowSpace.fillSeries_twist`.
-/

namespace WFoamB

open Diagram

/-- The slots before which the numbers of wens in two frames differ in parity. -/
def Diagram.flowSigns {n : ℕ} (F F' : Diagram Unit) (i : Fin n) : Bool :=
  decide (wensBefore i.1 F.marks % 2 = 1) != decide (wensBefore i.1 F'.marks % 2 = 1)

namespace StrandDiagram

variable {n : ℕ}

/-- Inserting strands keeps the wens of every word, and the other marks follow their slots. -/
theorem wens_flatMap_slots (D : StrandDiagram n) : ∀ w : List Mark,
    wenCount (w.flatMap (slots D)) = wenCount w ∧
      (w.flatMap (slots D)).filter (fun x => x ≠ Mark.wen) =
        (w.filter fun x => x ≠ Mark.wen).flatMap (slots D)
  | [] => ⟨rfl, rfl⟩
  | x :: w => by
    obtain ⟨h1, h2⟩ := wens_flatMap_slots D w
    rcases ArrowFlow.mark_cases x with ⟨i, rfl⟩ | ⟨i, rfl⟩ | rfl
    · have hne : ∀ y ∈ slots D (Mark.over i), y ≠ Mark.wen := by
        intro y hy
        change y ∈ (if h : i < n then _ else []) at hy
        split_ifs at hy
        · obtain ⟨a, -, rfl⟩ := List.mem_map.1 hy
          exact endMark_ne_wen a
        · simp at hy
      have h0 : wenCount (slots D (Mark.over i)) = 0 :=
        List.count_eq_zero.2 fun h => hne _ h rfl
      refine ⟨?_, ?_⟩
      · rw [List.flatMap_cons, show wenCount (Mark.over i :: w) = wenCount w from
          List.count_cons_of_ne (over_ne_wen i)]
        unfold wenCount at h0 h1 ⊢
        rw [List.count_append, h0, h1, Nat.zero_add]
      · rw [List.flatMap_cons, List.filter_append, h2,
          List.filter_cons_of_pos (by simp [over_ne_wen]), List.flatMap_cons,
          List.filter_eq_self.2 fun y hy => decide_eq_true (hne y hy)]
    · refine ⟨?_, ?_⟩
      · rw [List.flatMap_cons, show slots D (Mark.under i) = [] from rfl, List.nil_append, h1,
          show wenCount (Mark.under i :: w) = wenCount w from
            List.count_cons_of_ne (under_ne_wen i)]
      · rw [List.flatMap_cons, show slots D (Mark.under i) = [] from rfl, List.nil_append, h2,
          List.filter_cons_of_pos (by simp [under_ne_wen]), List.flatMap_cons,
          show slots D (Mark.under i) = [] from rfl, List.nil_append]
    · refine ⟨?_, ?_⟩
      · rw [List.flatMap_cons, show slots D Mark.wen = [Mark.wen] from rfl]
        simp only [wenCount, List.cons_append, List.nil_append, List.count_cons_self] at h1 ⊢
        omega
      · rw [List.flatMap_cons, show slots D Mark.wen = [Mark.wen] from rfl,
          List.filter_cons_of_neg (by simp), List.cons_append, List.nil_append,
          List.filter_cons_of_neg (by simp), h2]

/-- The wens before a tail in a filled frame are the wens before its slot. -/
theorem wensBefore_flatMap_slots (D : StrandDiagram n) {a : ℕ} {i : Fin n}
    (hi : Sum.inl a ∈ D.1 i) : ∀ l : List Mark,
      (∀ x ∈ l, x = Mark.wen ∨ ∃ j : Fin n, x = Mark.over j.1) →
        wensBefore a (l.flatMap (slots D)) = wensBefore i.1 l
  | [], _ => rfl
  | x :: l, h => by
    have ih := wensBefore_flatMap_slots D hi l fun y hy => h y (List.mem_cons_of_mem _ hy)
    rw [List.flatMap_cons, wensBefore_append, wensBefore_cons, ih]
    rcases h x List.mem_cons_self with rfl | ⟨j, rfl⟩
    · rw [show slots D Mark.wen = [Mark.wen] from rfl]
      simp [wenCount, Ne.symm (over_ne_wen i.1), over_ne_wen]
    · have hs : slots D (Mark.over j.1) = (D.1 j).map endMark := by
        change (if h : j.1 < n then _ else []) = _
        rw [dif_pos j.2]
      have hw : Mark.wen ∉ (D.1 j).map endMark := fun hm => by
        obtain ⟨y, -, hy⟩ := List.mem_map.1 hm
        exact endMark_ne_wen y hy
      have hmem : Mark.over a ∈ (D.1 j).map endMark ↔ j = i := by
        refine ⟨fun hm => ?_, fun e => e ▸ List.mem_map.2 ⟨_, hi, rfl⟩⟩
        obtain ⟨y, hy, hya⟩ := List.mem_map.1 hm
        obtain rfl : y = Sum.inl a := endMark_injective hya
        exact eq_of_mem_of_mem D hy hi
      simp only [hs, hmem, over_inj, Fin.val_inj, over_ne_wen, if_false]
      rw [wensBefore_of_wenFree a hw, show wenCount ((D.1 j).map endMark) = 0 from
        List.count_eq_zero.2 hw]

/-- The tails on some strands, counted over the arrows. -/
theorem countP_eq_tailsOn (D : StrandDiagram n) (S : Fin n → Bool) (q : ℕ → Bool)
    (hq : ∀ a i, Sum.inl a ∈ D.1 i → q a = S i) :
    (List.range D.degree).countP q = D.tailsOn S := by
  have hp : ((((List.finRange n).filter S).flatMap D.1).filter Sum.isLeft).Perm
      (((List.range D.degree).filter q).map Sum.inl) := by
    have hnd : (((List.finRange n).filter S).flatMap D.1).Nodup := by
      have h := ArrowWord.IsValid.nodup D.2
      exact (List.Sublist.flatMap List.filter_sublist D.1).nodup h
    refine (List.perm_ext_iff_of_nodup (hnd.filter _)
      ((List.nodup_range.filter _).map Sum.inl_injective)).2 fun z => ?_
    simp only [List.mem_filter, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map,
      List.mem_range]
    constructor
    · rintro ⟨⟨i, hS, hz⟩, hl⟩
      obtain ⟨a, rfl⟩ := Sum.isLeft_iff.1 hl
      exact ⟨a, ⟨(ArrowWord.IsValid.mem_ends D.2 (Sum.inl a)).1
        (List.mem_flatMap.2 ⟨i, List.mem_finRange i, hz⟩), (hq a i hz).trans hS⟩, rfl⟩
    · rintro ⟨a, ⟨ha, hqa⟩, rfl⟩
      obtain ⟨i, hi⟩ := ArrowAlgebra.exists_strand (D := D) (x := Sum.inl a) ha
      exact ⟨⟨i, (hq a i hi).symm.trans hqa, hi⟩, rfl⟩
  unfold tailsOn
  rw [List.countP_eq_length_filter (l := ((List.finRange n).filter S).flatMap D.1),
    hp.length_eq, List.length_map, List.countP_eq_length_filter]

/-- Putting wens next to ends commutes with inserting strands. -/
theorem fillIn_twist (D : StrandDiagram n) (p : End → Bool) (F : Diagram Unit) :
    D.fillIn (twist p F) = twist p (D.fillIn F) := by
  unfold fillIn twist twistEnds Diagram.reword setVertices setStrands
  simp only [strands_mk, loops_mk, ends_mk, vertices_mk, caps_mk, chords_mk, List.map_map]
  refine congrArg (fun u => Diagram.mk _ _ _ u _ _) (List.map_congr_left fun s _ => ?_)
  simp only [Function.comp_apply, List.flatMap_append]
  cases p s.1 <;> cases p s.2.2 <;> rfl

end StrandDiagram

namespace ArrowSpace

open ArrowAlgebra StrandDiagram

variable (K : Type*) [Field K] {n : ℕ}

/-- **Moving the wens of a frame** is the sign of the tails on the slots that they pass. -/
theorem fillSeries_eq_of_filter_eq {F F' : Diagram Unit} (hF : F.IsFrame n) (hF' : F'.IsFrame n)
    (hf : F.mapWords (fun w => w.filter fun x => x ≠ Mark.wen) =
      F'.mapWords fun w => w.filter fun x => x ≠ Mark.wen)
    (hp : F.wordParities = F'.wordParities) (X : Series K n) :
    fillSeries K false F X = fillSeries K false F' (tailSignSeries K (flowSigns F F') X) := by
  funext d
  simp only [fillSeries, component_tailSignSeries]
  generalize GradedCompletion.component (degreePart K n) d X = x
  induction x using ArrowAlgebra.induction_of with
  | h0 => simp
  | hadd a b ha hb => simp only [map_add, ha, hb]
  | hof c D =>
    simp only [map_smul, tailSign_of, fill_of K false hF, fill_of K false hF']
    congr 1
    have hflt : ∀ G : Diagram Unit,
        (D.fillIn G).mapWords (fun w => w.filter fun x => x ≠ Mark.wen) =
          D.fillIn (G.mapWords fun w => w.filter fun x => x ≠ Mark.wen) := fun G => by
      unfold fillIn Diagram.mapWords Diagram.reword setStrands setLoops
      simp only [strands_mk, loops_mk, ends_mk, vertices_mk, caps_mk, chords_mk, List.map_map]
      refine congrArg₂ (fun u v => Diagram.mk _ _ _ u v _) ?_ ?_
      · exact List.map_congr_left fun s _ => congrArg (fun u => (s.1, u, s.2.2))
          (wens_flatMap_slots D _).2
      · exact List.map_congr_left fun w _ => (wens_flatMap_slots D _).2
    have hpar : ∀ G : Diagram Unit, (D.fillIn G).wordParities = G.wordParities := fun G => by
      unfold Diagram.wordParities fillIn
      rw [words_reword, List.map_map]
      exact List.map_congr_left fun w _ => congrArg (· % 2) (wens_flatMap_slots D w).1
    rw [of_eq_smul_of_filter_eq K (valid_fillIn hF D) (valid_fillIn hF' D)
      (by rw [hflt, hflt, hf]) (by rw [hpar, hpar, hp]), chords_fillIn,
      countP_eq_tailsOn D (flowSigns F F') _ fun a i hi => ?_]
    have hm : ∀ {G : Diagram Unit}, G.IsFrame n →
        wensBefore a (D.fillIn G).marks = wensBefore i.1 G.marks := fun {G} hG => by
      unfold fillIn
      rw [marks_reword']
      refine wensBefore_flatMap_slots D hi _ fun x hx => ?_
      by_cases hw : x = Mark.wen
      · exact Or.inl hw
      · exact Or.inr (hG.eq_over hx hw)
    rw [hm hF, hm hF']
    rfl

/-- A diagram twisted at some vertices and caps has the class of the diagram. -/
theorem of_twist_potOf {E : Diagram Unit} (hE : E.Valid) {V C : List ℕ} (hV : V.Nodup)
    (hV' : ∀ v ∈ V, v < E.vertices.length) (hC : C.Nodup) (hC' : ∀ k ∈ C, k < E.caps) :
    of K false (twist (potOf false V C) E) = of K false E := by
  have h := reflTransGen_twist_potOf (d := E.mapChords fun _ => true) (valid_mapChords_bool hE)
    false C hC hC' V hV hV'
  rw [twist_potOf_false] at h
  have h1 := signedArrows_eq_of_eqvGen K (Relation.EqvGen.reflTransGen_le_eqvGen _ _ _ h)
  rw [show twist (potOf false V C) (E.mapChords fun _ => true) =
    (twist (potOf false V C) E).mapChords fun _ => true from rfl, signedArrows_mapChords,
    signedArrows_mapChords] at h1
  exact h1

/-- A frame twisted at some vertices and caps, the wens next to the ends, receives as the
frame. -/
theorem fillSeries_twist {F : Diagram Unit} {V C : List ℕ}
    (hF' : (twist (potOf false V C) F).IsFrame n) (hF : F.IsFrame n) (hV : V.Nodup)
    (hV' : ∀ v ∈ V, v < F.vertices.length) (hC : C.Nodup) (hC' : ∀ k ∈ C, k < F.caps)
    (X : Series K n) :
    fillSeries K false (twist (potOf false V C) F) X = fillSeries K false F X := by
  funext d
  unfold fillSeries
  generalize GradedCompletion.component (degreePart K n) d X = x
  induction x using ArrowAlgebra.induction_of with
  | h0 => simp
  | hadd a b ha hb => simp only [map_add, ha, hb]
  | hof c D =>
    simp only [map_smul, fill_of K false hF, fill_of K false hF', fillIn_twist]
    rw [of_twist_potOf K (valid_fillIn hF D) hV (by exact hV') hC (by exact hC')]

end ArrowSpace

end WFoamB
