import Canon.Lemmas.WFoam.Eval.CableSeries
import Canon.Lemmas.WFoam.Eval.Series

/-!
# Sliding a slot across a vertex

By VI an arrow end that is the mark next to a vertex on its stem is the sum of the two ends next
to the vertex on its other legs, each with the sign `-1` when this leg and the stem both point
away from the vertex or both towards it. So a slot next to a vertex on the stem can be replaced
by two slots next to it on the other legs: the inserted diagram is cabled to two copies of the
strand, each switched when its leg runs like the stem, seen from the vertex.

## Main definitions

* `WFoamB.Diagram.insertWord`: a word put on an edge nearest to one of its ends.

## Main results

* `WFoamB.ArrowSpace.of_insertWord_stem`: VI for a word of arrow ends.
* `WFoamB.ArrowSpace.fill_vertexSlide`, `fillSeries_vertexSlide`: the slide of a slot.
-/

namespace WFoamB

open Diagram

/-- The word read away from the vertex, in the direction of an edge that starts there exactly
when `a` holds. -/
def dirWord (a : Bool) (u : List Mark) : List Mark :=
  if a then u else u.reverse

theorem dirWord_not (a : Bool) (u : List Mark) : dirWord (!a) u = dirWord a u.reverse := by
  cases a <;> simp [dirWord]

theorem dirWord_dirWord (a : Bool) (u : List Mark) : dirWord a (dirWord a u) = u := by
  cases a <;> simp [dirWord]

theorem mem_dirWord {a : Bool} {u : List Mark} {x : Mark} : x ∈ dirWord a u ↔ x ∈ u := by
  cases a <;> simp [dirWord]

theorem dirWord_perm (a : Bool) (u : List Mark) : (dirWord a u).Perm u := by
  cases a
  · exact List.reverse_perm u
  · exact List.Perm.refl u

namespace Diagram

variable {σ τ : Type}

/-- Put the word `u` on the edge that starts or stops at the end `ε`, nearest to `ε`, to be
read in the direction of the edge. -/
def insertWord (ε : End) (u : List Mark) (d : Diagram σ) : Diagram σ :=
  d.setStrands (d.strands.map fun s =>
    if s.1 = ε then (s.1, u ++ s.2.1, s.2.2)
    else if s.2.2 = ε then (s.1, s.2.1 ++ u, s.2.2) else s)

/-- All edges at the end `ε` start there exactly when `a` holds. -/
def StartsAt (d : Diagram σ) (ε : End) (a : Bool) : Prop :=
  ∀ s ∈ d.strands, (s.1 = ε → a = true) ∧ (s.2.2 = ε → a = false)

variable {d : Diagram σ} {ε ε' : End} {a : Bool}

theorem insertWord_singleton (ε : End) (x : Mark) (d : Diagram σ) :
    insertWord ε [x] d = insertAt ε x d := rfl

theorem insertWord_nil (ε : End) (d : Diagram σ) : insertWord ε [] d = d := by
  unfold insertWord
  conv_rhs => rw [← mk_eta d]
  unfold setStrands
  congr 1
  refine (List.map_congr_left fun s _ => ?_).trans (List.map_id _)
  split_ifs <;> simp

theorem strandEnds_insertWord (ε : End) (u : List Mark) (d : Diagram σ) :
    (insertWord ε u d).strandEnds = d.strandEnds := by
  unfold strandEnds insertWord setStrands
  rw [strands_mk, List.flatMap_map]
  exact List.flatMap_congr fun s _ => by split_ifs <;> rfl

theorem hasSkeleton_insertWord (ε : End) (u : List Mark) (d : Diagram σ) :
    (insertWord ε u d).HasSkeleton ↔ d.HasSkeleton := by
  unfold HasSkeleton
  rw [strandEnds_insertWord]
  rfl

theorem StartsAt.insertWord (h : StartsAt d ε a) (ε' : End) (u : List Mark) :
    StartsAt (d.insertWord ε' u) ε a := by
  intro s hs
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hs
  split_ifs <;> exact h t ht

theorem StartsAt.isOut_eq (h : StartsAt d ε a) (hε : ε ∈ d.strandEnds) : d.isOut ε = !a := by
  obtain ⟨s, hs, hse⟩ := List.mem_flatMap.1 hε
  rw [List.mem_cons, List.mem_singleton] at hse
  rcases hse with rfl | rfl
  · have ha := (h s hs).1 rfl
    subst ha
    refine Bool.eq_false_iff.2 fun ho => ?_
    obtain ⟨t, ht, e⟩ := List.mem_map.1 (isOut_iff.1 ho)
    exact absurd ((h t ht).2 e) (by simp)
  · rw [(h s hs).2 rfl, isOut_iff.2 (List.mem_map.2 ⟨s, hs, rfl⟩)]
    rfl

/-- In a diagram with its skeleton the edge at an end starts there when some edge does. -/
theorem HasSkeleton.startsAt (hd : d.HasSkeleton) (ε : End) :
    StartsAt d ε (d.strandFrom ε).isSome := by
  intro s hs
  refine ⟨fun h => strandFrom_isSome_iff.2 (List.mem_map.2 ⟨s, hs, h⟩), fun h => ?_⟩
  rw [Bool.eq_false_iff]
  intro hf
  have h1 := List.count_pos_iff.2 (strandFrom_isSome_iff.1 hf)
  have h2 : 0 < d.stops.count ε := List.count_pos_iff.2 (List.mem_map.2 ⟨s, hs, h⟩)
  have h3 := List.nodup_iff_count_le_one.1 hd.nodup_strandEnds ε
  rw [count_strandEnds] at h3
  omega

theorem insertWord_comm (h : ε ≠ ε') (u u' : List Mark) (d : Diagram σ) :
    insertWord ε u (insertWord ε' u' d) = insertWord ε' u' (insertWord ε u d) := by
  unfold insertWord setStrands
  simp only [strands_mk, ends_mk, vertices_mk, caps_mk, loops_mk, chords_mk, List.map_map]
  congr 1
  refine List.map_congr_left fun s _ => ?_
  simp only [Function.comp_apply]
  by_cases h1 : s.1 = ε <;> by_cases h2 : s.1 = ε' <;> by_cases h3 : s.2.2 = ε <;>
    by_cases h4 : s.2.2 = ε' <;> simp_all [List.append_assoc]

theorem insertWord_insertWord (h : StartsAt d ε a) (u u' : List Mark) :
    insertWord ε (dirWord a u') (insertWord ε (dirWord a u) d) =
      insertWord ε (dirWord a (u' ++ u)) d := by
  unfold insertWord setStrands
  simp only [strands_mk, ends_mk, vertices_mk, caps_mk, loops_mk, chords_mk, List.map_map]
  congr 1
  refine List.map_congr_left fun s hs => ?_
  simp only [Function.comp_apply]
  by_cases h1 : s.1 = ε
  · obtain rfl := (h s hs).1 h1
    simp [h1, dirWord, List.append_assoc]
  · by_cases h2 : s.2.2 = ε
    · obtain rfl := (h s hs).2 h2
      simp [h1, h2, dirWord, List.append_assoc]
    · simp [h1, h2]

theorem marks_insertWord_perm (hd : d.strandEnds.Nodup) (hε : ε ∈ d.strandEnds) (u : List Mark) :
    (insertWord ε u d).marks.Perm (u ++ d.marks) := by
  have key : ∀ L : List Strand, (endsOf L).Nodup →
      (ε ∉ endsOf L → (L.map fun s =>
        if s.1 = ε then (s.1, u ++ s.2.1, s.2.2)
        else if s.2.2 = ε then (s.1, s.2.1 ++ u, s.2.2) else s) = L) ∧
      (ε ∈ endsOf L → (marksOf (L.map fun s =>
        if s.1 = ε then (s.1, u ++ s.2.1, s.2.2)
        else if s.2.2 = ε then (s.1, s.2.1 ++ u, s.2.2) else s) d.loops).Perm
          (u ++ marksOf L d.loops)) := by
    intro L hL
    induction L with
    | nil => exact ⟨fun _ => rfl, fun h => absurd h List.not_mem_nil⟩
    | cons s L ih =>
      rw [endsOf_cons, List.nodup_cons, List.nodup_cons, List.mem_cons, not_or] at hL
      obtain ⟨ih₁, ih₂⟩ := ih hL.2.2
      refine ⟨fun h => ?_, fun h => ?_⟩
      · simp only [endsOf_cons, List.mem_cons, not_or] at h
        rw [List.map_cons, ih₁ h.2.2, if_neg (Ne.symm h.1), if_neg (Ne.symm h.2.1)]
      · rw [List.map_cons, marksOf_cons, marksOf_cons]
        by_cases h1 : s.1 = ε
        · rw [if_pos h1, ih₁ (h1 ▸ hL.1.2), List.append_assoc]
        · by_cases h2 : s.2.2 = ε
          · rw [if_neg h1, if_pos h2, ih₁ (h2 ▸ hL.2.1), List.append_assoc]
            refine (List.perm_append_comm_assoc _ _ _).trans ?_
            rfl
          · rw [if_neg h1, if_neg h2]
            simp only [endsOf_cons, List.mem_cons, Ne.symm h1, Ne.symm h2, false_or] at h
            exact ((ih₂ h).append_left _).trans (List.perm_append_comm_assoc _ _ _)
  exact (key d.strands hd).2 hε

theorem insertWord_bindMarks (ε : End) (u : List Mark) (g : Mark → List Mark) (d : Diagram σ) :
    (insertWord ε u d).bindMarks g = insertWord ε (u.flatMap g) (d.bindMarks g) := by
  unfold insertWord bindMarks setStrands setLoops
  simp only [strands_mk, ends_mk, vertices_mk, caps_mk, loops_mk, chords_mk, List.map_map]
  congr 1
  refine List.map_congr_left fun s _ => ?_
  simp only [Function.comp_apply]
  split_ifs <;> simp [List.flatMap_append]

theorem bindMarks_of_forall {g : Mark → List Mark} (h : ∀ x ∈ d.marks, g x = [x]) :
    d.bindMarks g = d := by
  have hw : ∀ w ∈ d.words, w.flatMap g = w := fun w hw => by
    conv_rhs => rw [← List.flatMap_singleton' w]
    exact List.flatMap_congr fun x hx => h x (mem_marks_of_mem_words hw hx)
  unfold bindMarks setStrands setLoops
  simp only [strands_mk, ends_mk, vertices_mk, caps_mk, chords_mk]
  conv_rhs => rw [← mk_eta d]
  congr 1
  · refine (List.map_congr_left fun s hs => ?_).trans (List.map_id _)
    rw [hw _ (List.mem_append_left _ (List.mem_map.2 ⟨s, hs, rfl⟩))]
    rfl
  · exact (List.map_congr_left fun w hw' => hw _ (List.mem_append_right _ hw')).trans
      (List.map_id _)

theorem insertWord_reword (ε : End) (u : List Mark) (φ : Mark → List Mark) (cs : List τ)
    (d : Diagram σ) :
    (insertWord ε u d).reword (fun w => w.flatMap φ) cs =
      insertWord ε (u.flatMap φ) (d.reword (fun w => w.flatMap φ) cs) := by
  unfold insertWord setStrands Diagram.reword
  simp only [strands_mk, ends_mk, vertices_mk, caps_mk, loops_mk, chords_mk, List.map_map]
  congr 1
  refine List.map_congr_left fun s _ => ?_
  simp only [Function.comp_apply]
  split_ifs <;> simp [List.flatMap_append]

theorem mem_strandEnds_leg (hd : d.HasSkeleton) {v : ℕ} (hv : v < d.vertices.length) (l : Leg) :
    End.leg v l ∈ d.strandEnds := by
  refine hd.mem_iff.2 (List.mem_append_left _ (List.mem_append_right _ ?_))
  refine List.mem_flatMap.2 ⟨v, List.mem_range.2 hv, ?_⟩
  fin_cases l <;> simp

theorem slotWord_over {n : ℕ} (w : Fin n → List Mark) (i : Fin n) :
    slotWord w (Mark.over i.1) = w i :=
  dif_pos i.2

theorem over_injective {i j : ℕ} (h : (Mark.over i : Mark) = Mark.over j) : i = j := by
  injection h with h
  injection h

end Diagram

namespace ArrowSpace

variable (K : Type*) [Field K] (o : Bool)

/-- The sign of an end moved from the stem to a leg. -/
def slideSign (a₀ a : Bool) : K := if a = a₀ then -1 else 1

/-- **VI for a word of arrow ends.** The word `w`, read away from the vertex on the stem, is
the sum over the sets `T` of its ends of the diagrams with `T` on the inner and the rest on
the outer leg, each read towards the vertex in the same order. -/
theorem of_insertWord_stem {v : ℕ} {a : Fin 3 → Bool} :
    ∀ (w : List Mark) {d : Diagram Unit}, v < d.vertices.length →
      (∀ l, StartsAt d (End.leg v l) (a l)) → (∀ x ∈ w, x ≠ Mark.wen) →
      (insertWord (End.leg v 0) (dirWord (a 0) w) d).Valid →
      of K o (insertWord (End.leg v 0) (dirWord (a 0) w) d) =
        ∑ T ∈ w.toFinset.powerset,
          (slideSign K (a 0) (a 1) ^ (w.filter fun x => x ∈ T).length *
            slideSign K (a 0) (a 2) ^ (w.filter fun x => x ∉ T).length) •
          of K o (insertWord (End.leg v 2) (dirWord (!a 2) (w.filter fun x => x ∉ T))
            (insertWord (End.leg v 1) (dirWord (!a 1) (w.filter fun x => x ∈ T)) d))
  | [], d, _, _, _, _ => by simp [dirWord, insertWord_nil]
  | x :: t, d, hv, hS, hw, hval => by
    classical
    have hsk : d.HasSkeleton := (hasSkeleton_insertWord _ _ _).1 hval.1
    have hl : ∀ l, End.leg v l ∈ d.strandEnds := mem_strandEnds_leg hsk hv
    have hp := marks_insertWord_perm hsk.nodup_strandEnds (hl 0) (dirWord (a 0) (x :: t))
    have hwx : x ≠ Mark.wen := hw x List.mem_cons_self
    have hn : ((x :: t ++ d.marks).filter fun z => z ≠ Mark.wen).Nodup :=
      ((hp.trans ((dirWord_perm _ _).append_right _)).filter _).nodup_iff.1
        (hval.2.nodup_iff.2 (nodup_flatMap_passages List.nodup_range))
    rw [List.cons_append, List.filter_cons_of_pos (by simpa using hwx), List.nodup_cons,
      List.filter_append, List.mem_append] at hn
    have hxt : x ∉ t := fun h => hn.1 (Or.inl (List.mem_filter.2 ⟨h, by simpa using hwx⟩))
    have hxd : x ∉ d.marks := fun h => hn.1 (Or.inr (List.mem_filter.2 ⟨h, by simpa using hwx⟩))
    -- the relation
    have hrm : (insertWord (End.leg v 0) (dirWord (a 0) (x :: t)) d).bindMarks
        (fun e => if e = x then [] else [e]) = insertWord (End.leg v 0) (dirWord (a 0) t) d := by
      rw [insertWord_bindMarks, bindMarks_of_forall fun z hz => if_neg fun e => hxd (by rwa [← e])]
      congr 1
      have ht : t.flatMap (fun e => if e = x then [] else [e]) = t := by
        conv_rhs => rw [← List.flatMap_singleton' t]
        exact List.flatMap_congr fun z hz => if_neg fun e => hxt (by rwa [← e])
      have htr : t.reverse.flatMap (fun e => if e = x then [] else [e]) = t.reverse := by
        conv_rhs => rw [← List.flatMap_singleton' t.reverse]
        exact List.flatMap_congr fun z hz =>
          if_neg fun e => hxt (by rw [← e]; exact List.mem_reverse.1 hz)
      cases a 0
      · simp [dirWord, List.flatMap_append, htr]
      · simp [dirWord, ht]
    have hrel := (Submodule.Quotient.mk_eq_zero _).2 (subset_ideal K o
      (Or.inl (Or.inl (Or.inl (Or.inr ⟨_, v, x, hval, Finset.mem_range.2 hv,
        hp.mem_iff.2 (List.mem_append_left _ (mem_dirWord.2 List.mem_cons_self)), hwx, rfl⟩)))))
    rw [show (Submodule.Quotient.mk _ : Raw K o) = mk K o _ from rfl, mk_formalSum] at hrel
    have hout : ∀ l, (insertWord (End.leg v 0) (dirWord (a 0) (x :: t)) d).isOut (End.leg v l) =
        !a l := fun l =>
      ((hS l).insertWord _ _).isOut_eq (by rw [strandEnds_insertWord]; exact hl l)
    have hne : ∀ {l : Leg}, l ≠ 0 → End.leg v l ≠ End.leg v 0 := fun hl0 e => hl0 (leg_inj.1 e).2
    have h0 : insertAt (End.leg v 0) x (insertWord (End.leg v 0) (dirWord (a 0) t) d) =
        insertWord (End.leg v 0) (dirWord (a 0) (x :: t)) d := by
      rw [← insertWord_singleton, show [x] = dirWord (a 0) [x] by cases a 0 <;> rfl,
        insertWord_insertWord (hS 0)]
      rfl
    simp only [ArrowRel.viTerms, hrm, hout, List.finRange_succ, List.finRange_zero,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      Fin.succ_zero_eq_one, h0] at hrel
    rw [show (Fin.succ 1 : Fin 3) = 2 from rfl, ← insertWord_singleton, ← insertWord_singleton,
      insertWord_comm (hne (by decide)), insertWord_comm (hne (by decide))] at hrel
    -- the two legs
    have hrec : ∀ l : Leg, _ := fun l => of_insertWord_stem t
      (d := insertWord (End.leg v l) [x] d) hv (fun l' => (hS l').insertWord _ _)
      (fun z hz => hw z (List.mem_cons_of_mem _ hz)) ?_
    swap
    · refine ⟨?_, ?_⟩
      · exact (hasSkeleton_insertWord _ _ _).2 ((hasSkeleton_insertWord _ _ _).2 hsk)
      · refine (((marks_insertWord_perm (by rw [strandEnds_insertWord]; exact hsk.nodup_strandEnds)
          (by rw [strandEnds_insertWord]; exact hl 0) _).trans
          (((dirWord_perm _ _).append_right _).trans
            ((marks_insertWord_perm hsk.nodup_strandEnds (hl l) [x]).append_left _))).filter
          _).trans ?_
        refine ((List.Perm.filter _ ?_).trans ((hp.trans ((dirWord_perm _ _).append_right _)).filter
          _).symm).trans hval.2
        exact List.perm_middle
    rw [hrec 1, hrec 2] at hrel
    rw [List.toFinset_cons, Finset.sum_powerset_insert (by simpa using hxt)]
    have e2 : ∀ T ∈ t.toFinset.powerset,
        (x :: t).filter (fun z => z ∈ T) = t.filter (fun z => z ∈ T) ∧
        (x :: t).filter (fun z => z ∉ T) = x :: t.filter (fun z => z ∉ T) ∧
        (x :: t).filter (fun z => z ∈ insert x T) = x :: t.filter (fun z => z ∈ T) ∧
        (x :: t).filter (fun z => z ∉ insert x T) = t.filter (fun z => z ∉ T) := fun T hT => by
      have hx : x ∉ T := fun h => hxt (List.mem_toFinset.1 (Finset.mem_powerset.1 hT h))
      refine ⟨by simp [hx], by simp [hx], ?_, ?_⟩
      · rw [List.filter_cons_of_pos (by simp)]
        refine congrArg _ (List.filter_congr fun z hz => decide_eq_decide.2 ?_)
        simp [show z ≠ x from fun e => hxt (e ▸ hz)]
      · rw [List.filter_cons_of_neg (by simp)]
        refine List.filter_congr fun z hz => decide_eq_decide.2 ?_
        simp [show z ≠ x from fun e => hxt (e ▸ hz)]
    have hcons : ∀ (l : Leg) (W : List Mark) (e : Diagram Unit), StartsAt e (End.leg v l) (a l) →
        insertWord (End.leg v l) (dirWord (!a l) W) (insertWord (End.leg v l) [x] e) =
          insertWord (End.leg v l) (dirWord (!a l) (x :: W)) e := fun l W e he => by
      rw [show [x] = dirWord (a l) [x] by cases a l <;> rfl, dirWord_not, dirWord_not,
        insertWord_insertWord he, List.reverse_cons]
    have h12 : End.leg v 2 ≠ End.leg v 1 := fun e => by simpa using (leg_inj.1 e).2
    have t1 := fun T : Finset Mark => hcons 1 (t.filter fun z => z ∈ T) d (hS 1)
    have t2 := fun T : Finset Mark =>
      (congrArg (insertWord (End.leg v 2) (dirWord (!a 2) (t.filter fun z => z ∉ T)))
        (insertWord_comm h12.symm (dirWord (!a 1) (t.filter fun z => z ∈ T)) [x] d)).trans
        (hcons 2 _ _ ((hS 2).insertWord _ _))
    simp only [t1, t2] at hrel
    refine Eq.trans (b := slideSign K (a 0) (a 2) • (∑ T ∈ t.toFinset.powerset,
        (slideSign K (a 0) (a 1) ^ (t.filter fun z => z ∈ T).length *
            slideSign K (a 0) (a 2) ^ (t.filter fun z => z ∉ T).length) •
          of K o (insertWord (End.leg v 2) (dirWord (!a 2) (x :: t.filter fun z => z ∉ T))
            (insertWord (End.leg v 1) (dirWord (!a 1) (t.filter fun z => z ∈ T)) d))) +
      slideSign K (a 0) (a 1) • ∑ T ∈ t.toFinset.powerset,
        (slideSign K (a 0) (a 1) ^ (t.filter fun z => z ∈ T).length *
            slideSign K (a 0) (a 2) ^ (t.filter fun z => z ∉ T).length) •
          of K o (insertWord (End.leg v 2) (dirWord (!a 2) (t.filter fun z => z ∉ T))
            (insertWord (End.leg v 1) (dirWord (!a 1) (x :: t.filter fun z => z ∈ T)) d))) ?_ ?_
    swap
    · rw [Finset.smul_sum, Finset.smul_sum]
      refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun T hT => ?_)
        (Finset.sum_congr rfl fun T hT => ?_)
      · simp only [(e2 T hT).1, (e2 T hT).2.1, List.length_cons, pow_succ, smul_smul]
        congr 1
        ring
      · simp only [(e2 T hT).2.2.1, (e2 T hT).2.2.2, List.length_cons, pow_succ, smul_smul]
        congr 1
        ring
    rcases Bool.eq_false_or_eq_true (a 0) with h₀ | h₀ <;>
      rcases Bool.eq_false_or_eq_true (a 1) with h₁ | h₁ <;>
        rcases Bool.eq_false_or_eq_true (a 2) with h₂ | h₂ <;>
      simp [slideSign, h₀, h₁, h₂] at hrel ⊢ <;>
      first
        | linear_combination (norm := module) hrel
        | linear_combination (norm := module) -hrel

section Frame

open StrandDiagram ArrowAlgebra

variable {n m : ℕ}

/-- The frame in which the slot next to the vertex `v` on the stem is replaced by the slots `p`
on the inner and `p'` on the outer leg, the other slots being renamed by `c`. -/
def slideFrame (F₁ : Diagram Unit) (v : ℕ) (c : Fin n → Fin m) (p p' : Fin m) : Diagram Unit :=
  insertAt (End.leg v 2) (Mark.over p'.1) (insertAt (End.leg v 1) (Mark.over p.1)
    (F₁.reword (fun w => w.flatMap (slotWord fun i => [Mark.over (c i).1]))
      (List.replicate m ())))

/-- The switched copies: a leg that runs like the stem, both towards the vertex or both away. -/
def slideSwitch (F₁ : Diagram Unit) (v : ℕ) (p p' : Fin m) (j : Fin m) : Bool :=
  if j = p then (F₁.strandFrom (End.leg v 1)).isSome == (F₁.strandFrom (End.leg v 0)).isSome
  else if j = p' then
    (F₁.strandFrom (End.leg v 2)).isSome == (F₁.strandFrom (End.leg v 0)).isSome
  else false

variable {F₁ : Diagram Unit} {v : ℕ} {q : Fin n} {c₀ c₁ : Fin n → Fin m} {f : Fin m → Fin n}

theorem isFrame_slideFrame (hv : v < F₁.vertices.length)
    (hF : (insertAt (End.leg v 0) (Mark.over q.1) F₁).IsFrame n)
    (hfib : ∀ i j, f j = i ↔ j = c₀ i ∨ j = c₁ i) (hne : c₀ q ≠ c₁ q)
    (heq : ∀ i, i ≠ q → c₀ i = c₁ i) : (slideFrame F₁ v c₀ (c₀ q) (c₁ q)).IsFrame m := by
  have hsk : F₁.HasSkeleton := (hasSkeleton_insertWord _ [Mark.over q.1] F₁).1 hF.1
  set F₂ := F₁.reword (fun w => w.flatMap (slotWord fun i => [Mark.over (c₀ i).1]))
    (List.replicate m ()) with hF₂
  have hsk₂ : F₂.HasSkeleton := by
    unfold Diagram.HasSkeleton
    rw [hF₂, strandEnds_reword]
    exact hsk
  refine ⟨(hasSkeleton_insertWord _ [_] _).2 ((hasSkeleton_insertWord _ [_] _).2 hsk₂), ?_, ?_⟩
  · change (List.replicate m ()).length = m
    exact List.length_replicate
  have hs₁ : (Mark.over q.1 :: (F₁.marks.filter fun x => x ≠ Mark.wen)).Perm
      ((List.range n).map Mark.over) := by
    refine List.Perm.trans ?_ hF.2.2
    rw [← insertWord_singleton]
    refine (List.Perm.of_eq ?_).trans ((marks_insertWord_perm hsk.nodup_strandEnds
      (mem_strandEnds_leg hsk hv 0) [Mark.over q.1]).symm.filter _)
    have hq : decide (Mark.over q.1 ≠ Mark.wen) = true := decide_eq_true (over_ne_wen _)
    rw [List.singleton_append, List.filter_cons, if_pos hq]
  have hn₁ : (Mark.over q.1 :: (F₁.marks.filter fun x => x ≠ Mark.wen)).Nodup :=
    hs₁.nodup_iff.2 (List.nodup_range.map fun _ _ h => by cases h; rfl)
  have hp : ((slideFrame F₁ v c₀ (c₀ q) (c₁ q)).marks.filter fun x => x ≠ Mark.wen).Perm
      (Mark.over (c₁ q).1 :: Mark.over (c₀ q).1 :: (F₁.marks.filter fun x => x ≠ Mark.wen).flatMap
        (slotWord fun i => [Mark.over (c₀ i).1])) := by
    rw [slideFrame, ← insertWord_singleton, ← insertWord_singleton, ← hF₂]
    refine (((marks_insertWord_perm (by rw [strandEnds_insertWord]; exact hsk₂.nodup_strandEnds)
      (by rw [strandEnds_insertWord]; exact mem_strandEnds_leg hsk₂ hv 2) _).trans
      ((marks_insertWord_perm hsk₂.nodup_strandEnds (mem_strandEnds_leg hsk₂ hv 1) _).append_left
        _)).filter _).trans (List.Perm.of_eq ?_)
    rw [hF₂, marks_reword', List.singleton_append, List.singleton_append,
      List.filter_cons_of_pos (by simp [over_ne_wen]), List.filter_cons_of_pos (by simp [over_ne_wen])]
    congr 2
    rw [List.filter_flatMap]
    induction F₁.marks with
    | nil => rfl
    | cons z l ih =>
      rw [List.flatMap_cons, ih]
      by_cases hz : z = Mark.wen
      · subst hz
        rw [List.filter_cons_of_neg (a := Mark.wen) (by simp)]
        rfl
      · rw [List.filter_cons_of_pos (a := z) (by simpa using hz), List.flatMap_cons]
        congr 1
        refine List.filter_eq_self.2 fun y hy => decide_eq_true fun e => ?_
        subst e
        rcases ArrowFlow.mark_cases z with ⟨i, rfl⟩ | ⟨i, rfl⟩ | rfl
        · change Mark.wen ∈ (if h : i < n then _ else []) at hy
          split_ifs at hy <;> simp [Ne.symm (over_ne_wen _)] at hy
        · exact List.not_mem_nil hy
        · exact hz rfl
  refine hp.trans ?_
  have hmem : ∀ z, z ∈ (F₁.marks.filter fun x => x ≠ Mark.wen) ↔
      ∃ i : Fin n, i ≠ q ∧ z = Mark.over i.1 := fun z => by
    have hz := hs₁.mem_iff (a := z)
    simp only [List.mem_cons, List.mem_map, List.mem_range] at hz
    constructor
    · intro h
      obtain ⟨i, hi, rfl⟩ := hz.1 (Or.inr h)
      exact ⟨⟨i, hi⟩, fun e => (List.nodup_cons.1 hn₁).1 (by rw [← e]; exact h), rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact (hz.2 ⟨i.1, i.2, rfl⟩).resolve_left fun e => hi (Fin.ext (over_injective e))
  have hf0 : ∀ i, f (c₀ i) = i := fun i => (hfib i _).2 (Or.inl rfl)
  have hf1 : ∀ i, f (c₁ i) = i := fun i => (hfib i _).2 (Or.inr rfl)
  refine (List.perm_ext_iff_of_nodup ?_ (List.nodup_range.map fun _ _ h => by cases h; rfl)).2
    fun z => ?_
  · have hl : (F₁.marks.filter fun x => x ≠ Mark.wen).flatMap
        (slotWord fun i => [Mark.over (c₀ i).1]) =
        (F₁.marks.filter fun x => x ≠ Mark.wen).map fun z =>
          ((slotWord fun i => [Mark.over (c₀ i).1]) z).headD z := by
      rw [List.map_eq_flatMap]
      refine List.flatMap_congr fun z hz => ?_
      obtain ⟨i, -, rfl⟩ := (hmem z).1 hz
      rw [slotWord_over]
      rfl
    rw [hl, List.nodup_cons, List.nodup_cons, List.mem_cons, not_or]
    refine ⟨⟨fun e => hne (Fin.ext (over_injective e).symm), fun h => ?_⟩, fun h => ?_, ?_⟩
    · obtain ⟨z, hz, e⟩ := List.mem_map.1 h
      obtain ⟨i, hi, rfl⟩ := (hmem z).1 hz
      rw [slotWord_over] at e
      replace e := over_injective (by simpa only [List.headD_cons] using e)
      exact hi ((hf0 i).symm.trans ((congrArg f (Fin.ext e)).trans (hf1 q)))
    · obtain ⟨z, hz, e⟩ := List.mem_map.1 h
      obtain ⟨i, hi, rfl⟩ := (hmem z).1 hz
      rw [slotWord_over] at e
      replace e := over_injective (by simpa only [List.headD_cons] using e)
      exact hi ((hf0 i).symm.trans ((congrArg f (Fin.ext e)).trans (hf0 q)))
    · refine (List.nodup_cons.1 hn₁).2.map_on fun y hy z hz e => ?_
      obtain ⟨i, -, rfl⟩ := (hmem y).1 hy
      obtain ⟨k, -, rfl⟩ := (hmem z).1 hz
      rw [slotWord_over, slotWord_over] at e
      replace e := over_injective (by simpa only [List.headD_cons] using e)
      have := (hf0 i).symm.trans ((congrArg f (Fin.ext e)).trans (hf0 k))
      rw [this]
  · simp only [List.mem_cons, List.mem_flatMap, List.mem_map, List.mem_range]
    constructor
    · rintro (rfl | rfl | ⟨y, hy, hz⟩)
      · exact ⟨_, (c₁ q).2, rfl⟩
      · exact ⟨_, (c₀ q).2, rfl⟩
      · obtain ⟨i, -, rfl⟩ := (hmem y).1 hy
        rw [slotWord_over, List.mem_singleton] at hz
        exact ⟨_, (c₀ i).2, hz.symm⟩
    · rintro ⟨j, hj, rfl⟩
      by_cases hjq : f ⟨j, hj⟩ = q
      · rcases (hfib _ _).1 hjq with h | h
        · exact Or.inr (Or.inl (congrArg (fun k : Fin m => Mark.over k.1) h))
        · exact Or.inl (congrArg (fun k : Fin m => Mark.over k.1) h)
      · refine Or.inr (Or.inr ⟨_, (hmem _).2 ⟨_, hjq, rfl⟩, ?_⟩)
        have : (⟨j, hj⟩ : Fin m) = c₀ (f ⟨j, hj⟩) := ((hfib _ _).1 rfl).elim id fun h =>
          h.trans (heq _ hjq).symm
        rw [slotWord_over, List.mem_singleton, ← this]

theorem dirWord_filter_dirWord (b a : Bool) (p : Mark → Bool) (u : List Mark) :
    dirWord b ((dirWord a u).filter p) = if b = a then u.filter p else (u.filter p).reverse := by
  cases a <;> cases b <;> simp [dirWord, List.filter_reverse]

/-- **A slot slides across a vertex.** The slot `q` next to the vertex `v` on its stem is
replaced by the slots `c₀ q` and `c₁ q` next to it on the inner and the outer leg. -/
theorem fill_vertexSlide (hv : v < F₁.vertices.length)
    (hF : (insertAt (End.leg v 0) (Mark.over q.1) F₁).IsFrame n)
    (hfib : ∀ i j, f j = i ↔ j = c₀ i ∨ j = c₁ i) (hne : c₀ q ≠ c₁ q)
    (heq : ∀ i, i ≠ q → c₀ i = c₁ i) (x : ArrowAlgebra K n) :
    fill K o (insertAt (End.leg v 0) (Mark.over q.1) F₁) x =
      fill K o (slideFrame F₁ v c₀ (c₀ q) (c₁ q))
        (switchStrands K (slideSwitch F₁ v (c₀ q) (c₁ q)) (cable K f x)) := by
  have hF' := isFrame_slideFrame hv hF hfib hne heq
  induction x using ArrowAlgebra.induction_of with
  | h0 => simp
  | hadd a b ha hb => simp only [map_add, ha, hb]
  | hof r D =>
    classical
    simp only [map_smul]
    congr 1
    rw [fill_of K o hF, cable_of f D rfl, liftSum, map_sum, map_sum]
    simp only [switchStrands_of, map_smul, fill_of K o hF']
    have hsk : F₁.HasSkeleton := (hasSkeleton_insertWord _ [Mark.over q.1] F₁).1 hF.1
    set a : Fin 3 → Bool := fun l => (F₁.strandFrom (End.leg v l)).isSome with ha
    set φ : Mark → List Mark := slotWord fun i => (D.1 i).map endMark with hφ
    set d := F₁.reword (fun w => w.flatMap φ) (List.replicate D.degree ()) with hd
    set u := (D.1 q).map endMark with hu
    have hfill : D.fillIn (insertAt (End.leg v 0) (Mark.over q.1) F₁) =
        insertWord (End.leg v 0) (dirWord (a 0) (dirWord (a 0) u)) d := by
      rw [dirWord_dirWord, ← insertWord_singleton, fillIn, insertWord_reword]
      congr 1
      simp [hu, slotWord_over]
    have hS : ∀ l, StartsAt d (End.leg v l) (a l) := fun l s hs => by
      obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hs
      exact hsk.startsAt _ t ht
    rw [hfill, of_insertWord_stem K o (dirWord (a 0) u) (d := d) (a := a) hv hS
      (fun z hz => by
        obtain ⟨y, -, rfl⟩ := List.mem_map.1 (mem_dirWord.1 hz)
        exact endMark_ne_wen y)
      (hfill ▸ valid_fillIn hF D)]
    choose str hstr using exists_strand_endOf (D := D) rfl
    have huniq : ∀ i x, endOf x ∈ D.1 i → str x = i := fun i x hi => by
      by_contra h
      have : Std.Symm (Function.onFun List.Disjoint D.1) := ⟨fun _ _ h => h.symm⟩
      exact (List.nodup_flatMap.1 D.2.nodup).2.forall (List.mem_finRange _) (List.mem_finRange _)
        h (hstr x) hi
    have hf0 : ∀ i, f (c₀ i) = i := fun i => (hfib i _).2 (Or.inl rfl)
    have hf1 : ∀ i, f (c₁ i) = i := fun i => (hfib i _).2 (Or.inr rfl)
    have hon : ∀ x, endMark (endOf x) ∈ (dirWord (a 0) u).toFinset ↔ str x = q := fun x => by
      rw [List.mem_toFinset, mem_dirWord, hu, List.mem_map_of_injective endMark_injective]
      exact ⟨huniq q x, fun h => h ▸ hstr x⟩
    let toL : Finset Mark → Fin D.degree ⊕ Fin D.degree → Fin m := fun T x =>
      if endMark (endOf x) ∈ T then c₀ (str x) else c₁ (str x)
    have hlift : ∀ T, IsLift f (toL T) D := fun T i z hz => by
      obtain ⟨x, rfl⟩ := exists_endOf_of_mem rfl hz
      rw [liftAt_endOf, Option.map_some, ← huniq i x hz]
      by_cases hx : endMark (endOf x) ∈ T <;> simp [toL, hx, hf0, hf1]
    have hchoice : ∀ {L}, IsLift f L D → ∀ x, L x = c₀ (str x) ∨ L x = c₁ (str x) :=
      fun {L} hL x => by
        have h := hL _ _ (hstr x)
        rw [liftAt_endOf, Option.map_some, Option.some_inj] at h
        exact (hfib _ _).1 h
    symm
    refine Finset.sum_nbij'
      (fun L => (dirWord (a 0) u).toFinset.filter
        fun z => ∃ x, endMark (endOf x) = z ∧ L x = c₀ q) toL
      (fun L _ => Finset.mem_powerset.2 (Finset.filter_subset _ _))
      (fun T _ => Finset.mem_filter.2 ⟨Finset.mem_univ _, hlift T⟩) ?_ ?_ ?_
    · intro L hL
      funext x
      have hL' := hchoice (Finset.mem_filter.1 hL).2 x
      simp only [toL, Finset.mem_filter, hon]
      by_cases hx : str x = q
      · rw [hx] at hL' ⊢
        rcases hL' with h | h
        · rw [if_pos ⟨rfl, x, rfl, h⟩, h]
        · rw [if_neg, h]
          rintro ⟨-, y, hy, hy'⟩
          obtain rfl := endOf_injective (endMark_injective hy)
          exact hne (hy'.symm.trans h)
      · rw [if_neg fun h => hx h.1]
        rcases hL' with h | h
        · rw [h, heq _ hx]
        · rw [h]
    · intro T hT
      ext z
      rw [Finset.mem_filter]
      constructor
      · rintro ⟨hz, x, rfl, hx⟩
        by_contra hxT
        simp only [toL, if_neg hxT, (hon x).1 hz] at hx
        exact hne hx.symm
      · intro hz
        have hz' := Finset.mem_powerset.1 hT hz
        refine ⟨hz', ?_⟩
        obtain ⟨y, hy, rfl⟩ := List.mem_map.1 (mem_dirWord.1 (List.mem_toFinset.1 hz'))
        obtain ⟨x, rfl⟩ := exists_endOf_of_mem rfl hy
        exact ⟨x, rfl, by simp only [toL, if_pos hz, (hon x).1 hz']⟩
    · intro L hL
      have hL' := (Finset.mem_filter.1 hL).2
      set T := (dirWord (a 0) u).toFinset.filter
        fun z => ∃ x, endMark (endOf x) = z ∧ L x = c₀ q with hT
      set S := slideSwitch F₁ v (c₀ q) (c₁ q) with hS'
      have hSc : S (c₀ q) = (a 1 == a 0) ∧ S (c₁ q) = (a 2 == a 0) ∧
          ∀ i, i ≠ q → S (c₀ i) = false := by
        refine ⟨by simp [hS', slideSwitch, ha], by simp [hS', slideSwitch, ha, hne.symm],
          fun i hi => ?_⟩
        have h1 : c₀ i ≠ c₀ q := fun e => hi ((hf0 i).symm.trans ((congrArg f e).trans (hf0 q)))
        have h2 : c₀ i ≠ c₁ q := fun e => hi ((hf0 i).symm.trans ((congrArg f e).trans (hf1 q)))
        simp [hS', slideSwitch, h1, h2]
      -- the words of the two copies
      have hT0 : u.filter (fun z => z ∈ T) = ((liftTo f L D).1 (c₀ q)).map endMark := by
        rw [hu, List.filter_map, liftTo_val hL']
        beta_reduce
        rw [hf0]
        refine congrArg _ (List.filter_congr fun z hz => ?_)
        obtain ⟨x, rfl⟩ := exists_endOf_of_mem rfl hz
        simp only [Function.comp_apply, liftAt_endOf, Option.some_inj, hT, Finset.mem_filter, hon,
          huniq q x hz, true_and]
        refine decide_eq_decide.2 ⟨?_, fun h => ⟨x, rfl, h⟩⟩
        rintro ⟨y, hy, hy'⟩
        obtain rfl := endOf_injective (endMark_injective hy)
        exact hy'
      have hT1 : u.filter (fun z => z ∉ T) = ((liftTo f L D).1 (c₁ q)).map endMark := by
        rw [hu, List.filter_map, liftTo_val hL']
        beta_reduce
        rw [hf1]
        refine congrArg _ (List.filter_congr fun z hz => ?_)
        obtain ⟨x, rfl⟩ := exists_endOf_of_mem rfl hz
        simp only [Function.comp_apply, liftAt_endOf, Option.some_inj, hT, Finset.mem_filter, hon,
          huniq q x hz, true_and]
        refine decide_eq_decide.2 ⟨fun h => ?_, ?_⟩
        · rcases hchoice hL' x with h' | h' <;> rw [huniq q x hz] at h'
          · exact absurd ⟨x, rfl, h'⟩ h
          · exact h'
        · rintro h ⟨y, hy, hy'⟩
          obtain rfl := endOf_injective (endMark_injective hy)
          exact hne (hy'.symm.trans h)
      congr 1
      · -- the sign
        have hperm : ((List.finRange m).filter S).Perm
            ((if S (c₀ q) then [c₀ q] else []) ++ if S (c₁ q) then [c₁ q] else []) := by
          refine (List.perm_ext_iff_of_nodup ((List.nodup_finRange m).filter _) ?_).2 fun j => ?_
          · split_ifs <;> simp [hne]
          · simp only [List.mem_filter, List.mem_finRange, true_and, List.mem_append]
            constructor
            · intro hj
              by_cases h0 : j = c₀ q
              · subst h0
                simp [hj]
              · by_cases h1 : j = c₁ q
                · subst h1
                  simp [hj]
                · simp [hS', slideSwitch, h0, h1] at hj
            · rintro (h | h) <;> split_ifs at h with h' <;>
                simp only [List.mem_singleton, List.not_mem_nil] at h <;> rwa [h]
        rw [StrandDiagram.endsOn, (List.Perm.flatMap_right _ hperm).length_eq,
          List.flatMap_append, List.length_append, pow_add,
          show ((dirWord (a 0) u).filter fun z => z ∈ T).length =
            (u.filter fun z => z ∈ T).length from ((dirWord_perm _ _).filter _).length_eq,
          show ((dirWord (a 0) u).filter fun z => z ∉ T).length =
            (u.filter fun z => z ∉ T).length from ((dirWord_perm _ _).filter _).length_eq,
          hT0, hT1, List.length_map, List.length_map, hSc.1, hSc.2.1]
        rcases Bool.eq_false_or_eq_true (a 0) with h₀ | h₀ <;>
          rcases Bool.eq_false_or_eq_true (a 1) with h₁ | h₁ <;>
            rcases Bool.eq_false_or_eq_true (a 2) with h₂ | h₂ <;>
          simp [slideSign, h₀, h₁, h₂]
      · -- the diagram
        congr 1
        rw [slideFrame, fillIn, ← insertWord_singleton, ← insertWord_singleton, insertWord_reword,
          insertWord_reword, Diagram.reword_reword, degree_reverseOn, degree_liftTo hL']
        have hword : ∀ p : Fin m, ([Mark.over p.1].flatMap (slotWord fun i =>
            (((liftTo f L D).reverseOn S).1 i).map endMark)) =
            if S p then (((liftTo f L D).1 p).map endMark).reverse
            else ((liftTo f L D).1 p).map endMark := fun p => by
          rw [reverseOn_val]
          cases hp : S p <;> simp [slotWord_over, hp, List.map_reverse]
        have hnot : ∀ w ∈ F₁.words, Mark.over q.1 ∉ w := fun w hw hq => by
          have h := (marks_insertWord_perm hsk.nodup_strandEnds (mem_strandEnds_leg hsk hv 0)
            [Mark.over q.1]).filter fun x => x ≠ Mark.wen
          rw [insertWord_singleton] at h
          have hn := h.nodup_iff.1
            (hF.2.2.nodup_iff.2 (List.nodup_range.map fun _ _ h => by cases h; rfl))
          rw [List.singleton_append, List.filter_cons_of_pos (by simp [over_ne_wen]),
            List.nodup_cons] at hn
          exact hn.1 (List.mem_filter.2 ⟨mem_marks_of_mem_words hw hq, by simp [over_ne_wen]⟩)
        have hrest : F₁.reword (fun w => (w.flatMap (slotWord fun i => [Mark.over (c₀ i).1])).flatMap
            (slotWord fun i => (((liftTo f L D).reverseOn S).1 i).map endMark))
            (List.replicate D.degree ()) = d := by
          refine Diagram.reword_congr (fun w hw => ?_) _
          rw [List.flatMap_assoc]
          refine List.flatMap_congr fun z hz => ?_
          rcases ArrowFlow.mark_cases z with ⟨i, rfl⟩ | ⟨i, rfl⟩ | rfl
          · change (if h : i < n then _ else []).flatMap _ = if h : i < n then _ else []
            by_cases hi : i < n
            · have hiq : (⟨i, hi⟩ : Fin n) ≠ q := fun e => hnot w hw (by rw [← e]; exact hz)
              rw [dif_pos hi, dif_pos hi, hword, hSc.2.2 _ hiq, if_neg Bool.false_ne_true,
                liftTo_val hL']
              beta_reduce
              rw [hf0]
              refine congrArg _ (List.filter_eq_self.2 fun y hy => decide_eq_true ?_)
              obtain ⟨x, rfl⟩ := exists_endOf_of_mem rfl hy
              rw [liftAt_endOf, Option.some_inj]
              rcases hchoice hL' x with h | h <;> rw [huniq _ x hy] at h
              · exact h
              · exact h.trans (heq _ hiq).symm
            · rw [dif_neg hi, dif_neg hi]
              rfl
          · rfl
          · rfl
        rw [hrest, hword, hword, hSc.1, hSc.2.1, dirWord_filter_dirWord, dirWord_filter_dirWord,
          hT0, hT1]
        rcases Bool.eq_false_or_eq_true (a 0) with h₀ | h₀ <;>
          rcases Bool.eq_false_or_eq_true (a 1) with h₁ | h₁ <;>
            rcases Bool.eq_false_or_eq_true (a 2) with h₂ | h₂ <;>
          simp [h₀, h₁, h₂]

/-- **A slot slides across a vertex**, for series. -/
theorem fillSeries_vertexSlide (hv : v < F₁.vertices.length)
    (hF : (insertAt (End.leg v 0) (Mark.over q.1) F₁).IsFrame n)
    (hfib : ∀ i j, f j = i ↔ j = c₀ i ∨ j = c₁ i) (hne : c₀ q ≠ c₁ q)
    (heq : ∀ i, i ≠ q → c₀ i = c₁ i) (X : Series K n) :
    fillSeries K o (insertAt (End.leg v 0) (Mark.over q.1) F₁) X =
      fillSeries K o (slideFrame F₁ v c₀ (c₀ q) (c₁ q))
        (switchSeries K (slideSwitch F₁ v (c₀ q) (c₁ q)) (cableSeries K f X)) := by
  funext d
  rw [fillSeries, fillSeries, component_switchSeries, component_cableSeries,
    fill_vertexSlide K o hv hF hfib hne heq]

end Frame

end ArrowSpace

end WFoamB
