import Canon.Lemmas.WFoam.Eval.CableSeries
import Canon.Lemmas.WFoam.RelSpan.UnzipEdgeArrow

/-!
# The unzip and the deletion on inserted diagrams

The unzip of an edge of a frame on an inserted diagram is the inserted cabling: the slots of
the edge are cabled to two slots each, one on either copy. The deletion of a long strand is the
cabling that gives no copy to the slots of that strand.

## Main results

* `WFoamB.ArrowSpace.aux_unzip_fill`: the unzip of an edge between two vertices.
* `WFoamB.ArrowSpace.aux_discUnzip_fill`: the unzip of a capped edge.
* `WFoamB.ArrowSpace.aux_delete_fill`: the deletion of a long strand.
-/

namespace WFoamB

open Diagram StrandDiagram

namespace ArrowOp

/-- A sum over the distributions of a word is a sum over the sets of arrow ends that go to the
first copy. -/
theorem sum_splitWord_eq_sum_powerset {M : Type*} [AddCommMonoid M] {u : List Mark}
    (hu : (u.filter fun x => x ≠ Mark.wen).Nodup) (G : List Mark → List Mark → M) :
    ((splitWord u).map fun p => G p.1 p.2).sum =
      ∑ T ∈ (u.filter fun x => x ≠ Mark.wen).toFinset.powerset,
        G (u.filter fun x => x = Mark.wen ∨ x ∈ T) (u.filter fun x => x = Mark.wen ∨ x ∉ T) := by
  induction u generalizing G with
  | nil => simp [splitWord]
  | cons x t ih =>
    by_cases hx : x = Mark.wen
    · subst hx
      rw [splitWord_cons_wen, List.map_map]
      rw [List.filter_cons_of_neg (by simp)] at hu
      refine Eq.trans (ih hu fun a b => G (Mark.wen :: a) (Mark.wen :: b)) ?_
      rw [List.filter_cons_of_neg (by simp)]
      refine Finset.sum_congr rfl fun T _ => ?_
      rw [List.filter_cons_of_pos (by simp), List.filter_cons_of_pos (by simp)]
    · rw [List.filter_cons_of_pos (by simpa using hx), List.nodup_cons] at hu
      rw [splitWord_cons_of_ne hx, sum_map_flatMap_cons x (splitWord t) fun p => G p.1 p.2]
      rw [ih hu.2 fun a b => G (x :: a) b, ih hu.2 fun a b => G a (x :: b)]
      rw [List.filter_cons_of_pos (by simpa using hx), List.toFinset_cons,
        Finset.sum_powerset_insert fun h => hu.1 (List.mem_toFinset.1 h)]
      have hxt : ∀ y ∈ t, y = Mark.wen ∨ y ≠ x := fun y hy => by
        refine (em (y = Mark.wen)).imp id fun h e => hu.1 ?_
        exact List.mem_filter.2 ⟨e ▸ hy, decide_eq_true hx⟩
      rw [add_comm]
      refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun T hT => ?_)
        (Finset.sum_congr rfl fun T _ => ?_)
      · have hxT : x ∉ T := fun h => hu.1 (List.mem_toFinset.1 (Finset.mem_powerset.1 hT h))
        rw [List.filter_cons_of_neg (by simp [hx, hxT]), List.filter_cons_of_pos (by simp [hxT])]
      · rw [List.filter_cons_of_pos (by simp), List.filter_cons_of_neg (by simp [hx])]
        refine congrArg₂ G (congrArg _ (List.filter_congr fun y hy => ?_))
          (List.filter_congr fun y hy => ?_)
        all_goals rcases hxt y hy with rfl | h <;> simp [*]

end ArrowOp

namespace Diagram

variable {σ τ : Type}

/-- The unzip of a capped edge only depends on the diagram without this edge. -/
theorem discUnzipWith_congr {d d' : Diagram σ} {v : ℕ} {s s' : Strand}
    (hs : d.strandFrom (End.leg v 0) = some s) (hs' : d'.strandFrom (End.leg v 0) = some s')
    (h : d.setStrands (d.strands.erase s) = d'.setStrands (d'.strands.erase s')) (c : ℕ)
    (wi wo : List Mark) : discUnzipWith v c wi wo d = discUnzipWith v c wi wo d' := by
  have e : ∀ (x : Diagram σ) (t : Strand),
      mk x.ends x.vertices (x.caps + 1) ((End.leg v 1, wi, End.cap c) ::
          (End.leg v 2, wo, End.cap x.caps) :: x.strands.erase t) x.loops x.chords =
        mk (x.setStrands (x.strands.erase t)).ends (x.setStrands (x.strands.erase t)).vertices
          ((x.setStrands (x.strands.erase t)).caps + 1) ((End.leg v 1, wi, End.cap c) ::
            (End.leg v 2, wo, End.cap (x.setStrands (x.strands.erase t)).caps) ::
              (x.setStrands (x.strands.erase t)).strands)
          (x.setStrands (x.strands.erase t)).loops (x.setStrands (x.strands.erase t)).chords :=
    fun _ _ => rfl
  have ev : ∀ (x : Diagram σ) (t : Strand),
      x.vertices = (x.setStrands (x.strands.erase t)).vertices := fun _ _ => rfl
  rw [discUnzipWith_of hs, discUnzipWith_of hs', e d s, e d' s', ev d s, ev d' s', h]

/-- Erasing the strand that starts at an end commutes with a change of the words. -/
theorem erase_strandFrom_reword (φ : List Mark → List Mark) (cs : List τ) {d : Diagram σ}
    {ε : End} {s : Strand} (hs : d.strandFrom ε = some s) :
    (d.setStrands (d.strands.erase s)).reword φ cs =
      (d.reword φ cs).setStrands ((d.reword φ cs).strands.erase (s.1, φ s.2.1, s.2.2)) := by
  have ex : ((d.strands.erase s).map fun t : Strand => (t.1, φ t.2.1, t.2.2)) =
      (d.strands.map fun t : Strand => (t.1, φ t.2.1, t.2.2)).erase (s.1, φ s.2.1, s.2.2) :=
    map_erase_of_find? (fun t : Strand => (t.1, φ t.2.1, t.2.2))
      (fun t : Strand => decide (t.1 = ε)) d.strands s hs
  unfold reword setStrands
  simp only [strands_mk, loops_mk, ends_mk, vertices_mk, caps_mk, chords_mk]
  rw [ex]

/-- A slot on one strand of a frame is met nowhere else. -/
theorem IsFrame.notMem_of_mem_erase {n : ℕ} {F : Diagram Unit} (hF : F.IsFrame n) {s : Strand}
    (hs : s ∈ F.strands) {i : ℕ} (hi : Mark.over i ∈ s.2.1) {w : List Mark}
    (hw : w ∈ (F.setStrands (F.strands.erase s)).words) : Mark.over i ∉ w := by
  intro hiw
  have hp : F.marks.Perm (s.2.1 ++ marksOf (F.strands.erase s) F.loops) :=
    marksOf_perm (List.perm_cons_erase hs) F.loops
  have hn : (F.marks.filter fun x => x ≠ Mark.wen).Nodup :=
    hF.2.2.nodup_iff.2 (List.nodup_range.map fun _ _ h => by cases h; rfl)
  have h2 := (hp.filter _).nodup_iff.1 hn
  rw [List.filter_append, List.nodup_append] at h2
  have hd : decide ((Mark.over i : Mark) ≠ Mark.wen) = true := decide_eq_true fun e => by cases e
  exact h2.2.2 _ (List.mem_filter.2 ⟨hi, hd⟩) _
    (List.mem_filter.2 ⟨mem_marks_of_mem_words hw hiw, hd⟩) rfl

end Diagram

namespace StrandDiagram

variable {n m d : ℕ}

/-- The word of a diagram in the slots of a frame. -/
abbrev slots (D : StrandDiagram n) : Mark → List Mark :=
  slotWord fun i => (D.1 i).map endMark

/-- The slot word that renames the slots along `c`. -/
abbrev renameSlots (c : Fin n → Fin m) : Mark → List Mark :=
  slotWord fun i => [Mark.over (c i).1]

theorem flatMap_renameSlots_slots (c : Fin n → Fin m) (E : StrandDiagram m) (w : List Mark) :
    (w.flatMap (renameSlots c)).flatMap (slots E) =
      w.flatMap (slotWord fun i => (E.1 (c i)).map endMark) := by
  rw [List.flatMap_assoc]
  refine List.flatMap_congr fun z _ => ?_
  have h := flatMap_slotWord_slotWord (g := fun i => [c i]) (fun j => (E.1 j).map endMark) z
  simpa using h

theorem wenCount_flatMap_slots (D : StrandDiagram n) (w : List Mark) :
    wenCount (w.flatMap (slots D)) = wenCount w := by
  refine wenCount_flatMap _ (fun z => ?_) w
  rcases ArrowFlow.mark_cases z with ⟨i, rfl⟩ | ⟨i, rfl⟩ | rfl
  · rw [if_neg fun h => by cases h]
    change wenCount (if h : i < n then _ else []) = 0
    split_ifs
    · exact List.count_eq_zero.2 fun h => by
        obtain ⟨x, -, hx⟩ := List.mem_map.1 h
        exact endMark_ne_wen x hx
    · rfl
  · rw [if_neg fun h => by cases h]
    rfl
  · rfl

/-- The marks of an inserted word, wens aside, are pairwise different. -/
theorem nodup_filter_flatMap_slots {F : Diagram Unit} (hF : F.IsFrame n) (D : StrandDiagram n)
    {s : Strand} (hs : s ∈ F.strands) :
    ((s.2.1.flatMap (slots D)).filter fun x => x ≠ Mark.wen).Nodup := by
  have hn : ((D.fillIn F).marks.filter fun x => x ≠ Mark.wen).Nodup := by
    rw [(valid_fillIn hF D).2.nodup_iff, chords_fillIn, List.nodup_flatMap]
    refine ⟨fun a _ => List.nodup_cons.2 ⟨fun h => (by cases List.mem_singleton.1 h),
      List.nodup_singleton _⟩, List.nodup_range.imp fun hab x hx hy => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with h | h <;> cases h <;> exact hab rfl
  have hw : (s.1, s.2.1.flatMap (slots D), s.2.2) ∈ (D.fillIn F).strands := by
    unfold fillIn
    rw [strands_reword]
    exact List.mem_map.2 ⟨s, hs, rfl⟩
  have hp := marksOf_perm (List.perm_cons_erase hw) (D.fillIn F).loops
  exact ((hp.filter _).nodup_iff.1 hn).sublist
    (List.Sublist.filter _ (List.sublist_append_left _ _))

end StrandDiagram

namespace ArrowSpace

open ArrowAlgebra

variable (K : Type*) [Field K] (o : Bool) {n m : ℕ}

/-- **The lifts along two copies are the distributions of an edge.** The slot `i` has the copies
`c₀ i` and `c₁ i`, different on the edge with the word `w` and equal elsewhere. The sum over
the lifts of a diagram of a value of the two inserted words of the copies is the sum over the
distributions of the inserted word of the edge. -/
theorem sum_liftTo_eq_sum_splitWord {M : Type*} [AddCommMonoid M] {F : Diagram Unit}
    (hF : F.IsFrame n) {s : Strand} (hs : s ∈ F.strands) {f : Fin m → Fin n}
    {c₀ c₁ : Fin n → Fin m} (hfib : ∀ i j, f j = i ↔ j = c₀ i ∨ j = c₁ i)
    (hne : ∀ i : Fin n, Mark.over i.1 ∈ s.2.1 → c₀ i ≠ c₁ i)
    (heq : ∀ i : Fin n, Mark.over i.1 ∉ s.2.1 → c₀ i = c₁ i) (D : StrandDiagram n)
    (G : List Mark → List Mark → M) :
    (∑ L ∈ Finset.univ.filter (fun L : Fin D.degree ⊕ Fin D.degree → Fin m => IsLift f L D),
      G ((s.2.1.flatMap (renameSlots c₀)).flatMap (slots (liftTo f L D)))
        ((s.2.1.flatMap (renameSlots c₁)).flatMap (slots (liftTo f L D)))) =
      ((ArrowOp.splitWord (s.2.1.flatMap (slots D))).map fun p => G p.1 p.2).sum := by
  classical
  rw [ArrowOp.sum_splitWord_eq_sum_powerset (nodup_filter_flatMap_slots hF D hs)]
  choose str hstr using exists_strand_endOf (D := D) rfl
  have hf0 : ∀ i, f (c₀ i) = i := fun i => (hfib i _).2 (Or.inl rfl)
  have hf1 : ∀ i, f (c₁ i) = i := fun i => (hfib i _).2 (Or.inr rfl)
  -- the arrow ends on the edge
  have hon : ∀ x, endMark (endOf x) ∈
      ((s.2.1.flatMap (slots D)).filter fun z => z ≠ Mark.wen).toFinset ↔
      Mark.over (str x).1 ∈ s.2.1 := fun x => by
    rw [List.mem_toFinset, List.mem_filter, decide_eq_true_eq,
      and_iff_left (endMark_ne_wen _), List.mem_flatMap]
    constructor
    · rintro ⟨z, hz, hx⟩
      by_cases hw : z = Mark.wen
      · subst hw
        exact absurd (List.mem_singleton.1 hx) (endMark_ne_wen _)
      · obtain ⟨i, rfl⟩ := hF.eq_over (mem_marks_of_mem_words
          (List.mem_append_left _ (List.mem_map.2 ⟨s, hs, rfl⟩)) hz) hw
        change _ ∈ (if h : i.1 < n then _ else []) at hx
        rw [dif_pos i.2, List.mem_map] at hx
        obtain ⟨y, hy, hxy⟩ := hx
        obtain rfl := endMark_injective hxy
        rwa [eq_of_mem_of_mem D (hstr x) hy]
    · intro h
      refine ⟨_, h, ?_⟩
      change _ ∈ (if h : (str x).1 < n then _ else [])
      rw [dif_pos (str x).2]
      exact List.mem_map_of_mem (hstr x)
  -- a set of ends and the choice that it gives
  let toL : Finset Mark → Fin D.degree ⊕ Fin D.degree → Fin m := fun T x =>
    if endMark (endOf x) ∈ T then c₀ (str x) else c₁ (str x)
  have hlift : ∀ T, IsLift f (toL T) D := fun T i z hz => by
    obtain ⟨x, rfl⟩ := exists_endOf_of_mem rfl hz
    rw [liftAt_endOf, Option.map_some, ← eq_of_mem_of_mem D (hstr x) hz]
    by_cases hx : endMark (endOf x) ∈ T <;> simp [toL, hx, hf0, hf1]
  have hchoice : ∀ {L}, IsLift f L D → ∀ x, L x = c₀ (str x) ∨ L x = c₁ (str x) :=
    fun {L} hL x => by
      have h := hL _ _ (hstr x)
      rw [liftAt_endOf, Option.map_some, Option.some_inj] at h
      exact (hfib _ _).1 h
  refine Finset.sum_nbij'
    (fun L => ((s.2.1.flatMap (slots D)).filter fun z => z ≠ Mark.wen).toFinset.filter
      fun z => ∃ x, endMark (endOf x) = z ∧ L x = c₀ (str x)) toL
    (fun L _ => Finset.mem_powerset.2 (Finset.filter_subset _ _))
    (fun T _ => Finset.mem_filter.2 ⟨Finset.mem_univ _, hlift T⟩) ?_ ?_ ?_
  · intro L hL
    funext x
    have hL' := hchoice (Finset.mem_filter.1 hL).2 x
    simp only [toL, Finset.mem_filter]
    by_cases hx : Mark.over (str x).1 ∈ s.2.1
    · rcases hL' with h | h
      · rw [if_pos ⟨(hon x).2 hx, x, rfl, h⟩, h]
      · rw [if_neg, h]
        rintro ⟨-, y, hy, hy'⟩
        obtain rfl := endOf_injective (endMark_injective hy)
        exact hne _ hx (hy'.symm.trans h)
    · rw [if_neg fun h => hx ((hon x).1 h.1)]
      rcases hL' with h | h
      · rw [h, heq _ hx]
      · rw [h]
  · intro T hT
    ext z
    rw [Finset.mem_filter]
    constructor
    · rintro ⟨hz, x, rfl, hx⟩
      by_contra hxT
      simp only [toL, if_neg hxT] at hx
      exact hne _ ((hon x).1 hz) hx.symm
    · intro hz
      have hz' := Finset.mem_powerset.1 hT hz
      refine ⟨hz', ?_⟩
      obtain ⟨q, hq, hzq⟩ := List.mem_flatMap.1 (List.mem_filter.1 (List.mem_toFinset.1 hz')).1
      rcases ArrowFlow.mark_cases q with ⟨i, rfl⟩ | ⟨i, rfl⟩ | rfl
      · change z ∈ (if h : i < n then _ else []) at hzq
        by_cases hi : i < n
        · rw [dif_pos hi, List.mem_map] at hzq
          obtain ⟨y, hy, rfl⟩ := hzq
          obtain ⟨x, rfl⟩ := exists_endOf_of_mem rfl hy
          exact ⟨x, rfl, if_pos hz⟩
        · rw [dif_neg hi] at hzq
          exact absurd hzq List.not_mem_nil
      · exact absurd hzq List.not_mem_nil
      · obtain rfl := List.mem_singleton.1 hzq
        exact absurd (List.mem_filter.1 (List.mem_toFinset.1 hz')).2 (by simp)
  · intro L hL
    have hL' := (Finset.mem_filter.1 hL).2
    rw [flatMap_renameSlots_slots, flatMap_renameSlots_slots]
    refine congrArg₂ G ((List.flatMap_congr fun q hq => ?_).trans List.filter_flatMap.symm)
      ((List.flatMap_congr fun q hq => ?_).trans List.filter_flatMap.symm)
    all_goals rcases ArrowFlow.mark_cases q with ⟨i, rfl⟩ | ⟨i, rfl⟩ | rfl
    · change (if h : i < n then _ else []) = List.filter _ (if h : i < n then _ else [])
      by_cases hi : i < n
      · rw [dif_pos hi, dif_pos hi, liftTo_val hL']
        beta_reduce
        rw [hf0, List.filter_map]
        refine congrArg _ (List.filter_congr fun z hz => ?_)
        obtain ⟨x, rfl⟩ := exists_endOf_of_mem rfl hz
        have hx := eq_of_mem_of_mem D (hstr x) hz
        simp only [Function.comp_apply, liftAt_endOf, Option.some_inj, Finset.mem_filter,
          endMark_ne_wen, false_or, hon, hx, hq, true_and]
        refine decide_eq_decide.2 ⟨fun h => ⟨x, rfl, hx ▸ h⟩, ?_⟩
        rintro ⟨y, hy, hy'⟩
        obtain rfl := endOf_injective (endMark_injective hy)
        exact hx ▸ hy'
      · rw [dif_neg hi, dif_neg hi]
        rfl
    · rfl
    · rfl
    · change (if h : i < n then _ else []) = List.filter _ (if h : i < n then _ else [])
      by_cases hi : i < n
      · rw [dif_pos hi, dif_pos hi, liftTo_val hL']
        beta_reduce
        rw [hf1, List.filter_map]
        refine congrArg _ (List.filter_congr fun z hz => ?_)
        obtain ⟨x, rfl⟩ := exists_endOf_of_mem rfl hz
        have hx := eq_of_mem_of_mem D (hstr x) hz
        simp only [Function.comp_apply, liftAt_endOf, Option.some_inj, Finset.mem_filter,
          endMark_ne_wen, false_or, hon, hx, hq, true_and]
        refine decide_eq_decide.2 ⟨?_, fun h => ?_⟩
        · rintro h ⟨y, hy, hy'⟩
          obtain rfl := endOf_injective (endMark_injective hy)
          exact hne _ (hx.symm ▸ hq) (hy'.symm.trans (hx.symm ▸ h))
        · rcases hchoice hL' x with h' | h'
          · exact absurd ⟨x, rfl, h'⟩ h
          · exact hx ▸ h'
      · rw [dif_neg hi, dif_neg hi]
        rfl
    · rfl
    · rfl

/-- Off the edge, the inserted renamed slots are the inserted slots. -/
theorem erase_fillIn_renameSlots {F : Diagram Unit} (hF : F.IsFrame n) {ε : End} {s : Strand}
    (hs : F.strandFrom ε = some s) {f : Fin m → Fin n} {c₀ c₁ : Fin n → Fin m}
    (hfib : ∀ i j, f j = i ↔ j = c₀ i ∨ j = c₁ i)
    (heq : ∀ i : Fin n, Mark.over i.1 ∉ s.2.1 → c₀ i = c₁ i) {D : StrandDiagram n} {d : ℕ}
    {L : Fin d ⊕ Fin d → Fin m} (hL : IsLift f L D) :
    ((F.setStrands (F.strands.erase s)).reword
        (fun w => (w.flatMap (renameSlots c₀)).flatMap (slots (liftTo f L D)))
        (List.replicate D.degree ())) =
      (F.setStrands (F.strands.erase s)).reword (fun w => w.flatMap (slots D))
        (List.replicate D.degree ()) := by
  refine Diagram.reword_congr (fun w hw => ?_) _
  rw [flatMap_renameSlots_slots]
  refine List.flatMap_congr fun q hq => ?_
  rcases ArrowFlow.mark_cases q with ⟨i, rfl⟩ | ⟨i, rfl⟩ | rfl
  · change (if h : i < n then _ else []) = if h : i < n then _ else []
    by_cases hi : i < n
    · rw [dif_pos hi, dif_pos hi, liftTo_val hL]
      beta_reduce
      rw [(hfib _ _).2 (Or.inl rfl)]
      refine congrArg _ (List.filter_eq_self.2 fun z hz => decide_eq_true ?_)
      obtain ⟨j, hj, hji⟩ := Option.map_eq_some_iff.1 (hL _ z hz)
      rw [hj, Option.some_inj]
      have hoff : Mark.over i ∉ s.2.1 := fun h =>
        hF.notMem_of_mem_erase (List.mem_of_find?_eq_some hs) h hw hq
      rcases (hfib _ _).1 hji with h | h
      · exact h
      · rw [h, ← heq ⟨i, hi⟩ hoff]
    · rw [dif_neg hi, dif_neg hi]
  · rfl
  · rfl

/-- The frame of an unzipped edge, filled with a diagram. -/
theorem fillIn_edgeUnzipWith {d : Diagram Unit} {w₀ w₁ : List Mark} {v v' : ℕ}
    (E : StrandDiagram m) :
    E.fillIn (edgeUnzipWith v v' w₀ w₁ d) =
      edgeUnzipWith v v' (w₀.flatMap (slots E)) (w₁.flatMap (slots E)) (E.fillIn d) :=
  (edgeUnzipWith_reword _ _ (fun _ _ => List.flatMap_append) v v' w₀ w₁ d).symm

/-- The frame of an unzipped capped edge, filled with a diagram. -/
theorem fillIn_discUnzipWith {d : Diagram Unit} {w₀ w₁ : List Mark} {v c : ℕ}
    (E : StrandDiagram m) :
    E.fillIn (discUnzipWith v c w₀ w₁ d) =
      discUnzipWith v c (w₀.flatMap (slots E)) (w₁.flatMap (slots E)) (E.fillIn d) :=
  (discUnzipWith_reword _ _ (fun _ _ => List.flatMap_append) v c w₀ w₁ d).symm

/-- The unzip as a sum of inserted diagrams, for an unzip `U` that commutes with insertion and
does not see the word of the edge. -/
theorem sum_splitWord_eq_fill_cable {F : Diagram Unit} (hF : F.IsFrame n) {ε : End} {s : Strand}
    (hs : F.strandFrom ε = some s) {f : Fin m → Fin n} {c₀ c₁ : Fin n → Fin m}
    (hfib : ∀ i j, f j = i ↔ j = c₀ i ∨ j = c₁ i)
    (hne : ∀ i : Fin n, Mark.over i.1 ∈ s.2.1 → c₀ i ≠ c₁ i)
    (heq : ∀ i : Fin n, Mark.over i.1 ∉ s.2.1 → c₀ i = c₁ i)
    (U : List Mark → List Mark → Diagram Unit → Diagram Unit)
    (hfill : ∀ (E : StrandDiagram m) w₀ w₁ d,
      E.fillIn (U w₀ w₁ d) = U (w₀.flatMap (slots E)) (w₁.flatMap (slots E)) (E.fillIn d))
    (hcongr : ∀ (d d' : Diagram Unit) t t', d.strandFrom ε = some t → d'.strandFrom ε = some t' →
      d.setStrands (d.strands.erase t) = d'.setStrands (d'.strands.erase t') →
      ∀ w₀ w₁, U w₀ w₁ d = U w₀ w₁ d')
    (hF' : (U (s.2.1.flatMap (renameSlots c₀)) (s.2.1.flatMap (renameSlots c₁))
      (F.reword (fun w => w.flatMap (renameSlots c₀)) (List.replicate m ()))).IsFrame m)
    (D : StrandDiagram n) :
    ((ArrowOp.splitWord (s.2.1.flatMap (slots D))).map
        fun p => of K o (U p.1 p.2 (D.fillIn F))).sum =
      fill K o (U (s.2.1.flatMap (renameSlots c₀)) (s.2.1.flatMap (renameSlots c₁))
        (F.reword (fun w => w.flatMap (renameSlots c₀)) (List.replicate m ())))
        (cable K f (ArrowAlgebra.of K D)) := by
  rw [cable_of f D rfl, liftSum, map_sum]
  simp only [fill_of K o hF']
  rw [← sum_liftTo_eq_sum_splitWord hF (List.mem_of_find?_eq_some hs) hfib hne heq D
    fun a b => of K o (U a b (D.fillIn F))]
  refine Finset.sum_congr rfl fun L hL => congrArg (of K o) ?_
  have hL' := (Finset.mem_filter.1 hL).2
  rw [hfill]
  have e : (liftTo f L D).fillIn
      (F.reword (fun w => w.flatMap (renameSlots c₀)) (List.replicate m ())) =
      F.reword (fun w => (w.flatMap (renameSlots c₀)).flatMap (slots (liftTo f L D)))
        (List.replicate D.degree ()) := by
    rw [fillIn, Diagram.reword_reword, degree_liftTo hL']
  rw [e]
  refine (hcongr _ _ _ _ (by rw [strandFrom_reword, hs]; rfl)
    (by rw [fillIn, strandFrom_reword, hs]; rfl) ?_ _ _).symm
  rw [← erase_strandFrom_reword _ _ hs, fillIn, ← erase_strandFrom_reword _ _ hs,
    erase_fillIn_renameSlots hF hs hfib heq hL']

/-- **The unzip of an edge on an inserted element is the inserted cabling.** The slots on the
edge from the stem of `v` to the stem of `v'` get two copies, `c₀` on the inner and `c₁` on the
outer copy of the edge; the other slots are renamed by `c₀ = c₁`. -/
theorem aux_unzip_fill {F : Diagram Unit} (hF : F.IsFrame n) {v v' : ℕ} {w : List Mark}
    (hs : F.strandFrom (End.leg v 0) = some (End.leg v 0, w, End.leg v' 0))
    (hu : EdgeUnzippable v v' F) {f : Fin m → Fin n} {c₀ c₁ : Fin n → Fin m}
    (hfib : ∀ i j, f j = i ↔ j = c₀ i ∨ j = c₁ i)
    (hne : ∀ i : Fin n, Mark.over i.1 ∈ w → c₀ i ≠ c₁ i)
    (heq : ∀ i : Fin n, Mark.over i.1 ∉ w → c₀ i = c₁ i)
    (hF' : (edgeUnzipWith v v' (w.flatMap (renameSlots c₀)) (w.flatMap (renameSlots c₁))
      (F.reword (fun u => u.flatMap (renameSlots c₀)) (List.replicate m ()))).IsFrame m)
    (x : ArrowAlgebra K n) :
    aux K o (Sum.inl (Sum.inr (Sum.inl (End.leg v 0)))) (fill K o F x) =
      fill K o (edgeUnzipWith v v' (w.flatMap (renameSlots c₀)) (w.flatMap (renameSlots c₁))
        (F.reword (fun u => u.flatMap (renameSlots c₀)) (List.replicate m ())))
        (cable K f x) := by
  induction x using ArrowAlgebra.induction_of with
  | h0 => simp
  | hadd a b ha hb => simp only [map_add, ha, hb]
  | hof c D =>
    simp only [map_smul]
    congr 1
    rw [fill_of K o hF, aux_of K o _ (valid_fillIn hF D)]
    have hs' : (D.fillIn F).strandFrom (End.leg v 0) =
        some (End.leg v 0, w.flatMap (slots D), End.leg v' 0) := by
      rw [fillIn, strandFrom_reword, hs]
      rfl
    have hu' : EdgeUnzippable v v' (D.fillIn F) :=
      (edgeUnzippable_reword _ _ (fun u => wenCount_flatMap_slots D u) v v' F).2 hu
    have e : ArrowOp.aux (Sum.inl (Sum.inr (Sum.inl (End.leg v 0)))) (D.fillIn F) =
        (ArrowOp.splitWord (w.flatMap (slots D))).map
          fun p => (1, edgeUnzipWith v v' p.1 p.2 (D.fillIn F)) := by
      simp only [ArrowOp.aux, ArrowOp.unzip, if_true, hs', ArrowOp.unzipFrom_of_leg hs',
        true_and, if_pos hu']
    rw [e, List.map_map]
    refine Eq.trans (congrArg List.sum (List.map_congr_left fun p _ => ?_))
      (sum_splitWord_eq_fill_cable K o hF hs hfib hne heq (edgeUnzipWith v v')
        (fun E w₀ w₁ d => fillIn_edgeUnzipWith E)
        (fun _ _ _ _ h h' e => edgeUnzipWith_congr h h' e v') hF' D)
    simp

/-- **The unzip of a capped edge on an inserted element is the inserted cabling.** -/
theorem aux_discUnzip_fill {F : Diagram Unit} (hF : F.IsFrame n) {v c : ℕ} {w : List Mark}
    (hs : F.strandFrom (End.leg v 0) = some (End.leg v 0, w, End.cap c))
    (hu : DiscUnzippable v c F) {f : Fin m → Fin n} {c₀ c₁ : Fin n → Fin m}
    (hfib : ∀ i j, f j = i ↔ j = c₀ i ∨ j = c₁ i)
    (hne : ∀ i : Fin n, Mark.over i.1 ∈ w → c₀ i ≠ c₁ i)
    (heq : ∀ i : Fin n, Mark.over i.1 ∉ w → c₀ i = c₁ i)
    (hF' : (discUnzipWith v c (w.flatMap (renameSlots c₀)) (w.flatMap (renameSlots c₁))
      (F.reword (fun u => u.flatMap (renameSlots c₀)) (List.replicate m ()))).IsFrame m)
    (x : ArrowAlgebra K n) :
    aux K o (Sum.inl (Sum.inr (Sum.inl (End.leg v 0)))) (fill K o F x) =
      fill K o (discUnzipWith v c (w.flatMap (renameSlots c₀)) (w.flatMap (renameSlots c₁))
        (F.reword (fun u => u.flatMap (renameSlots c₀)) (List.replicate m ())))
        (cable K f x) := by
  induction x using ArrowAlgebra.induction_of with
  | h0 => simp
  | hadd a b ha hb => simp only [map_add, ha, hb]
  | hof k D =>
    simp only [map_smul]
    congr 1
    rw [fill_of K o hF, aux_of K o _ (valid_fillIn hF D)]
    have hs' : (D.fillIn F).strandFrom (End.leg v 0) =
        some (End.leg v 0, w.flatMap (slots D), End.cap c) := by
      rw [fillIn, strandFrom_reword, hs]
      rfl
    have hu' : DiscUnzippable v c (D.fillIn F) := (discUnzippable_reword _ _ v c F).2 hu
    have e : ArrowOp.aux (Sum.inl (Sum.inr (Sum.inl (End.leg v 0)))) (D.fillIn F) =
        (ArrowOp.splitWord (w.flatMap (slots D))).map
          fun p => (1, discUnzipWith v c p.1 p.2 (D.fillIn F)) := by
      simp only [ArrowOp.aux, ArrowOp.unzip, if_true, hs', ArrowOp.unzipFrom_of_cap hs',
        if_pos hu']
    rw [e, List.map_map]
    refine Eq.trans (congrArg List.sum (List.map_congr_left fun p _ => ?_))
      (sum_splitWord_eq_fill_cable K o hF hs hfib hne heq (discUnzipWith v c)
        (fun E w₀ w₁ d => fillIn_discUnzipWith E)
        (fun _ _ _ _ h h' e => discUnzipWith_congr h h' e c) hF' D)
    simp

/-- **The deletion of a long strand on an inserted element is the inserted cabling** along a
map that has as its values the slots off the strand. -/
theorem aux_delete_fill {F : Diagram Unit} (hF : F.IsFrame n) {ε : End} {i₀ j₀ : ℕ}
    {w : List Mark} (hs : F.strandAt ε = some (End.tangle i₀, w, End.tangle j₀))
    {f : Fin m → Fin n} (hf : Function.Injective f)
    (hrange : ∀ i : Fin n, (∃ j, f j = i) ↔ Mark.over i.1 ∉ w)
    (hF' : ((((F.setStrands (F.strands.erase (End.tangle i₀, w, End.tangle j₀))).reword
      (fun u => u.flatMap (slotWord fun i => (collect f i).map fun j => Mark.over j.1))
      (List.replicate m ())).mapEnds (ArrowFlow.cSh i₀ j₀)).setEnds (F.ends - 2)).IsFrame m)
    (x : ArrowAlgebra K n) :
    aux K o (Sum.inl (Sum.inr (Sum.inr ε))) (fill K o F x) =
      fill K o ((((F.setStrands (F.strands.erase (End.tangle i₀, w, End.tangle j₀))).reword
      (fun u => u.flatMap (slotWord fun i => (collect f i).map fun j => Mark.over j.1))
      (List.replicate m ())).mapEnds (ArrowFlow.cSh i₀ j₀)).setEnds (F.ends - 2))
        (cable K f x) := by
  induction x using ArrowAlgebra.induction_of with
  | h0 => simp
  | hadd a b ha hb => simp only [map_add, ha, hb]
  | hof k D =>
    simp only [map_smul]
    congr 1
    rw [fill_of K o hF, aux_of K o _ (valid_fillIn hF D), cable_of f D rfl, liftSum, map_sum]
    simp only [fill_of K o hF']
    set φ : List Mark → List Mark :=
      fun u => u.flatMap (slotWord fun i => (collect f i).map fun j => Mark.over j.1)
    have hsm : (End.tangle i₀, w, End.tangle j₀) ∈ F.strands := List.mem_of_find?_eq_some hs
    have hs' : (D.fillIn F).strandAt ε =
        some (End.tangle i₀, w.flatMap (slots D), End.tangle j₀) := by
      rw [fillIn, strandAt_reword, hs]
      rfl
    have hlen : (w.flatMap (slots D)).length = wenCount (w.flatMap (slots D)) ↔
        ∀ i : Fin n, Mark.over i.1 ∈ w → D.1 i = [] := by
      rw [wenCount, eq_comm, List.count_eq_length]
      constructor
      · intro h i hi
        refine List.eq_nil_iff_forall_not_mem.2 fun z hz => endMark_ne_wen z ?_
        refine (h _ (List.mem_flatMap.2 ⟨_, hi, ?_⟩)).symm
        change endMark z ∈ if h : i.1 < n then _ else []
        rw [dif_pos i.2]
        exact List.mem_map_of_mem hz
      · intro h z hz
        obtain ⟨q, hq, hzq⟩ := List.mem_flatMap.1 hz
        rcases ArrowFlow.mark_cases q with ⟨i, rfl⟩ | ⟨i, rfl⟩ | rfl
        · change z ∈ (if h : i < n then _ else []) at hzq
          by_cases hi : i < n
          · rw [dif_pos hi, h ⟨i, hi⟩ hq] at hzq
            exact absurd hzq List.not_mem_nil
          · rw [dif_neg hi] at hzq
            exact absurd hzq List.not_mem_nil
        · exact absurd hzq List.not_mem_nil
        · exact (List.mem_singleton.1 hzq).symm
    have e : ArrowOp.aux (Sum.inl (Sum.inr (Sum.inr ε))) (D.fillIn F) =
        if (w.flatMap (slots D)).length = wenCount (w.flatMap (slots D))
          then [(1, (D.fillIn F).delete ε)] else [] := by
      simp only [ArrowOp.aux, ArrowOp.delete, hs']
    by_cases hz : ∀ i : Fin n, Mark.over i.1 ∈ w → D.1 i = []
    · rw [e, if_pos (hlen.2 hz)]
      choose str hstr using exists_strand_endOf (D := D) rfl
      choose g hg using fun x => (hrange (str x)).2 fun h =>
        absurd (hstr x) (by rw [hz _ h]; exact List.not_mem_nil)
      have hL : IsLift f g D := fun i z hzi => by
        obtain ⟨x, rfl⟩ := exists_endOf_of_mem rfl hzi
        rw [liftAt_endOf, Option.map_some, hg, eq_of_mem_of_mem D (hstr x) hzi]
      rw [Finset.sum_eq_single_of_mem g (Finset.mem_filter.2 ⟨Finset.mem_univ _, hL⟩)
        fun L hL' hne => absurd (funext fun x => ?_) hne]
      · suffices h : (D.fillIn F).delete ε = (liftTo f g D).fillIn
            ((((F.setStrands (F.strands.erase (End.tangle i₀, w, End.tangle j₀))).reword
      φ
      (List.replicate m ())).mapEnds (ArrowFlow.cSh i₀ j₀)).setEnds (F.ends - 2)) by
          simp [h]
        have hval : ∀ j, (liftTo f g D).1 j = D.1 (f j) := fun j => by
          rw [liftTo_val hL]
          refine List.filter_eq_self.2 fun z hzj => decide_eq_true ?_
          obtain ⟨l, hl, hlj⟩ := Option.map_eq_some_iff.1 (hL _ z hzj)
          rw [hl, hf hlj]
        rw [delete_of_wens (valid_fillIn hF D) hs' (hlen.2 hz), fillIn, fillIn,
          ← erase_strandAt_reword _ _ hs, ← setEnds_reword, ← mapEnds_reword,
          Diagram.reword_reword, degree_liftTo hL]
        refine congrArg (fun X : Diagram Unit =>
          (X.mapEnds (ArrowFlow.cSh i₀ j₀)).setEnds (F.ends - 2))
          (Diagram.reword_congr (fun u _ => ?_) _)
        rw [List.flatMap_assoc]
        refine List.flatMap_congr fun q _ => ?_
        rw [flatMap_slotWord_slotWord (g := collect f)]
        rcases ArrowFlow.mark_cases q with ⟨i, rfl⟩ | ⟨i, rfl⟩ | rfl
        · change (if h : i < n then _ else []) = if h : i < n then _ else []
          by_cases hi : i < n
          · rw [dif_pos hi, dif_pos hi]
            by_cases hm : ∃ j, f j = ⟨i, hi⟩
            · obtain ⟨j, hj⟩ := hm
              rw [← hj, collect_apply hf, List.flatMap_singleton, hval]
            · rw [collect_of_notMem fun j hj => hm ⟨j, hj⟩, List.flatMap_nil,
                hz ⟨i, hi⟩ (not_not.1 fun h => hm ((hrange _).2 h))]
              rfl
          · rw [dif_neg hi, dif_neg hi]
        · rfl
        · rfl
      · have h1 := (Finset.mem_filter.1 hL').2 _ _ (hstr x)
        rw [liftAt_endOf, Option.map_some, Option.some_inj] at h1
        exact hf (h1.trans (hg x).symm)
    · rw [e, if_neg fun h => hz (hlen.1 h), List.map_nil, List.sum_nil, eq_comm]
      refine Finset.sum_eq_zero fun L hL => absurd ?_ hz
      intro i hi
      refine List.eq_nil_iff_forall_not_mem.2 fun z hzi => (hrange i).1 ?_ hi
      obtain ⟨j, -, hj⟩ := Option.map_eq_some_iff.1 ((Finset.mem_filter.1 hL).2 i z hzi)
      exact ⟨j, hj⟩

end ArrowSpace

end WFoamB
