import Canon.Lemmas.WFoam.Symbol.SignChange
import Canon.Lemmas.WFoam.RelSpan.Stable

/-!
# The short relations of arrow diagrams on singular foams

An arrow diagram stands for the singular foam with a positive crossing for every arrow. The
relations of arrow diagrams with two terms hold for these singular foams: equality on a
skeleton, renumbering of the arrows, TC (by OC), RI (by R1ˢ), CP, FR for a head, W², CW and TV
hold exactly, and FR for a tail holds modulo the singular foams with one more singular crossing
(`WFoamB.IsFoamData.altClass_frTail_mem`).
-/

namespace WFoamB

open Diagram

/-- Keeping chords in the two diagrams of a pair that differ by the order of two neighbouring
marks: when not both marks are kept the results are equal; when both are, the marks are still
neighbours and are exchanged. -/
theorem Diagram.kept_reattach_cases {d : Diagram Unit} {x y : Mark} (hxy : x ≠ y)
    (hy : y ∈ d.marks) (S : Finset ℕ) :
    ((ArrowRel.reattach d x y true).mapChords fun _ => true).kept S =
        ((ArrowRel.reattach d x y false).mapChords fun _ => true).kept S ∨
      (Mark.within S x = true ∧ Mark.within S y = true ∧
        Adjacent (Mark.map (rank S) x) (Mark.map (rank S) y)
          (((ArrowRel.reattach d x y true).mapChords fun _ => true).kept S) ∧
        ((ArrowRel.reattach d x y false).mapChords fun _ => true).kept S =
          (((ArrowRel.reattach d x y true).mapChords fun _ => true).kept S).swapMarks
            (Mark.map (rank S) x) (Mark.map (rank S) y)) := by
  have e : ∀ b, (ArrowRel.reattach d x y b).mapChords (fun _ => true) =
      d.reword (fun w => w.flatMap (ArrowFlow.reF x y b)) (d.chords.map fun _ => true) :=
    fun _ => rfl
  rw [e, e]
  by_cases h : Mark.within S x = true ∧ Mark.within S y = true
  · refine Or.inr ⟨h.1, h.2, ?_, ?_⟩
    · refine Adjacent.kept (Or.inl (before_reword_flatMap hy ?_)) h.1 h.2
      rw [ArrowFlow.reF, if_neg hxy.symm, if_pos rfl, if_pos rfl]
    · rw [← kept_swapMarks _ h.1 h.2, swapMarks_reword_flatMap]
      refine congrArg (Diagram.kept · S) (reword_flatMap_congr fun z _ => ?_)
      unfold ArrowFlow.reF
      by_cases h1 : z = x
      · simp [h1]
      · by_cases h2 : z = y
        · simp [h2, hxy.symm]
        · simp [h1, h2]
  · refine Or.inl ?_
    rw [kept_reword_flatMap, kept_reword_flatMap]
    refine reword_flatMap_congr fun z _ => ?_
    unfold ArrowFlow.reF
    by_cases h1 : z = x
    · simp [h1]
    · by_cases h2 : z = y
      · rw [if_neg h1, if_neg h1, if_pos h2, if_pos h2]
        simp only [if_true, Bool.false_eq_true, if_false]
        by_cases hx : Mark.within S x = true
        · have hy' : Mark.within S y = false := Bool.eq_false_iff.2 fun hy' => h ⟨hx, hy'⟩
          rw [Mark.keep_cons_of_within hx, Mark.keep_cons_of_not_within hy',
            Mark.keep_cons_of_not_within hy', Mark.keep_cons_of_within hx, Mark.keep_nil]
        · have hx' : Mark.within S x = false := Bool.eq_false_iff.2 hx
          rw [Mark.keep_cons_of_not_within hx', show Mark.keep S [y, x] =
              Mark.keep S [y] ++ Mark.keep S [x] from Mark.keep_append S [y] [x],
            Mark.keep_cons_of_not_within hx', Mark.keep_nil, List.append_nil]
      · rw [if_neg h1, if_neg h2, if_neg h1, if_neg h2]

/-- A wen moved past a kept arrow end in a diagram is moved past it among the kept chords. -/
theorem Diagram.kept_mapWords_swapAdj {d : Diagram Unit} (hd : d.Valid) {y : Mark}
    (hyw : y ≠ Mark.wen) {S : Finset ℕ} (hy : Mark.within S y = true)
    (hb : Before Mark.wen y d) :
    (d.mapWords (swapAdj Mark.wen y)).kept S =
      (d.kept S).mapWords (swapAdj Mark.wen (Mark.map (rank S) y)) := by
  obtain ⟨w₀, hw₀, hin⟩ := hb
  unfold Diagram.kept
  rw [mapWords_eq_reword, mapWords_eq_reword, reword_reword, reword_reword, chords_reword,
    chords_reword]
  refine reword_congr (fun w hw => ?_) _
  have hnot : ∀ p : List Mark, y ∉ p → Mark.map (rank S) y ∉ Mark.keep S p := fun p hp h => by
    obtain ⟨z, hz, e⟩ := List.mem_map.1 h
    obtain ⟨hz1, hz2⟩ := List.mem_filter.1 hz
    exact hp (Mark.map_rank_inj hz2 hy e ▸ hz1)
  by_cases hyw' : y ∈ w
  · obtain rfl := hd.eq_of_mem_words hw hw₀ hyw hyw'
      (hin.subset (List.mem_cons_of_mem _ List.mem_cons_self))
    obtain ⟨p, q, hpq⟩ := hin
    rw [List.append_assoc, List.cons_append, List.cons_append, List.nil_append] at hpq
    subst hpq
    have hp : y ∉ p := fun h => by
      have h1 := hd.count_le_one hw hyw
      rw [List.count_append, List.count_cons_of_ne (Ne.symm hyw), List.count_cons_self] at h1
      have := List.count_pos_iff.2 h
      omega
    rw [Mark.swapAdj_append_of_not_mem p hp, Mark.keep_append, Mark.keep_append,
      Mark.keep_cons_of_within hy, Mark.keep_cons_of_within (Mark.within_wen S),
      Mark.keep_cons_of_within (Mark.within_wen S), Mark.keep_cons_of_within hy]
    exact (Mark.swapAdj_append_of_not_mem _ (hnot p hp) _).symm
  · rw [ArrowFlow.swapAdj_of_not_mem _ _ _ hyw', ArrowFlow.swapAdj_of_not_mem _ _ _ (hnot w hyw')]

/-- A wen moved past an arrow end that is not kept is not seen by the kept chords. -/
theorem Diagram.kept_mapWords_swapAdj_of_not_within (d : Diagram Unit) {y : Mark} {S : Finset ℕ}
    (hy : Mark.within S y = false) :
    (d.mapWords (swapAdj Mark.wen y)).kept S = d.kept S := by
  unfold Diagram.kept
  rw [mapWords_eq_reword, reword_reword, chords_reword]
  refine reword_congr (fun w _ => ?_) _
  rcases OneArrow.swapAdj_cases Mark.wen y w with ⟨-, e⟩ | ⟨p, r, hw, e⟩
  · rw [e]
  · rw [e, hw, Mark.keep_append, Mark.keep_append, Mark.keep_cons_of_not_within hy,
      Mark.keep_cons_of_within (Mark.within_wen S), Mark.keep_cons_of_within (Mark.within_wen S),
      Mark.keep_cons_of_not_within hy]

variable {κ γ : Type} {M : Diagram Bool → Diagram Bool → Prop}
  {u : κ → Diagram Bool → Diagram Bool} {G : γ → Diagram Bool} {A : Diagram Bool → Prop}
  {K : Type*} [Field K]

/-- Two arrow diagrams whose singular foams have congruent diagrams of kept crossings stand for
the same combination. -/
theorem altClass_positive_eq {d d' : Diagram Unit} (hn : d'.chords.length = d.chords.length)
    (h : ∀ S ⊆ Finset.range d.chords.length,
      classOf M u ((d.mapChords fun _ => true).kept S) =
        classOf M u ((d'.mapChords fun _ => true).kept S)) :
    altClass K M u (d.mapChords fun _ => true) = altClass K M u (d'.mapChords fun _ => true) := by
  have hl : ∀ e : Diagram Unit,
      (e.mapChords fun _ => true).chords.length = e.chords.length := fun e => List.length_map _
  unfold altClass
  rw [hl, hl, hn]
  refine altSum_congr fun S hS => ?_
  unfold keptClass
  rw [h S hS]

/-- Equal arrow diagrams stand for the same combination. -/
theorem IsFoamData.altClass_positive_of_same (h : IsFoamData M u G A) {d d' : Diagram Unit}
    (hd : d.Valid) (hd' : d'.Valid) (hs : Same d d') :
    altClass K M u (d.mapChords fun _ => true) = altClass K M u (d'.mapChords fun _ => true) := by
  refine altClass_positive_eq (congrArg List.length hs.2.2.2.1) fun S _ => ?_
  refine classOf_eq (Cong.of M u (h.same ((hd.mapChords _).kept S) ((hd'.mapChords _).kept S) ?_))
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hs
  exact Same.kept (show Same (d.mapChords fun _ => true) (d'.mapChords fun _ => true) from
    ⟨h1, h2, h3, congrArg (List.map fun _ => true) h4, h5, h6⟩) S

/-- Arrow diagrams that differ by renumbering the arrows stand for the same combination. -/
theorem IsFoamData.altClass_positive_of_rename (h : IsFoamData M u G A) {d : Diagram Unit}
    {f : ℕ → ℕ} (hd : d.Valid) (hd' : (d.mapMarks (Mark.map f)).Valid) :
    altClass K M u ((d.mapMarks (Mark.map f)).mapChords fun _ => true) =
      altClass K M u (d.mapChords fun _ => true) := by
  have e : (d.mapMarks (Mark.map f)).mapChords (fun _ => true) =
      (d.mapChords fun _ => true).relabel f (d.chords.map fun _ => true) := rfl
  have hv := hd'.mapChords fun _ => true
  rw [e] at hv ⊢
  refine altClass_relabel h.orel (hd.mapChords _) hv fun c hc => ?_
  have hlen := (hd.mapChords fun _ => true).lt_relabel hv hc
  rw [show (d.mapChords fun _ => true).chords = d.chords.map fun _ => true from rfl,
    List.length_map] at hc hlen
  rw [show (d.mapChords fun _ => true).chords = d.chords.map fun _ => true from rfl,
    List.getElem?_map, List.getElem?_map, List.getElem?_eq_getElem hc,
    List.getElem?_eq_getElem hlen]

/-- TC: by OC. -/
theorem IsFoamData.altClass_tc (h : IsFoamData M u G A) {d : Diagram Unit} {a b : ℕ}
    (hd : d.Valid) (ha : a < d.chords.length) (hb : b < d.chords.length) (hab : a ≠ b) :
    altClass K M u ((ArrowRel.reattach d (Mark.over a) (Mark.over b) true).mapChords
        fun _ => true) =
      altClass K M u ((ArrowRel.reattach d (Mark.over a) (Mark.over b) false).mapChords
        fun _ => true) := by
  have hne : Mark.over a ≠ Mark.over b := fun e => hab (Sum.inl.inj (Sum.inl.inj e))
  have hv : ∀ β, (ArrowRel.reattach d (Mark.over a) (Mark.over b) β).Valid :=
    ArrowFlow.valid_reattach hd hne (over_ne_wen a) (over_ne_wen b) (hd.mem_marks ha).1
      (hd.mem_marks hb).1
  refine altClass_positive_eq (congrArg List.length
    ((ArrowFlow.fields_bindMarks _ d).2.2.2.2.1.trans
      (ArrowFlow.fields_bindMarks _ d).2.2.2.2.1.symm)) fun S _ => ?_
  rcases kept_reattach_cases hne (hd.mem_marks hb).1 S with e | ⟨hxS, hyS, hadj, e⟩
  · rw [e]
  · have hmem : ∀ {c}, c < d.chords.length → Mark.within S (Mark.over c) = true →
        rank S c ∈ crossings (((ArrowRel.reattach d (Mark.over a) (Mark.over b) true).mapChords
          fun _ => true).kept S) := fun hc hS => List.mem_range.2 <| by
      rw [chords_kept, length_keptAttrs]
      exact rank_lt_rank (of_decide_eq_true hS)
        (hc.trans_eq (List.length_map (fun _ => true) (as := d.chords)).symm)
    exact classOf_eq (Cong.of M u (h.orel _ _ ⟨((hv true).mapChords _).kept S,
      ((hv false).mapChords _).kept S, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨rank S a, hmem ha hxS, rank S b, hmem hb hyS, hadj, e⟩))))))⟩))

/-- RI: by R1ˢ. -/
theorem IsFoamData.altClass_ri (h : IsFoamData M u G A) {d : Diagram Unit} {a : ℕ}
    (hd : d.Valid) (ha : a < d.chords.length) :
    altClass K M u ((ArrowRel.reattach d (Mark.under a) (Mark.over a) true).mapChords
        fun _ => true) =
      altClass K M u ((ArrowRel.reattach d (Mark.under a) (Mark.over a) false).mapChords
        fun _ => true) := by
  have hne : Mark.under a ≠ Mark.over a := (ArrowFlow.over_ne_under a a).symm
  have hv : ∀ β, (ArrowRel.reattach d (Mark.under a) (Mark.over a) β).Valid :=
    ArrowFlow.valid_reattach hd hne (under_ne_wen a) (over_ne_wen a) (hd.mem_marks ha).2
      (hd.mem_marks ha).1
  refine altClass_positive_eq (congrArg List.length
    ((ArrowFlow.fields_bindMarks _ d).2.2.2.2.1.trans
      (ArrowFlow.fields_bindMarks _ d).2.2.2.2.1.symm)) fun S _ => ?_
  rcases kept_reattach_cases hne (hd.mem_marks ha).1 S with e | ⟨hxS, -, hadj, e⟩
  · rw [e]
  · refine classOf_eq (Cong.of M u (h.orel _ _ ⟨((hv true).mapChords _).kept S,
      ((hv false).mapChords _).kept S, Or.inr (Or.inr (Or.inl
        ⟨rank S a, List.mem_range.2 ?_, hadj.symm, ?_⟩))⟩))
    · rw [chords_kept, length_keptAttrs]
      exact rank_lt_rank (of_decide_eq_true hxS)
        (ha.trans_eq (List.length_map (fun _ => true) (as := d.chords)).symm)
    · rw [e, swapMarks_comm]
      rfl

/-- CP: by the move CP. -/
theorem IsFoamData.altClass_cp (h : IsFoamData M u G A) {d : Diagram Unit} {k a : ℕ}
    (hd : d.Valid) (hk : k < d.caps) (ha : a < d.chords.length) :
    altClass K M u ((ArrowRel.cpTerm d k a).mapChords fun _ => true) = 0 := by
  have hv : ((ArrowRel.cpTerm d k a).mapChords fun _ => true).Valid :=
    (ArrowSpace.valid_cpTerm hd hk ha).mapChords _
  have hlen : ((ArrowRel.cpTerm d k a).mapChords fun _ => true).chords.length = d.chords.length :=
    List.length_map _
  refine altClass_eq_zero (c := a) (by rw [hlen]; exact ha) fun S hS => ?_
  have haS : a ∉ S := fun h' => Finset.notMem_erase a _ (hS h')
  have hsub : ∀ i ∈ insert a S, i < d.chords.length := fun i hi => by
    rcases Finset.mem_insert.1 hi with rfl | hi
    · exact ha
    · have h2 := Finset.mem_range.1 (Finset.mem_of_mem_erase (hS hi))
      rwa [hlen] at h2
  have hw : Mark.within (insert a S) (Mark.under a) = true :=
    decide_eq_true (Finset.mem_insert_self a S)
  set X := (ArrowRel.cpTerm d k a).mapChords fun _ => true with hX
  have hn : (X.kept (insert a S)).chords.length = (insert a S).card := by
    rw [chords_kept, length_keptAttrs, hlen, rank_eq_card hsub]
  have hnext : NextTo (Mark.under (rank (insert a S) a)) (End.cap k) (X.kept (insert a S)) := by
    have e : X.kept (insert a S) = insertAt (End.cap k) (Mark.under (rank (insert a S) a))
        (((d.bindMarks fun e => if e = Mark.under a then [] else [e]).mapChords
          fun _ => true).kept (insert a S)) :=
      kept_insertAt ((d.bindMarks fun e => if e = Mark.under a then [] else [e]).mapChords
        fun _ => true) hw (End.cap k)
    rw [e]
    refine nextTo_insertAt ?_
    obtain ⟨s, hs, hs'⟩ := ArrowSpace.exists_strand_cap hd hk
    exact ⟨_, List.mem_map.2 ⟨_, List.mem_map.2 ⟨s, hs, rfl⟩, rfl⟩, hs'⟩
  have heq : (X.kept (insert a S)).removeChords [rank (insert a S) a] = X.kept S := by
    rw [removeChords_eq_kept (hv.kept _), hn, kept_kept]
    refine kept_congr hv fun i _ => ?_
    simp only [keptOf, Finset.mem_filter, Finset.mem_range, List.mem_singleton, Finset.mem_insert]
    constructor
    · rintro ⟨rfl | hi, -, hia⟩
      exacts [absurd rfl hia, hi]
    · intro hi
      refine ⟨Or.inr hi, ?_, fun e => haS (rank_injOn (insert a S) (Finset.mem_insert_of_mem hi)
        (Finset.mem_insert_self a S) e ▸ hi)⟩
      rw [← Finset.mem_range, ← image_rank_eq_range]
      exact Finset.mem_image_of_mem _ (Finset.mem_insert_of_mem hi)
  exact Cong.of M u (h.orel _ _ ⟨hv.kept _, hv.kept S,
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨rank (insert a S) a, List.mem_range.2 (by
        rw [hn, ← Finset.mem_range, ← image_rank_eq_range]
        exact Finset.mem_image_of_mem _ (Finset.mem_insert_self a S)),
        k, List.mem_range.2 hk, hnext, heq.symm⟩))))))⟩)

/-- W². -/
theorem altClass_w2 {d : Diagram Unit} (hd : d.Valid) :
    altClass K WRel u (d.mapChords fun _ => true) =
      altClass K WRel u ((d.mapWords dropWens).mapChords fun _ => true) :=
  altClass_positive_eq rfl fun S _ =>
    classOf_eq (cong_kept_mapWords_dropWens (hd.mapChords fun _ => true) S)

variable (hW : ∀ a b, WRel a b → M a b)
include hW

/-- FR for a head. -/
theorem altClass_frHead {d : Diagram Unit} {c : ℕ} (hd : d.Valid) (hc : c < d.chords.length) :
    altClass K M u (d.mapChords fun _ => true) =
      altClass K M u ((d.mapWords (swapAdj Mark.wen (Mark.under c))).mapChords fun _ => true) := by
  have hv := ArrowFlow.valid_mapWords_swapAdj hd Mark.wen (Mark.under c)
  refine altClass_positive_eq rfl fun S _ => ?_
  by_cases hb : Before Mark.wen (Mark.under c) d
  · rw [kept_mapChords, kept_mapChords]
    by_cases hS : c ∈ S
    · rw [kept_mapWords_swapAdj hd (under_ne_wen c) (decide_eq_true hS) hb]
      refine classOf_eq (Cong.of M u (hW _ _ (Or.inr ⟨(hd.kept S).mapChords _, ?_, Or.inl
        ⟨rank S c, List.mem_range.2 ?_, Or.inl rfl⟩⟩)))
      · rw [← kept_mapWords_swapAdj hd (under_ne_wen c) (decide_eq_true hS) hb]
        exact (hv.kept S).mapChords _
      · rw [show ∀ e : Diagram Unit, (e.mapChords fun _ => true).chords.length = e.chords.length
          from fun e => List.length_map _, chords_kept, length_keptAttrs]
        exact rank_lt_rank hS hc
    · rw [kept_mapWords_swapAdj_of_not_within d (y := Mark.under c) (decide_eq_false hS)]
  · rw [mapWords_eq_self fun w hw => ?_]
    rcases OneArrow.swapAdj_cases Mark.wen (Mark.under c) w with ⟨-, e⟩ | ⟨p, r, rfl, -⟩
    · exact e
    · exact absurd ⟨_, hw, p, r, by simp⟩ hb

/-- CW. -/
theorem altClass_cw {d : Diagram Unit} {k : ℕ} (hd : d.Valid) (hk : k < d.caps)
    (hn : NextTo Mark.wen (End.cap k) d) (hv : (dropAt (End.cap k) d).Valid) :
    altClass K M u (d.mapChords fun _ => true) =
      altClass K M u ((dropAt (End.cap k) d).mapChords fun _ => true) :=
  altClass_positive_eq rfl fun S _ =>
    classOf_eq (Cong.of M u (hW _ _ (Or.inr ⟨(hd.mapChords _).kept S, (hv.mapChords _).kept S,
      Or.inr (Or.inr (Or.inl (kept_moveCW (hd.mapChords _)
        ⟨k, List.mem_range.2 hk, hn, rfl⟩ S)))⟩)))

/-- TV. -/
theorem altClass_tv {d : Diagram Unit} {v : ℕ} (hd : d.Valid) (hv : v < d.vertices.length)
    (h0 : NextTo Mark.wen (End.leg v 0) d)
    (h1 : NextTo Mark.wen (End.leg v 1) (dropAt (End.leg v 0) d))
    (h2 : NextTo Mark.wen (End.leg v 2) (dropAt (End.leg v 1) (dropAt (End.leg v 0) d)))
    (hd' : ((dropAt (End.leg v 2) (dropAt (End.leg v 1) (dropAt (End.leg v 0) d))).setVertices
      (d.vertices.modify v not)).Valid) :
    altClass K M u (d.mapChords fun _ => true) =
      altClass K M u (((dropAt (End.leg v 2) (dropAt (End.leg v 1)
        (dropAt (End.leg v 0) d))).setVertices (d.vertices.modify v not)).mapChords
          fun _ => true) :=
  altClass_positive_eq rfl fun S _ => by
    have e1 : ∀ (ε : End) (x : Diagram Unit), dropAt ε (x.mapChords fun _ => true) =
        (dropAt ε x).mapChords fun _ => true := fun _ _ => rfl
    have e2 : ∀ (vs : List Bool) (x : Diagram Unit),
        (x.mapChords fun _ => true).setVertices vs = (x.setVertices vs).mapChords fun _ => true :=
      fun _ _ => rfl
    have hmove : MoveTV (d.mapChords fun _ => true) (((dropAt (End.leg v 2) (dropAt (End.leg v 1)
        (dropAt (End.leg v 0) d))).setVertices (d.vertices.modify v not)).mapChords
          fun _ => true) := by
      refine ⟨v, List.mem_range.2 hv, h0, ?_, ?_, ?_⟩
      · rw [e1]; exact h1
      · rw [e1, e1]; exact h2
      · rw [e1, e1, e1, show (d.mapChords fun _ => true).vertices = d.vertices from rfl, e2]
    exact classOf_eq (Cong.of M u (hW _ _ (Or.inr ⟨(hd.mapChords _).kept S,
      (hd'.mapChords _).kept S, Or.inr (Or.inr (Or.inr (kept_moveTV (hd.mapChords _) hmove S)))⟩)))

/-- FR for a tail, modulo the singular foams with one more singular crossing. -/
theorem IsFoamData.altClass_frTail_mem (h : IsFoamData M u G A) {d : Diagram Unit} {c : ℕ}
    (hd : d.Valid) (hA : A (d.mapChords fun _ => true)) (hc : c < d.chords.length)
    (hb : Before Mark.wen (Mark.over c) d) :
    altClass K M u (d.mapChords fun _ => true) +
        altClass K M u ((d.mapWords (swapAdj Mark.wen (Mark.over c))).mapChords fun _ => true) ∈
      singPart K M u A (d.chords.length + 1) := by
  set e := (d.mapWords (swapAdj Mark.wen (Mark.over c))).mapChords fun _ => true with he
  have hv : e.Valid := (ArrowFlow.valid_mapWords_swapAdj hd _ _).mapChords _
  have hlen : e.chords.length = d.chords.length := List.length_map _
  have hAe : A e := h.adm_mono _ _ hA fun hw => by
    rw [he] at hw
    exact (ArrowFlow.marks_mapWords_perm (fun w => swapAdj_perm _ _ w) d).mem_iff.1 hw
  have e1 : altClass K M u (d.mapChords fun _ => true) =
      altClass K M u (e.modifyChord not c) := by
    unfold altClass
    rw [show (e.modifyChord not c).chords.length = (d.mapChords fun _ => true).chords.length from
      (List.length_modify ..).trans rfl]
    refine altSum_congr fun S _ => ?_
    unfold keptClass
    by_cases hS : c ∈ S
    · rw [kept_modifyChord _ _ hS, he, kept_mapChords, kept_mapChords,
        kept_mapWords_swapAdj hd (over_ne_wen c) (decide_eq_true hS) hb]
      have hb' : Before Mark.wen (Mark.over (rank S c)) ((d.kept S).mapChords fun _ => true) :=
        hb.kept (Mark.within_wen S) (decide_eq_true hS)
      have hv' : ((((d.kept S).mapWords (swapAdj Mark.wen (Mark.over (rank S c)))).mapChords
          fun _ => true).modifyChord not (rank S c)).Valid :=
        ((ArrowFlow.valid_mapWords_swapAdj (hd.kept S) _ _).mapChords _).modifyChord _ _
      refine congrArg (fun x => Finsupp.single x (1 : K)) (classOf_eq (Cong.of M u
        (hW _ _ (Or.inr ⟨(hd.kept S).mapChords _, hv', Or.inl
          ⟨rank S c, List.mem_range.2 ?_, Or.inr ⟨hb', rfl⟩⟩⟩))))
      rw [show ((d.kept S).mapChords fun _ => true).chords.length = (d.kept S).chords.length
        from List.length_map _, chords_kept, length_keptAttrs]
      exact rank_lt_rank hS hc
    · rw [kept_modifyChord_of_notMem _ _ hS, he, kept_mapChords, kept_mapChords,
        kept_mapWords_swapAdj_of_not_within d (y := Mark.over c) (decide_eq_false hS)]
  rw [e1, add_comm (altClass K M u (e.modifyChord not c)), ← hlen]
  exact h.altClass_add_modifyChord_mem (K := K) hv hAe (hc.trans_eq hlen.symm)

end WFoamB
