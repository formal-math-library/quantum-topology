import Canon.Lemmas.WFoam.Symbol.SkeletonClass
import Canon.Lemmas.WFoam.ArrowCoproductRel

/-!
# Renumbering the crossings of a singular foam

Two valid foam diagrams that differ by a renumbering of their crossings, the signs carried along,
are congruent (`WFoamB.cong_relabel`), and so are their diagrams of some of the crossings. Hence
they stand for the same combination of foams when all crossings, or all of a set of crossings
and of its image, are made singular (`WFoamB.altSum_keptClass_relabel`,
`WFoamB.altClass_relabel`).
-/

namespace WFoamB

open Diagram

namespace Diagram

variable {σ : Type}

/-- The diagram with every chord renamed by `f` and with the attributes `l`. -/
def relabel (f : ℕ → ℕ) (l : List σ) (d : Diagram σ) : Diagram σ :=
  d.reword (fun w => w.map (Mark.map f)) l

/-- A renaming of the chords of a valid diagram that gives a valid diagram separates the
chords. -/
theorem Valid.injOn_relabel {d : Diagram σ} (hd : d.Valid) {f : ℕ → ℕ} {l : List σ}
    (h : (d.relabel f l).Valid) : Set.InjOn f ↑(Finset.range d.chords.length) := by
  intro a ha b hb he
  have hm : (d.relabel f l).marks = d.marks.map (Mark.map f) := marks_mapMarks _ d
  have hnd : ((d.marks.filter fun x => x ≠ Mark.wen).map (Mark.map f)).Nodup := by
    rw [← filter_ne_wen_map, ← hm]
    exact h.2.nodup_iff.2 (nodup_flatMap_passages List.nodup_range)
  have hmem : ∀ {c}, c ∈ (↑(Finset.range d.chords.length) : Set ℕ) →
      Mark.over c ∈ d.marks.filter fun x => x ≠ Mark.wen := fun hc =>
    List.mem_filter.2 ⟨(hd.mem_marks (Finset.mem_range.1 (Finset.mem_coe.1 hc))).1,
      decide_eq_true (over_ne_wen _)⟩
  have e := List.inj_on_of_nodup_map hnd (hmem ha) (hmem hb) (congrArg Mark.over he)
  exact Sum.inl.inj (Sum.inl.inj e)

/-- A renaming of the chords that gives a valid diagram has as many attributes as there are
chords. -/
theorem Valid.length_relabel {d : Diagram σ} (hd : d.Valid) {f : ℕ → ℕ} {l : List σ}
    (h : (d.relabel f l).Valid) : l.length = d.chords.length := by
  have h1 := HasChords.length_filter h.2
  rw [show (d.relabel f l).marks = d.marks.map (Mark.map f) from marks_mapMarks _ d,
    filter_ne_wen_map, List.length_map, HasChords.length_filter hd.2] at h1
  change 2 * d.chords.length = 2 * l.length at h1
  omega

/-- A renaming of the chords that gives a valid diagram sends chords to chords. -/
theorem Valid.lt_relabel {d : Diagram σ} (hd : d.Valid) {f : ℕ → ℕ} {l : List σ}
    (h : (d.relabel f l).Valid) {c : ℕ} (hc : c < d.chords.length) :
    f c < d.chords.length := by
  rw [← hd.length_relabel h]
  refine h.chord_lt (x := Mark.over (f c)) ?_ rfl
  rw [show (d.relabel f l).marks = d.marks.map (Mark.map f) from marks_mapMarks _ d]
  exact List.mem_map.2 ⟨Mark.over c, (hd.mem_marks hc).1, rfl⟩

/-- A renaming of the chords that fixes all chords and their attributes changes nothing. -/
theorem relabel_eq_self {d : Diagram σ} (hd : d.Valid) {f : ℕ → ℕ}
    (hf : ∀ c < d.chords.length, f c = c) : d.relabel f d.chords = d := by
  have h : d.mapWords (fun w => w.map (Mark.map f)) = d :=
    mapWords_eq_self fun w hw => by
      conv_rhs => rw [← List.map_id w]
      refine List.map_congr_left fun x hx => ?_
      rcases hd.mark_lt (mem_marks_of_mem_words hw hx) with rfl | ⟨c, hc, rfl | rfl⟩
      · rfl
      · exact congrArg Mark.over (hf c hc)
      · exact congrArg Mark.under (hf c hc)
  unfold relabel
  rw [reword_eq, h]
  rfl

/-- The attributes after the exchange of two chords. -/
theorem getElem?_filterMap_swap {a b : ℕ} {l : List σ} (ha : a < l.length) (hb : b < l.length)
    (i : ℕ) :
    ((List.range l.length).filterMap
      fun i => l[if i = a then b else if i = b then a else i]?)[i]? =
      l[if i = a then b else if i = b then a else i]? := by
  have hlt : ∀ k, (if k = a then b else if k = b then a else k) < l.length ↔ k < l.length := by
    intro k
    split_ifs with h1 h2
    · subst h1; exact iff_of_true hb ha
    · subst h2; exact iff_of_true ha hb
    · exact Iff.rfl
  have h1 : ((List.range l.length).filterMap
      fun i => l[if i = a then b else if i = b then a else i]?) =
      List.ofFn fun i : Fin l.length =>
        l[if i.1 = a then b else if i.1 = b then a else i.1]'((hlt i.1).2 i.2) := by
    rw [List.ofFn_eq_map, ← List.filterMap_eq_map, ← List.map_coe_finRange_eq_range,
      List.filterMap_map]
    refine List.filterMap_congr fun k _ => ?_
    exact List.getElem?_eq_getElem ((hlt k.1).2 k.2)
  rw [h1, List.getElem?_ofFn]
  by_cases hi : i < l.length
  · rw [dif_pos hi, List.getElem?_eq_getElem ((hlt i).2 hi)]
  · rw [dif_neg hi, List.getElem?_eq_none (Nat.le_of_not_lt (mt (hlt i).1 hi))]

/-- Exchanging two attributes keeps their number. -/
theorem length_filterMap_swap {a b : ℕ} {l : List σ} (ha : a < l.length) (hb : b < l.length) :
    ((List.range l.length).filterMap
      fun i => l[if i = a then b else if i = b then a else i]?).length = l.length := by
  refine le_antisymm ((List.length_filterMap_le _ _).trans_eq List.length_range)
    (Nat.le_of_not_lt fun h => ?_)
  have h1 := getElem?_filterMap_swap ha hb ((List.range l.length).filterMap
    fun i => l[if i = a then b else if i = b then a else i]?).length
  rw [List.getElem?_eq_none le_rfl, eq_comm, List.getElem?_eq_none_iff] at h1
  revert h1
  split_ifs <;> omega

/-- Exchanging two chords of a valid diagram gives a valid diagram. -/
theorem Valid.swapChords {d : Diagram σ} (hd : d.Valid) {a b : ℕ} (ha : a < d.chords.length)
    (hb : b < d.chords.length) : (d.swapChords a b).Valid := by
  have hlen : (d.swapChords a b).chords.length = d.chords.length :=
    length_filterMap_swap ha hb
  have he : (fun c => if c = a then b else if c = b then a else c) = ⇑(Equiv.swap a b) :=
    funext fun c => (Equiv.swap_apply_def a b c).symm
  have hm : (d.swapChords a b).marks = d.marks.map (Mark.map (Equiv.swap a b)) := by
    unfold Diagram.swapChords
    rw [he]
    exact marks_mapMarks _ d
  refine ⟨?_, ?_⟩
  · have h : (d.swapChords a b).strandEnds = d.strandEnds := by
      unfold strandEnds Diagram.swapChords mapMarks setChords setStrands setLoops
      simp only [strands_mk, List.flatMap_map]
    rw [h]
    exact hd.1
  · rw [hm, filter_ne_wen_map, hlen]
    refine (hd.2.map _).trans ?_
    rw [List.map_flatMap]
    refine (List.Perm.of_eq ?_).trans (List.Perm.flatMap_right
      (fun c => [Mark.over c, Mark.under c]) (?_ :
        ((List.range d.chords.length).map (Equiv.swap a b)).Perm (List.range d.chords.length)))
    · rw [List.flatMap_map]
      rfl
    · refine (List.perm_ext_iff_of_nodup (List.nodup_range.map (Equiv.swap a b).injective)
        List.nodup_range).2 fun k => ?_
      rw [List.mem_map, List.mem_range]
      constructor
      · rintro ⟨c, hc, rfl⟩
        rw [List.mem_range] at hc
        rw [Equiv.swap_apply_def]
        split_ifs <;> assumption
      · intro hk
        refine ⟨Equiv.swap a b k, List.mem_range.2 ?_, Equiv.swap_apply_self a b k⟩
        rw [Equiv.swap_apply_def]
        split_ifs <;> assumption

/-- Exchanging two chords of a renamed diagram is a renaming. -/
theorem swapChords_relabel (d : Diagram σ) (f : ℕ → ℕ) (l : List σ) (a b : ℕ) :
    (d.relabel f l).swapChords a b =
      d.relabel (fun c => if f c = a then b else if f c = b then a else f c)
        ((List.range l.length).filterMap
          fun i => l[if i = a then b else if i = b then a else i]?) := by
  change ((d.relabel f l).reword (fun w => w.map _) _) = _
  unfold relabel
  rw [reword_reword]
  refine reword_congr (fun w _ => ?_) _
  rw [List.map_map]
  exact List.map_congr_left fun x _ => Mark.map_map_eq _ _ x

end Diagram

variable {κ : Type} {M : Diagram Bool → Diagram Bool → Prop}
  {u : κ → Diagram Bool → Diagram Bool}

/-- Renumbering the crossings of a valid diagram, the signs carried along, gives a congruent
diagram. -/
theorem cong_relabel (hM : ∀ a b, ORel a b → M a b) {d : Diagram Bool} (hd : d.Valid)
    {f : ℕ → ℕ} {l : List Bool} (h' : (d.relabel f l).Valid)
    (hl : ∀ c < d.chords.length, l[f c]? = d.chords[c]?) : Cong M u d (d.relabel f l) := by
  suffices H : ∀ (j : ℕ) (f : ℕ → ℕ) (l : List Bool), (∀ c, c + j < d.chords.length → f c = c) →
      (d.relabel f l).Valid → (∀ c < d.chords.length, l[f c]? = d.chords[c]?) →
      Cong M u d (d.relabel f l) from
    H d.chords.length f l (fun c hc => absurd hc (by omega)) h' hl
  intro j
  induction j with
  | zero =>
    intro f l hf hv hl
    have e : l = d.chords := by
      refine List.ext_getElem? fun c => ?_
      by_cases hc : c < d.chords.length
      · conv_lhs => rw [← hf c hc]
        exact hl c hc
      · rw [List.getElem?_eq_none (by rw [hd.length_relabel hv]; omega),
          List.getElem?_eq_none (Nat.le_of_not_lt hc)]
    subst e
    rw [relabel_eq_self hd hf]
    exact Cong.refl M u d
  | succ j ih =>
    intro f l hf hv hl
    by_cases hn : d.chords.length ≤ j
    · exact ih f l (fun c hc => by omega) hv hl
    obtain ⟨a, ha⟩ : ∃ a, a + (j + 1) = d.chords.length := ⟨_, Nat.sub_add_cancel (by omega)⟩
    have hlen := hd.length_relabel hv
    have hal : a < l.length := by omega
    have hbl : f a < l.length := by rw [hlen]; exact hd.lt_relabel hv (by omega)
    have hv' : ((d.relabel f l).swapChords a (f a)).Valid := hv.swapChords hal hbl
    have hstep : Cong M u (d.relabel f l) ((d.relabel f l).swapChords a (f a)) :=
      Cong.of M u (hM _ _ ⟨hv, hv', Or.inr (Or.inl
        ⟨a, List.mem_range.2 hal, f a, List.mem_range.2 hbl, rfl⟩)⟩)
    rw [swapChords_relabel] at hv' hstep
    refine (ih _ _ (fun c hc => ?_) hv' fun c hc => ?_).trans M u (hstep.symm M u)
    · by_cases hca : c = a
      · subst hca
        by_cases h : f c = c
        · rw [if_pos h, h]
        · rw [if_neg h, if_pos rfl]
      · have hfc : f c = c := hf c (by omega)
        rw [hfc, if_neg hca, if_neg fun he => hca ?_]
        exact hd.injOn_relabel hv (Finset.mem_coe.2 (Finset.mem_range.2 (by omega)))
          (Finset.mem_coe.2 (Finset.mem_range.2 (by omega))) (hfc.trans he)
    · have hsw : ∀ i : ℕ, (if (if i = a then f a else if i = f a then a else i) = a then f a
          else if (if i = a then f a else if i = f a then a else i) = f a then a
          else (if i = a then f a else if i = f a then a else i)) = i := by
        intro i
        split_ifs <;> omega
      rw [getElem?_filterMap_swap hal hbl, hsw, hl c hc]

/-- The diagrams of corresponding sets of crossings of a renumbered diagram and of the diagram
are congruent. -/
theorem classOf_kept_relabel (hM : ∀ a b, ORel a b → M a b) {d : Diagram Bool} (hd : d.Valid)
    {f : ℕ → ℕ} {l : List Bool} (h' : (d.relabel f l).Valid)
    (hl : ∀ c < d.chords.length, l[f c]? = d.chords[c]?) {S : Finset ℕ}
    (hS : S ⊆ Finset.range d.chords.length) :
    classOf M u ((d.relabel f l).kept (S.image f)) = classOf M u (d.kept S) := by
  obtain ⟨g, hg⟩ : ∃ g : ℕ → ℕ, ∀ c ∈ S, g (rank S c) = rank (S.image f) (f c) :=
    ⟨fun k => rank (S.image f) (f (Function.invFunOn (rank S) (↑S) k)), fun c hc =>
      congrArg (fun x => rank (S.image f) (f x))
        ((rank_injOn S).leftInvOn_invFunOn (Finset.mem_coe.2 hc))⟩
  have hmemiff : ∀ c < d.chords.length, f c ∈ S.image f ↔ c ∈ S := fun c hc => by
    rw [Finset.mem_image]
    refine ⟨fun ⟨x, hx, he⟩ => ?_, fun h => ⟨c, h, rfl⟩⟩
    rw [← hd.injOn_relabel h' (Finset.mem_coe.2 (hS hx))
      (Finset.mem_coe.2 (Finset.mem_range.2 hc)) he]
    exact hx
  have hk : (d.relabel f l).kept (S.image f) =
      (d.kept S).relabel g (keptAttrs (S.image f) l) := by
    unfold kept relabel
    rw [reword_reword, reword_reword]
    refine reword_congr (fun w hw => ?_) _
    unfold Mark.keep
    rw [List.filter_map, List.map_map, List.map_map]
    have h1 : w.filter (Mark.within (S.image f) ∘ Mark.map f) = w.filter (Mark.within S) := by
      refine List.filter_congr fun x hx => ?_
      rcases hd.mark_lt (mem_marks_of_mem_words hw hx) with rfl | ⟨c, hc, rfl | rfl⟩
      · rfl
      · exact decide_eq_decide.2 (hmemiff c hc)
      · exact decide_eq_decide.2 (hmemiff c hc)
    rw [h1]
    refine List.map_congr_left fun x hx => ?_
    obtain ⟨hx', hxS⟩ := List.mem_filter.1 hx
    rcases hd.mark_lt (mem_marks_of_mem_words hw hx') with rfl | ⟨c, hc, rfl | rfl⟩
    · rfl
    · exact congrArg Mark.over (hg c (of_decide_eq_true hxS)).symm
    · exact congrArg Mark.under (hg c (of_decide_eq_true hxS)).symm
  refine (classOf_eq ?_).symm
  rw [hk]
  refine cong_relabel hM (hd.kept S) (hk ▸ h'.kept _) fun k hk' => ?_
  rw [chords_kept, length_keptAttrs,
    rank_eq_card fun i hi => Finset.mem_range.1 (hS hi)] at hk'
  obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1
    ((image_rank_eq_range S).symm ▸ Finset.mem_range.2 hk')
  have hc' := Finset.mem_range.1 (hS hc)
  rw [chords_kept, hg c hc, getElem?_keptAttrs (Finset.mem_image_of_mem f hc) ?_,
    getElem?_keptAttrs hc hc', hl c hc']
  rw [hd.length_relabel h']
  exact hd.lt_relabel h' hc'

variable {K : Type*} [Field K]

/-- The alternating sums over corresponding sets of crossings of a renumbered diagram and of the
diagram agree. -/
theorem altSum_keptClass_relabel (hM : ∀ a b, ORel a b → M a b) {d : Diagram Bool}
    (hd : d.Valid) {f : ℕ → ℕ} {l : List Bool} (h' : (d.relabel f l).Valid)
    (hl : ∀ c < d.chords.length, l[f c]? = d.chords[c]?) {T : Finset ℕ}
    (hT : T ⊆ Finset.range d.chords.length) :
    altSum K (keptClass K M u (d.relabel f l)) (T.image f) = altSum K (keptClass K M u d) T := by
  rw [altSum_image _ ((hd.injOn_relabel h').mono (Finset.coe_subset.2 hT))]
  refine altSum_congr fun S hS => ?_
  unfold keptClass
  rw [classOf_kept_relabel hM hd h' hl (hS.trans hT)]

/-- A renumbering of the crossings does not change the singular foam. -/
theorem altClass_relabel (hM : ∀ a b, ORel a b → M a b) {d : Diagram Bool} (hd : d.Valid)
    {f : ℕ → ℕ} {l : List Bool} (h' : (d.relabel f l).Valid)
    (hl : ∀ c < d.chords.length, l[f c]? = d.chords[c]?) :
    altClass K M u (d.relabel f l) = altClass K M u d := by
  have himg : (Finset.range d.chords.length).image f = Finset.range d.chords.length :=
    Finset.eq_of_subset_of_card_le
      (Finset.image_subset_iff.2 fun c hc =>
        Finset.mem_range.2 (hd.lt_relabel h' (Finset.mem_range.1 hc)))
      (Finset.card_image_of_injOn (hd.injOn_relabel h')).ge
  conv_rhs => rw [altClass, ← altSum_keptClass_relabel hM hd h' hl le_rfl, himg]
  rw [altClass, show (d.relabel f l).chords.length = d.chords.length from hd.length_relabel h']

end WFoamB
