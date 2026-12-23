import Canon.Lemmas.Checks.StrandDiagrams
import Canon.Lemmas.Links3.Proofs.StrandChord.FourTermWords
import Canon.Other.Proofs.FiniteType.ChordOperations

/-!
# Liftings of the two kinds of chord diagrams on strands

A lifting of a chord diagram along a map of strands moves every end to a strand over its strand.

## Main results

* `Published3.Links.StrandWord.map_lifts`: the liftings of a chord word are those of its official
  diagram.
-/

namespace Published3.Links.StrandWord

open Finset StrandChord StrandChord.Diagram Canon.FiniteType

variable {ι κ α β : Type*} [DecidableEq ι] [DecidableEq κ] [Fintype κ] [DecidableEq α] {m n : ℕ}
  {f : κ → ι}

/-- The number of ways to lift a list of ends. -/
theorem card_liftEnds (L : List (ι × β)) : (liftEnds f L).card =
    (L.map fun p => (univ.filter fun j => f j = p.1).card).prod := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    obtain ⟨s, a⟩ := p
    simp only [liftEnds, Multiset.card_bind, Function.comp_def, Multiset.card_map,
      Multiset.map_const', Multiset.sum_replicate, List.map_cons, List.prod_cons, ← ih, smul_eq_mul]
    exact mul_comm _ _

/-- A choice of strands lifts a list of ends. -/
theorem mem_liftEnds {l : List β} {t : β → ι} {r : κ → β → Bool}
    (h : ∀ z ∈ l, ∃ j, f j = t z ∧ ∀ j', r j' z = true ↔ j' = j) :
    (fun j => l.filter (r j)) ∈ liftEnds f (l.map fun z => (t z, z)) := by
  induction l with
  | nil => exact Multiset.mem_singleton_self _
  | cons z l ih =>
    obtain ⟨j, hj, h'⟩ := h z (.head _)
    refine Multiset.mem_bind.2 ⟨_, ih fun z hz => h z (.tail _ hz), Multiset.mem_map.2
      ⟨j, mem_filter.2 ⟨mem_univ j, hj⟩, funext fun j' => ?_⟩⟩
    by_cases hj' : j' = j
    · subst hj'
      simp [(h' _).2 rfl]
    · simp [hj', h']

variable {w : Fin m → List α} {f : κ → Fin m} {S : Finset (Sym2 (κ × ℕ))}

/-- The ends of a family of words, listed strand by strand. -/
def endList (w : Fin m → List α) : List (Fin m × ℕ) :=
  (List.finRange m).flatMap fun s => (List.range (w s).length).map fun k => (s, k)

omit [DecidableEq α] in
theorem mem_endList {z : Fin m × ℕ} : z ∈ endList w ↔ z ∈ ends w := by
  obtain ⟨i, k⟩ := z
  simp [endList, mem_ends, letter, ← Option.isSome_iff_exists]

omit [DecidableEq α] in
/-- On every strand the ends are listed by their heights. -/
theorem pairwise_endList :
    (endList w).Pairwise fun z z' => z.1 < z'.1 ∨ z.1 = z'.1 ∧ z.2 < z'.2 := by
  rw [endList, List.pairwise_flatMap]
  refine ⟨fun i _ => List.pairwise_map.2 (List.pairwise_lt_range.imp fun h => .inr ⟨rfl, h⟩),
    (List.pairwise_lt_finRange m).imp fun h x hx y hy => ?_⟩
  obtain ⟨k, -, rfl⟩ := List.mem_map.1 hx
  obtain ⟨l, -, rfl⟩ := List.mem_map.1 hy
  exact .inl h

omit [DecidableEq α] in
theorem nodup_endList : (endList w).Nodup :=
  pairwise_endList.imp fun h h' => by subst h'; simp at h

/-- Two end points of a set of chords over `T` are joined when the ends under them are. -/
theorem mk_mem_rawLifts_iff {T : Finset (Sym2 (ι × ℕ))} (hT : Raw.IsValid T)
    {S : Finset (Sym2 (κ × ℕ))} {g : κ → ι} (hS : S ∈ rawLifts (fun j => some (g j)) T)
    {x y : κ × ℕ} : s(x, y) ∈ S ↔
      x ∈ Raw.points S ∧ y ∈ Raw.points S ∧ s((g x.1, x.2), (g y.1, y.2)) ∈ T := by
  have key (c : Sym2 (κ × ℕ)) : c.map (Prod.map (fun j => some (g j)) id) =
      (c.map fun x => (g x.1, x.2)).map (Prod.map some id) := by
    rw [Sym2.map_map]
    rfl
  constructor
  · intro h
    obtain ⟨d, hd, h'⟩ := exists_of_mem_rawLifts _ hS h
    obtain rfl := map_some_id_injective (h'.trans (key _))
    exact ⟨Raw.mem_points.2 ⟨_, h, Sym2.mem_mk_left x y⟩, Raw.mem_points.2
      ⟨_, h, Sym2.mem_mk_right x y⟩, hd⟩
  · rintro ⟨hx, hy, h⟩
    obtain ⟨c, hc, h'⟩ := exists_over_of_mem _ hS h
    have hinj := injOn_points_of_mem_rawLifts _ hT hS
    induction c using Sym2.ind with
    | _ u v =>
      have hu := Raw.mem_points.2 ⟨_, hc, Sym2.mem_mk_left u v⟩
      have hv := Raw.mem_points.2 ⟨_, hc, Sym2.mem_mk_right u v⟩
      rcases Sym2.eq_iff.1 h' with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hinj hu hx h1 ▸ hinj hv hy h2 ▸ hc
      · exact Sym2.eq_swap ▸ hinj hu hy h1 ▸ hinj hv hx h2 ▸ hc

/-- An end has exactly one lift in a set of chords over the chords of a family of words. -/
theorem exists_strand (hw : ∀ a, ∑ i, (w i).count a = 2)
    (hS : S ∈ rawLifts (fun j => some (f j)) (chords w)) {z : Fin m × ℕ} (hz : z ∈ ends w) :
    ∃ j, f j = z.1 ∧ ∀ j', (f j' = z.1 ∧ (j', z.2) ∈ Raw.points S) ↔ j' = j := by
  have hT := isValid_chords fun _ a _ => hw a
  rw [← points_chords fun _ a _ => hw a, Raw.mem_points] at hz
  obtain ⟨d, hd, hz⟩ := hz
  obtain ⟨c, hc, h⟩ := exists_over_of_mem _ hS hd
  obtain ⟨⟨j, k⟩, hu, h'⟩ := Sym2.mem_map.1 (h ▸ Sym2.mem_map.2 ⟨z, hz, rfl⟩)
  obtain ⟨i, l⟩ := z
  obtain ⟨rfl, rfl⟩ : f j = i ∧ k = l := by simpa using h'
  have hu := Raw.mem_points.2 ⟨c, hc, hu⟩
  refine ⟨j, rfl, fun j' => ⟨fun ⟨h2, h3⟩ => congrArg Prod.fst
    (injOn_points_of_mem_rawLifts _ hT hS h3 hu (Prod.ext (congrArg some h2) rfl)), ?_⟩⟩
  rintro rfl
  exact ⟨rfl, hu⟩

/-- The ends that a set of chords moves to each strand, listed along the strand. -/
def liftedEnds (f : κ → Fin m) (w : Fin m → List α) (S : Finset (Sym2 (κ × ℕ))) (j : κ) :
    List (Fin m × ℕ) :=
  (endList w).filter fun z => f j = z.1 ∧ (j, z.2) ∈ Raw.points S

omit [Fintype κ] [DecidableEq α] in
theorem mem_liftedEnds {j : κ} {z : Fin m × ℕ} :
    z ∈ liftedEnds f w S j ↔ z ∈ ends w ∧ f j = z.1 ∧ (j, z.2) ∈ Raw.points S := by
  simp [liftedEnds, mem_endList]

/-- An end point of a set of chords over the chords of a family of words is over an end. -/
theorem mem_ends_of_mem_points (hw : ∀ a, ∑ i, (w i).count a = 2)
    (hS : S ∈ rawLifts (fun j => some (f j)) (chords w)) {x : κ × ℕ} (hx : x ∈ Raw.points S) :
    (f x.1, x.2) ∈ ends w := by
  obtain ⟨_, h, h'⟩ := exists_of_mem_points_rawLifts _ hS hx
  rw [points_chords fun _ a _ => hw a] at h'
  exact Option.some.inj h ▸ h'

/-- The lifted ends run through the lifts of the list of ends. -/
theorem map_liftedEnds (hw : ∀ a, ∑ i, (w i).count a = 2) :
    (rawLifts (fun j => some (f j)) (chords w)).val.map (liftedEnds f w) =
      liftEnds f ((endList w).map fun z => (z.1, z)) := by
  have hT := isValid_chords fun _ a _ => hw a
  refine Multiset.eq_of_le_of_card_le ((Multiset.le_iff_subset
    (Multiset.Nodup.map_on (fun S hS S' hS' h => ?_) (Finset.nodup _))).2 fun v hv => ?_)
    (le_of_eq ?_)
  · have hp (x : κ × ℕ) : x ∈ Raw.points S ↔ x ∈ Raw.points S' := by
      have key (z : Fin m × ℕ) := mem_liftedEnds.symm.trans
        ((congrArg (z ∈ ·) (congrFun h x.1)).to_iff.trans mem_liftedEnds)
      exact ⟨fun h => ((key (f x.1, x.2)).1 ⟨mem_ends_of_mem_points hw hS h, rfl, h⟩).2.2,
        fun h => ((key (f x.1, x.2)).2 ⟨mem_ends_of_mem_points hw hS' h, rfl, h⟩).2.2⟩
    ext c
    induction c using Sym2.ind with
    | _ x y => rw [mk_mem_rawLifts_iff hT hS, mk_mem_rawLifts_iff hT hS', hp, hp]
  · obtain ⟨S, hS, rfl⟩ := Multiset.mem_map.1 hv
    refine mem_liftEnds fun z hz => ?_
    obtain ⟨j, hj, h⟩ := exists_strand hw hS (mem_endList.1 hz)
    exact ⟨j, hj, fun j' => decide_eq_true_iff.trans (h j')⟩
  · rw [Multiset.card_map, card_liftEnds, Finset.card_val, Checks.StrandDiagrams.card_rawLifts _ hT,
      points_chords fun _ a _ => hw a, List.map_map, ← List.prod_toFinset _ nodup_endList]
    simp only [Option.some.injEq, Function.comp_def]
    congr 1
    ext z
    rw [List.mem_toFinset, mem_endList]

omit [DecidableEq κ] [Fintype κ] in
/-- The names along the strands, from lists of distinct ends. -/
theorem letter_map_iff {E : Type*} [BEq E] [LawfulBEq E] {L : κ → List E} (hL : ∀ j, (L j).Nodup)
    {l : E → β} {x : κ × ℕ} {b : β} : letter (fun j => (L j).map l) x = some b ↔
      ∃ z ∈ L x.1, (L x.1).idxOf z = x.2 ∧ l z = b := by
  simp only [letter, List.getElem?_map, Option.map_eq_some_iff, List.getElem?_eq_some_iff]
  constructor
  · rintro ⟨z, ⟨h, rfl⟩, h'⟩
    exact ⟨_, List.getElem_mem h, (hL _).idxOf_getElem _ h, h'⟩
  · rintro ⟨z, hz, h, h'⟩
    exact ⟨z, ⟨h ▸ List.idxOf_lt_length_of_mem hz, by simp [← h]⟩, h'⟩

theorem idxOf_lt_idxOf {E : Type*} [BEq E] [LawfulBEq E] {L : List E} {r : E → E → Prop}
    (hL : L.Pairwise r) {x y : E} (hx : x ∈ L) (hy : y ∈ L) (hne : x ≠ y) (h : ¬ r y x) :
    L.idxOf x < L.idxOf y := by
  by_contra h'
  rcases (not_lt.1 h').lt_or_eq with h' | h'
  · refine h ?_
    have := List.pairwise_iff_getElem.1 hL _ _ (List.idxOf_lt_length_of_mem hy)
      (List.idxOf_lt_length_of_mem hx) h'
    rwa [List.getElem_idxOf, List.getElem_idxOf] at this
  · exact hne ((List.idxOf_inj hy).1 h').symm

/-- The diagram of the lifted ends is the diagram of the set of chords. -/
theorem ofRaw_chords_liftedEnds (hw : ∀ a, ∑ i, (w i).count a = 2)
    (hS : S ∈ rawLifts (fun j => some (f j)) (chords w)) :
    ofRaw (chords fun j => (liftedEnds f w S j).map (letter w)) = ofRaw S := by
  have hT := isValid_chords fun _ a _ => hw a
  have hL (j : κ) : (liftedEnds f w S j).Nodup := nodup_endList.filter _
  let q (x : κ × ℕ) : κ × ℕ := (x.1, (liftedEnds f w S x.1).idxOf (f x.1, x.2))
  let l (x : κ × ℕ) : Option (Option α) :=
    if x ∈ Raw.points S then some (letter w (f x.1, x.2)) else none
  have hmem {x : κ × ℕ} (hx : x ∈ Raw.points S) : (f x.1, x.2) ∈ liftedEnds f w S x.1 :=
    mem_liftedEnds.2 ⟨mem_ends_of_mem_points hw hS hx, rfl, hx⟩
  have hl {x : κ × ℕ} {b : Option α} : l x = some b ↔
      x ∈ Raw.points S ∧ letter w (f x.1, x.2) = b := by
    simp [l]
  have hl' {x : κ × ℕ} (hx : l x ≠ none) : x ∈ Raw.points S := by
    by_contra h
    exact hx (if_neg h)
  have h : chords (fun j => (liftedEnds f w S j).map (letter w)) = S.image (Sym2.map q) := by
    refine chords_eq_image (l := l) ?_ (fun x b => ?_) fun x y => ?_
    · rintro ⟨j, k⟩ hx ⟨j', k'⟩ hy h
      obtain ⟨h1, h⟩ := Prod.ext_iff.1 h
      obtain rfl : j = j' := h1
      exact Prod.ext rfl (Prod.ext_iff.1 ((List.idxOf_inj (hmem (hl' hx))).1 h)).2
    · rw [letter_map_iff hL]
      constructor
      · rintro ⟨⟨i, k⟩, hz, h, rfl⟩
        obtain ⟨-, rfl, h'⟩ := mem_liftedEnds.1 hz
        exact ⟨(x.1, k), hl.2 ⟨h', rfl⟩, Prod.ext rfl h⟩
      · rintro ⟨y, hy, rfl⟩
        obtain ⟨hy', rfl⟩ := hl.1 hy
        exact ⟨(f y.1, y.2), hmem hy', rfl, rfl⟩
    · rw [mk_mem_rawLifts_iff hT hS, mk_mem_chords]
      constructor
      · rintro ⟨hx, hy, hne, a, ha, hb⟩
        exact ⟨fun h => hne (h ▸ rfl), a, hl.2 ⟨hx, ha⟩, hl.2 ⟨hy, hb⟩⟩
      · rintro ⟨hne, b, hx', hy'⟩
        obtain ⟨hx, rfl⟩ := hl.1 hx'
        obtain ⟨hy, h⟩ := hl.1 hy'
        obtain ⟨a, ha⟩ := mem_ends.1 (mem_ends_of_mem_points hw hS hx)
        exact ⟨hx, hy, fun h => hne (injOn_points_of_mem_rawLifts _ hT hS hx hy
          (Prod.ext (congrArg some (Prod.ext_iff.1 h).1) (Prod.ext_iff.1 h).2)), a, ha, h.trans ha⟩
  rw [h]
  have hid : S.image (Sym2.map id) = S := by simp
  refine (ofRaw_image_eq (p := id) (q := q) (S := Raw.points S) ?_
    (fun c hc x hx => Raw.mem_points.2 ⟨c, hc, hx⟩) Function.injective_id.injOn (fun x _ => rfl)
    fun x hx y hy h h' => ?_).trans (congrArg ofRaw hid)
  · rw [hid]
    exact isValid_of_mem_rawLifts _ hT hS
  · obtain ⟨i, k⟩ := x
    obtain ⟨j, k'⟩ := y
    obtain rfl : i = j := h
    refine idxOf_lt_idxOf (pairwise_endList.filter _) (hmem hx) (hmem hy) ?_ ?_ <;> grind

/-- **The liftings of a chord word are those of its official diagram.** -/
theorem map_lifts {m' : ℕ} (f : Fin m' → Fin m) (w : ChordWord (Skeleton.strands m) α) :
    (ChordWord.lifts f w.word).map (fun v => ofRaw (chords fun i => v (.inr i))) =
      (wordDiagram w).lifts fun i => some (f i) := by
  have h : (ChordWord.ends w.word).map (fun p => (p.1, some p.2)) =
      ((endList fun i => w.word (.inr i)).map fun z => (z.1, z)).map fun p =>
        (p.1, letter (fun i => w.word (.inr i)) p.2) := by
    simp only [ChordWord.ends, endList, List.map_flatMap, List.map_map, Function.comp_def]
    refine List.flatMap_congr fun i _ => List.ext_getElem (by simp) fun k hk _ => ?_
    simp [letter]
  have h := congrArg (fun L => (liftEnds f L).map fun v => ofRaw (chords v)) h
  simp only [liftEnds_map, ← map_liftedEnds (count_word w), Multiset.map_map] at h
  rw [ChordWord.lifts, Multiset.map_map, Diagram.lifts, chords_wordDiagram]
  exact (Multiset.map_congr rfl fun v _ =>
    congrArg ofRaw (chords_map (Option.some_injective α) v).symm).trans
    (h.trans (Multiset.map_congr rfl fun S hS => ofRaw_chords_liftedEnds (count_word w) hS))

end Published3.Links.StrandWord
