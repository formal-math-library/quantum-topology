import Canon.Lemmas.StrandChord.Lifts
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Finset.Sym

/-!
# The chords of a family of words

Along each strand one writes the names of the chords that end there.  The chords of such a family
of words join the ends with equal names; if every name occurs twice, they form a chord diagram.

## Main results

* `Published3.Links.StrandWord.chords_ofRaw`: the chords of the diagram of a family of words.
-/

namespace Published3.Links.StrandWord

open Finset StrandChord StrandChord.Diagram

variable {ι α β : Type*} [DecidableEq ι] [Fintype ι] [DecidableEq α] [DecidableEq β]

/-- The name written at an end, given by its strand and its height. -/
def letter (w : ι → List α) (z : ι × ℕ) : Option α := (w z.1)[z.2]?

/-- The ends of a family of words. -/
def ends (w : ι → List α) : Finset (ι × ℕ) :=
  (univ.sigma fun i => range (w i).length).map (Equiv.sigmaEquivProd ι ℕ).toEmbedding

/-- The chords of a family of words: the pairs of distinct ends with equal names. -/
def chords (w : ι → List α) : Finset (Sym2 (ι × ℕ)) :=
  (ends w).sym2.filter fun c => ¬ c.IsDiag ∧ (c.map (letter w)).IsDiag

omit [DecidableEq ι] [DecidableEq α] in
theorem mem_ends {w : ι → List α} {z : ι × ℕ} : z ∈ ends w ↔ ∃ a, letter w z = some a := by
  simp [ends, letter, ← Option.isSome_iff_exists]

theorem mk_mem_chords {w : ι → List α} {x y : ι × ℕ} :
    s(x, y) ∈ chords w ↔ x ≠ y ∧ ∃ a, letter w x = some a ∧ letter w y = some a := by
  simp only [chords, mem_filter, mk_mem_sym2_iff, mem_ends, Sym2.mk_isDiag_iff, Sym2.map_mk]
  constructor
  · rintro ⟨⟨⟨a, ha⟩, -⟩, hne, h⟩
    exact ⟨hne, a, ha, h ▸ ha⟩
  · rintro ⟨hne, a, ha, hb⟩
    exact ⟨⟨⟨a, ha⟩, a, hb⟩, hne, ha.trans hb.symm⟩

theorem count_eq_card (l : List α) (a : α) :
    l.count a = ((range l.length).filter fun k => l[k]? = some a).card := by
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton l b ih =>
    rw [List.count_append, ih, List.length_append, List.length_singleton, range_add_one,
      filter_insert]
    have : ((range l.length).filter fun k => (l ++ [b])[k]? = some a) =
        (range l.length).filter fun k => l[k]? = some a :=
      filter_congr fun k hk => by rw [List.getElem?_append_left (mem_range.1 hk)]
    rw [this]
    by_cases h : b = a <;> simp [h]

omit [DecidableEq ι] in
/-- The number of ends with a given name. -/
theorem card_filter_letter (w : ι → List α) (a : α) :
    ((ends w).filter fun z => letter w z = some a).card = ∑ i, (w i).count a := by
  rw [card_filter, ends, sum_map, sum_sigma]
  exact sum_congr rfl fun i _ => (count_eq_card (w i) a ▸ card_filter ..).symm

/-- A name that occurs twice is written at exactly two ends. -/
theorem exists_pair {w : ι → List α} {a : α} (h : ∑ i, (w i).count a = 2) :
    ∃ x y, x ≠ y ∧ ∀ z, letter w z = some a ↔ z = x ∨ z = y := by
  obtain ⟨x, y, hxy, h⟩ := card_eq_two.1 ((card_filter_letter w a).trans h)
  refine ⟨x, y, hxy, fun z => ?_⟩
  rw [← mem_singleton (a := y), ← mem_insert, ← h, mem_filter, mem_ends]
  exact ⟨fun h => ⟨⟨a, h⟩, h⟩, And.right⟩

omit [DecidableEq ι] in
/-- A name that occurs once is written at exactly one end. -/
theorem exists_single {w : ι → List α} {a : α} (h : ∑ i, (w i).count a = 1) :
    ∃ x, ∀ z, letter w z = some a ↔ z = x := by
  obtain ⟨x, h⟩ := card_eq_one.1 ((card_filter_letter w a).trans h)
  refine ⟨x, fun z => ?_⟩
  rw [← mem_singleton (a := x), ← h, mem_filter, mem_ends]
  exact ⟨fun h => ⟨⟨a, h⟩, h⟩, And.right⟩

/-- The chords do not meet, if every name that occurs is written twice. -/
theorem isValid_chords {w : ι → List α}
    (h : ∀ z a, letter w z = some a → ∑ i, (w i).count a = 2) :
    Raw.IsValid (chords w) := by
  refine ⟨fun c hc => (mem_filter.1 hc).2.1, fun c hc c' hc' hne => disjoint_left.2 fun x hx hx' =>
    hne ?_⟩
  obtain ⟨y, rfl⟩ := Sym2.mem_toFinset.1 hx
  obtain ⟨y', rfl⟩ := Sym2.mem_toFinset.1 hx'
  obtain ⟨hy, a, ha, hb⟩ := mk_mem_chords.1 hc
  obtain ⟨hy', a', ha', hb'⟩ := mk_mem_chords.1 hc'
  obtain rfl : a = a' := Option.some.inj (ha.symm.trans ha')
  by_contra hyy'
  refine absurd ((card_filter_letter w a).trans (h x a ha)).le (not_le.2 (two_lt_card.2
    ⟨x, ?_, y, ?_, y', ?_, hy, hy', fun e => hyy' (e ▸ rfl)⟩)) <;> simp [mem_ends, *]

/-- If every name that occurs is written twice, every end is an end of a chord. -/
theorem points_chords {w : ι → List α}
    (h : ∀ z a, letter w z = some a → ∑ i, (w i).count a = 2) :
    Raw.points (chords w) = ends w := by
  ext z
  rw [Raw.mem_points, mem_ends]
  constructor
  · rintro ⟨c, hc, y, rfl⟩
    obtain ⟨-, a, ha, -⟩ := mk_mem_chords.1 hc
    exact ⟨a, ha⟩
  · rintro ⟨a, ha⟩
    obtain ⟨x, y, hxy, hxy'⟩ := exists_pair (h z a ha)
    rcases (hxy' z).1 ha with rfl | rfl
    · exact ⟨s(z, y), mk_mem_chords.2 ⟨hxy, a, ha, (hxy' y).2 (.inr rfl)⟩, Sym2.mem_mk_left _ _⟩
    · exact ⟨s(z, x), mk_mem_chords.2 ⟨hxy.symm, a, ha, (hxy' x).2 (.inl rfl)⟩,
        Sym2.mem_mk_left _ _⟩

/-- **The chords of the diagram of a family of words** in which every name that occurs is written
twice. -/
theorem chords_ofRaw {w : ι → List α}
    (h : ∀ z a, letter w z = some a → ∑ i, (w i).count a = 2) :
    (ofRaw (chords w)).chords = chords w := by
  refine Diagram.chords_ofRaw (isValid_chords h) fun z hz k hk => ?_
  rw [points_chords h, mem_ends] at hz ⊢
  obtain ⟨a, ha⟩ := hz
  obtain ⟨hz, -⟩ := List.getElem?_eq_some_iff.1 ha
  exact ⟨_, List.getElem?_eq_getElem (hk.trans hz)⟩

/-- Renaming the chords does not change them. -/
theorem chords_map {e : α → β} (he : Function.Injective e) (w : ι → List α) :
    chords (fun i => (w i).map e) = chords w := by
  ext c
  induction c using Sym2.ind with
  | _ x y =>
    simp only [mk_mem_chords, letter, List.getElem?_map, Option.map_eq_some_iff]
    refine and_congr_right fun _ => ⟨?_, fun ⟨a, ha, hb⟩ => ⟨e a, ⟨a, ha, rfl⟩, a, hb, rfl⟩⟩
    rintro ⟨_, ⟨a, ha, rfl⟩, b, hb, hab⟩
    exact ⟨a, ha, he hab ▸ hb⟩

/-- Two families of words with the same chords, in which every name occurs twice, differ by the
names. -/
theorem exists_map_eq_of_chords_eq {w : ι → List α} {w' : ι → List β}
    (h : ∀ a, ∑ i, (w i).count a = 2) (h' : ∀ b, ∑ i, (w' i).count b = 2)
    (hc : chords w = chords w') : ∃ f : α → β, ∀ i, (w i).map f = w' i := by
  have hends : ends w = ends w' := by
    rw [← points_chords fun _ a _ => h a, ← points_chords fun _ b _ => h' b, hc]
  have hp (a : α) : ∃ z b, letter w z = some a ∧ letter w' z = some b := by
    obtain ⟨x, _, _, hx⟩ := exists_pair (h a)
    have hx := (hx x).2 (.inl rfl)
    obtain ⟨b, hb⟩ := mem_ends.1 (hends ▸ mem_ends.2 ⟨a, hx⟩)
    exact ⟨x, b, hx, hb⟩
  choose p f hp hf using hp
  refine ⟨f, fun i => List.ext_getElem? fun k => ?_⟩
  rw [List.getElem?_map]
  change (letter w (i, k)).map f = letter w' (i, k)
  rcases ha : letter w (i, k) with _ | a
  · rw [Option.map_none, eq_comm, Option.eq_none_iff_forall_ne_some]
    intro b hb
    obtain ⟨a, ha'⟩ := mem_ends.1 (hends ▸ mem_ends.2 ⟨b, hb⟩)
    exact absurd (ha.symm.trans ha') (by simp)
  · rw [Option.map_some]
    by_cases hz : (i, k) = p a
    · rw [hz, hf]
    · obtain ⟨-, b, hb, hb'⟩ := mk_mem_chords.1 (hc ▸ mk_mem_chords.2 ⟨hz, a, ha, hp a⟩)
      rw [hb, ← hb', hf]

omit [DecidableEq β] in
/-- Two changes of names that turn two families of words into each other are inverse. -/
theorem leftInverse_of_map_eq {w : ι → List α} {w' : ι → List β} {f : α → β} {g : β → α}
    (h : ∀ a, ∑ i, (w i).count a = 2) (hf : ∀ i, (w i).map f = w' i)
    (hg : ∀ i, (w' i).map g = w i) : Function.LeftInverse g f := fun a => by
  obtain ⟨x, _, _, hx⟩ := exists_pair (h a)
  have hx : (w x.1)[x.2]? = some a := (hx x).2 (.inl rfl)
  have h' := hx
  rw [← hg, ← hf, List.map_map, List.getElem?_map, hx, Option.map_some] at h'
  exact Option.some.inj h'

/-- Two families of words with the same chords, in which every name occurs twice, differ by a
renaming. -/
theorem exists_equiv_of_chords_eq {w : ι → List α} {w' : ι → List β}
    (h : ∀ a, ∑ i, (w i).count a = 2) (h' : ∀ b, ∑ i, (w' i).count b = 2)
    (hc : chords w = chords w') : ∃ e : α ≃ β, ∀ i, (w i).map e = w' i := by
  obtain ⟨f, hf⟩ := exists_map_eq_of_chords_eq h h' hc
  obtain ⟨g, hg⟩ := exists_map_eq_of_chords_eq h' h hc.symm
  exact ⟨⟨f, g, leftInverse_of_map_eq h hf hg, leftInverse_of_map_eq h' hg hf⟩, hf⟩

/-- Every diagram is the diagram of a family of words, with any names of its chords. -/
theorem exists_chords_eq (D : Diagram ι) (e : D.chords ≃ α) :
    ∃ w : ι → List α, (∀ a, ∑ i, (w i).count a = 2) ∧ chords w = D.chords := by
  have hex (i : ι) (k : Fin (D.count i)) : ∃ c : D.chords, (i, (k : ℕ)) ∈ c.1 := by
    obtain ⟨c, hc, h⟩ := Raw.mem_points.1 ((D.mem_points_iff i k).2 k.2)
    exact ⟨⟨c, hc⟩, h⟩
  choose c hc using hex
  let w : ι → List α := fun i => List.ofFn fun k => e (c i k)
  have hw {z : ι × ℕ} {a : α} : letter w z = some a ↔ z ∈ (e.symm a).1 := by
    rw [letter, List.getElem?_ofFn]
    constructor
    · intro h
      obtain ⟨hk, h⟩ := Option.dite_none_right_eq_some.1 h
      rw [← Option.some.inj h, e.symm_apply_apply]
      exact hc _ _
    · intro h
      have hk := (D.mem_points_iff z.1 z.2).1 (Raw.mem_points.2 ⟨_, (e.symm a).2, h⟩)
      rw [dif_pos hk, ← e.apply_symm_apply a]
      exact congrArg _ (congrArg e (Subtype.ext
        (D.isValid_chords.eq_of_mem (c _ _).2 (e.symm a).2 (hc z.1 ⟨z.2, hk⟩) h)))
  refine ⟨w, fun a => ?_, ?_⟩
  · rw [← card_filter_letter]
    obtain ⟨⟨x, y⟩, h⟩ := Quot.exists_rep (e.symm a).1
    have hxy : x ≠ y := fun hxy => D.not_isDiag _ (e.symm a).2 (h ▸ Sym2.mk_isDiag_iff.2 hxy)
    refine card_eq_two.2 ⟨x, y, hxy, ?_⟩
    ext z
    rw [mem_filter, mem_ends, hw, ← h, mem_insert, mem_singleton]
    exact ⟨fun hz => Sym2.mem_iff.1 hz.2, fun hz => ⟨⟨a, hw.2 (h ▸ Sym2.mem_iff.2 hz)⟩,
      Sym2.mem_iff.2 hz⟩⟩
  · ext d
    induction d using Sym2.ind with
    | _ x y =>
      rw [mk_mem_chords]
      constructor
      · rintro ⟨hne, a, hx, hy⟩
        exact (Sym2.mem_and_mem_iff hne).1 ⟨hw.1 hx, hw.1 hy⟩ ▸ (e.symm a).2
      · intro h
        refine ⟨fun hxy => D.not_isDiag _ h (Sym2.mk_isDiag_iff.2 hxy), e ⟨_, h⟩, ?_, ?_⟩ <;>
          rw [hw, e.symm_apply_apply]
        exacts [Sym2.mem_mk_left x y, Sym2.mem_mk_right x y]

end Published3.Links.StrandWord
