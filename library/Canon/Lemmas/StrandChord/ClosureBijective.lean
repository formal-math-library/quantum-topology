/-
Closing one strand to a circle is a bijection on chord diagrams modulo the four-term relations.
-/
import Canon.Lemmas.StrandChord.CircleClosure
import Canon.Lemmas.StrandChord.OneStrand
import Canon.Lemmas.StrandChord.Glue
import Canon.Lemmas.ChordDiagram.Functional

/-!
# Closing a line into a circle

Closing the strand of a chord diagram on one strand gives a chord diagram on a circle.  Modulo
the four-term relations this map is a bijection: a chord diagram on a circle is cut open at any
point, and the class of the diagram on a strand that results does not depend on the point,
because on one strand the lowest end point of a diagram can be moved to the top.

* `StrandChord.wordChords`: the chords of a word, the letter at place `i` standing at height
  `i` of the strand.
* `StrandChord.cutDiagram`: the diagram on one strand whose end points, read from the top, spell
  a given word.
* `StrandChord.ChordAlgebra.closure_single_bijective`: the closure of one strand is bijective.
-/

namespace StrandChord

open ChordDiagram

/-- The chords of a word, in the coordinates of the word: the letter at place `i` is the point
of the single strand at height `i`, and two places with the same letter are joined by a
chord. -/
def wordChords (W : List ℕ) : Finset (Sym2 (Fin 1 × ℕ)) :=
  ((Finset.range W.length ×ˢ Finset.range W.length).filter
      fun q => q.1 < q.2 ∧ W[q.1]? = W[q.2]?).image fun q => s((0, q.1), (0, q.2))

/-- A chord of a word joins two different places with the same letter. -/
theorem mem_wordChords {W : List ℕ} {c : Sym2 (Fin 1 × ℕ)} :
    c ∈ wordChords W ↔
      ∃ i j, i < j ∧ j < W.length ∧ W[i]? = W[j]? ∧ c = s((0, i), (0, j)) := by
  unfold wordChords
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
    Prod.exists]
  constructor
  · rintro ⟨i, j, ⟨⟨-, hj⟩, hij, h⟩, rfl⟩
    exact ⟨i, j, hij, hj, h, rfl⟩
  · rintro ⟨i, j, hij, hj, h, rfl⟩
    exact ⟨i, j, ⟨⟨hij.trans hj, hj⟩, hij, h⟩, rfl⟩

/-- The chord of two places with the same letter. -/
theorem mk_mem_wordChords {W : List ℕ} {i j : ℕ} (hi : i < W.length) (hj : j < W.length)
    (hij : i ≠ j) (h : W[i]? = W[j]?) : s(((0 : Fin 1), i), ((0 : Fin 1), j)) ∈ wordChords W := by
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · exact mem_wordChords.mpr ⟨i, j, hlt, hj, h, rfl⟩
  · exact mem_wordChords.mpr ⟨j, i, hlt, hi, h.symm, Sym2.eq_swap⟩

/-- A point of the strand is an end point of the chords of a word exactly when its height is a
place of the word whose letter stands at another place too. -/
theorem mem_points_wordChords {W : List ℕ} {z : Fin 1 × ℕ} :
    z ∈ Raw.points (wordChords W) ↔
      z.2 < W.length ∧ ∃ k, k < W.length ∧ k ≠ z.2 ∧ W[k]? = W[z.2]? := by
  have hz : z = (0, z.2) := Prod.ext (Subsingleton.elim _ _) rfl
  rw [Raw.mem_points]
  constructor
  · rintro ⟨c, hc, hzc⟩
    obtain ⟨i, j, hij, hj, h, rfl⟩ := mem_wordChords.mp hc
    rcases Sym2.mem_iff.mp hzc with e | e
    · have e2 : z.2 = i := congrArg Prod.snd e
      rw [e2]
      exact ⟨hij.trans hj, j, hj, hij.ne', h.symm⟩
    · have e2 : z.2 = j := congrArg Prod.snd e
      rw [e2]
      exact ⟨hj, i, hij.trans hj, hij.ne, h⟩
  · rintro ⟨hz2, k, hk, hne, h⟩
    refine ⟨s((0, k), (0, z.2)), mk_mem_wordChords hk hz2 hne h, ?_⟩
    rw [hz]
    exact Sym2.mem_mk_right _ _

/-- In a word in which no letter stands at more than two places, a place with the letter of two
different places is one of the two. -/
theorem eq_or_eq_of_count_le {W : List ℕ} (hW : ∀ a, W.count a ≤ 2) {i j k : ℕ} (hij : i ≠ j)
    (hi : i < W.length) (hj : j < W.length) (hk : k < W.length) (h : W[i]? = W[j]?)
    (h' : W[k]? = W[i]?) : k = i ∨ k = j := by
  by_contra hne
  rw [not_or] at hne
  rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj, Option.some.injEq] at h
  rw [List.getElem?_eq_getElem hk, List.getElem?_eq_getElem hi, Option.some.injEq] at h'
  have hsub : ({⟨i, hi⟩, ⟨j, hj⟩, ⟨k, hk⟩} : Finset (Fin W.length)) ⊆
      Finset.univ.filter fun t : Fin W.length => W[t] = W[i] := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rcases ht with rfl | rfl | rfl
    · rfl
    · exact h.symm
    · exact h'
  have hcard := Finset.card_le_card hsub
  rw [card_filter_getElem_eq_count] at hcard
  have h3 : ({⟨i, hi⟩, ⟨j, hj⟩, ⟨k, hk⟩} : Finset (Fin W.length)).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp only [Finset.mem_singleton, Fin.mk.injEq]
      exact fun e => hne.2 e.symm
    · simp only [Finset.mem_insert, Finset.mem_singleton, Fin.mk.injEq]
      rintro (e | e)
      · exact hij e
      · exact hne.1 e.symm
  have := hW W[i]
  omega

/-- The chords of a word in which no letter stands at more than two places form a valid raw
chord set. -/
theorem isValid_wordChords {W : List ℕ} (hW : ∀ a, W.count a ≤ 2) :
    Raw.IsValid (wordChords W) := by
  refine ⟨fun c hc => ?_, fun c hc c' hc' hne => ?_⟩
  · obtain ⟨i, j, hij, -, -, rfl⟩ := mem_wordChords.mp hc
    rw [Sym2.mk_isDiag_iff]
    intro h
    exact hij.ne (congrArg Prod.snd h)
  · rw [Finset.disjoint_left]
    intro x hx hx'
    apply hne
    rw [Sym2.mem_toFinset] at hx hx'
    obtain ⟨i, j, hij, hj, h, rfl⟩ := mem_wordChords.mp hc
    obtain ⟨i', j', hij', hj', h', rfl⟩ := mem_wordChords.mp hc'
    have hi := hij.trans hj
    have hi' := hij'.trans hj'
    -- the two chords have a common letter
    have hcommon : W[i']? = W[i]? := by
      rcases Sym2.mem_iff.mp hx with e | e <;> rcases Sym2.mem_iff.mp hx' with e' | e'
      · have : i = i' := congrArg Prod.snd (e.symm.trans e')
        rw [this]
      · have : i = j' := congrArg Prod.snd (e.symm.trans e')
        rw [this, h']
      · have : j = i' := congrArg Prod.snd (e.symm.trans e')
        rw [← this, h]
      · have : j = j' := congrArg Prod.snd (e.symm.trans e')
        rw [h', ← this, h]
    have h1 := eq_or_eq_of_count_le hW hij.ne hi hj hi' h hcommon
    have h2 := eq_or_eq_of_count_le hW hij.ne hi hj hj' h (h'.symm.trans hcommon)
    have e1 : i' = i := by omega
    have e2 : j' = j := by omega
    rw [e1, e2]

/-- The chords of a word do not change when its letters are renamed without repetition. -/
theorem wordChords_map {W : List ℕ} {g : ℕ → ℕ} (hg : ∀ a ∈ W, ∀ b ∈ W, g a = g b → a = b) :
    wordChords (W.map g) = wordChords W := by
  ext c
  rw [mem_wordChords, mem_wordChords, List.length_map]
  refine exists₂_congr fun i j => and_congr_right fun hij => and_congr_right fun hj =>
    and_congr_left fun _ => ?_
  have hi := hij.trans hj
  rw [List.getElem?_map, List.getElem?_map, List.getElem?_eq_getElem hi,
    List.getElem?_eq_getElem hj]
  simp only [Option.map_some, Option.some.injEq]
  exact ⟨fun h => hg _ (List.getElem_mem hi) _ (List.getElem_mem hj) h, fun h => by rw [h]⟩

/-- The diagram on one strand whose end points, read from the top of the strand, spell the word
`W`: the letter at place `i` stands at height `W.length - 1 - i`, and two places with the same
letter are joined by a chord.  It is used for words in which no letter stands at more than two
places; the letters that stand at one place only give no end point. -/
def cutDiagram (W : List ℕ) : Diagram (Fin 1) :=
  Diagram.ofRaw ((wordChords W).image (Sym2.map (Raw.reheight fun _ i => W.length - 1 - i)))

/-- The diagram of a word does not change when its letters are renamed without repetition. -/
theorem cutDiagram_map {W : List ℕ} {g : ℕ → ℕ} (hg : ∀ a ∈ W, ∀ b ∈ W, g a = g b → a = b) :
    cutDiagram (W.map g) = cutDiagram W := by
  unfold cutDiagram
  rw [wordChords_map hg, List.length_map]

/-- The diagram of a word is the diagram of its chords placed on the strand by any map of the
places to heights that reverses the order. -/
theorem ofRaw_image_wordChords {W : List ℕ} (hW : ∀ a, W.count a ≤ 2) {pos : ℕ → ℕ}
    (hpos : ∀ i j, i < j → j < W.length → pos j < pos i) :
    Diagram.ofRaw ((wordChords W).image (Sym2.map (Raw.reheight fun _ => pos))) =
      cutDiagram W := by
  unfold cutDiagram
  refine Diagram.ofRaw_image_eq_of_order (isValid_wordChords hW) ?_ (fun _ _ => rfl) ?_
  · intro x hx y hy hxy
    have hx' := (mem_points_wordChords.mp hx).1
    have hy' := (mem_points_wordChords.mp hy).1
    have h2 : W.length - 1 - x.2 = W.length - 1 - y.2 := congrArg Prod.snd hxy
    exact Prod.ext (Subsingleton.elim _ _) (by omega)
  · intro x hx y hy _ hlt
    have hx' := (mem_points_wordChords.mp hx).1
    have hy' := (mem_points_wordChords.mp hy).1
    have hlt' : W.length - 1 - x.2 < W.length - 1 - y.2 := hlt
    exact hpos y.2 x.2 (by omega) hx'

/-- The place of the `j`-th letter of a word after a new letter is put in before place `i`. -/
def skip (i j : ℕ) : ℕ :=
  if j < i then j else j + 1

/-- The chords of a word with a new letter `b` put in before place `i`, when `b` stands at
exactly one place `p` of the word: the chords of the word, at their new places, and the chord
that joins the new letter to the old one. -/
theorem wordChords_insertIdx {l : List ℕ} {b p : ℕ} (hp : l[p]? = some b)
    (hb : ∀ j, l[j]? = some b → j = p) {i : ℕ} (hi : i ≤ l.length) :
    wordChords (l.insertIdx i b) =
      insert s((0, i), (0, skip i p))
        ((wordChords l).image (Sym2.map (Raw.reheight fun _ => skip i))) := by
  have hlen : (l.insertIdx i b).length = l.length + 1 := by
    rw [List.length_insertIdx, if_pos hi]
  have hget : ∀ j, (l.insertIdx i b)[skip i j]? = l[j]? := by
    intro j
    unfold skip
    split_ifs with h
    · exact List.getElem?_insertIdx_of_lt h
    · rw [List.getElem?_insertIdx_of_gt (by omega), Nat.add_sub_cancel]
  have hself : (l.insertIdx i b)[i]? = some b := by
    rw [List.getElem?_insertIdx_self, if_pos hi]
  have hpl : p < l.length := (List.getElem?_eq_some_iff.mp hp).1
  have hskip_lt : ∀ j, j < i → skip i j = j := fun j h => if_pos h
  have hskip_ge : ∀ j, ¬ j < i → skip i j = j + 1 := fun j h => if_neg h
  ext c
  rw [mem_wordChords, Finset.mem_insert, Finset.mem_image]
  constructor
  · rintro ⟨k, k', hkk', hk', h, rfl⟩
    rw [hlen] at hk'
    by_cases hki : k = i
    · left
      have e : k' = skip i (k' - 1) := by
        rw [hskip_ge _ (by omega)]
        omega
      rw [hki, e, hget, hself] at h
      rw [hki, e, hb _ h.symm]
    · by_cases hk'i : k' = i
      · left
        have e : k = skip i k := (hskip_lt k (by omega)).symm
        rw [hk'i, e, hget, hself] at h
        rw [hk'i, e, hb _ h, Sym2.eq_swap]
      · right
        have hex : ∀ m, m ≠ i → ∃ j, skip i j = m ∧ (m < i → j = m) ∧ (i < m → j = m - 1) := by
          intro m hm
          rcases lt_or_gt_of_ne hm with hlt | hlt
          · exact ⟨m, hskip_lt m hlt, fun _ => rfl, fun h' => by omega⟩
          · refine ⟨m - 1, ?_, fun h' => by omega, fun _ => rfl⟩
            rw [hskip_ge _ (by omega)]
            omega
        obtain ⟨j, ej, hj1, hj2⟩ := hex k hki
        obtain ⟨j', ej', hj'1, hj'2⟩ := hex k' hk'i
        rw [← ej, ← ej', hget, hget] at h
        have hjj' : j < j' := by
          rcases lt_or_gt_of_ne hki with h1 | h1 <;> rcases lt_or_gt_of_ne hk'i with h2 | h2
          · rw [hj1 h1, hj'1 h2]
            exact hkk'
          · rw [hj1 h1, hj'2 h2]
            omega
          · omega
          · rw [hj2 h1, hj'2 h2]
            omega
        have hj'l : j' < l.length := by
          rcases lt_or_gt_of_ne hk'i with h2 | h2
          · rw [hj'1 h2]
            omega
          · rw [hj'2 h2]
            omega
        refine ⟨s((0, j), (0, j')), mem_wordChords.mpr ⟨j, j', hjj', hj'l, h, rfl⟩, ?_⟩
        rw [Sym2.map_mk, ← ej, ← ej']
        rfl
  · rintro (rfl | ⟨c₀, hc₀, rfl⟩)
    · have hne : skip i p ≠ i := by
        unfold skip
        split_ifs with h <;> omega
      have hlt : skip i p < l.length + 1 := by
        unfold skip
        split_ifs with h <;> omega
      have hletters : (l.insertIdx i b)[i]? = (l.insertIdx i b)[skip i p]? := by
        rw [hget, hself, hp]
      rcases lt_or_gt_of_ne hne with h1 | h1
      · exact ⟨skip i p, i, h1, by omega, hletters.symm, Sym2.eq_swap⟩
      · exact ⟨i, skip i p, h1, by omega, hletters, rfl⟩
    · obtain ⟨j, j', hjj', hj', h, rfl⟩ := mem_wordChords.mp hc₀
      refine ⟨skip i j, skip i j', ?_, ?_, ?_, rfl⟩
      · unfold skip
        split_ifs <;> omega
      · unfold skip
        split_ifs <;> omega
      · rw [hget, hget, h]

/-- A letter that stands once in a word stands at one place only. -/
theorem eq_of_count_eq_one {l : List ℕ} {b : ℕ} (h : l.count b = 1) {j p : ℕ}
    (hj : l[j]? = some b) (hp : l[p]? = some b) : j = p := by
  by_contra hne
  obtain ⟨hjl, ej⟩ := List.getElem?_eq_some_iff.mp hj
  obtain ⟨hpl, ep⟩ := List.getElem?_eq_some_iff.mp hp
  have hsub : ({⟨j, hjl⟩, ⟨p, hpl⟩} : Finset (Fin l.length)) ⊆
      Finset.univ.filter fun t : Fin l.length => l[t] = b := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rcases ht with rfl | rfl
    · exact ej
    · exact ep
  have hcard := Finset.card_le_card hsub
  rw [card_filter_getElem_eq_count, Finset.card_insert_of_notMem, Finset.card_singleton] at hcard
  · omega
  · simp only [Finset.mem_singleton, Fin.mk.injEq]
    exact hne

/-- The end points of the chords of a word placed on the strand by a map of the places to
heights: the heights of the places whose letter stands at another place too. -/
theorem exists_of_mem_points_image_wordChords {W : List ℕ} {pos : ℕ → ℕ} {z : Fin 1 × ℕ}
    (hz : z ∈ Raw.points ((wordChords W).image (Sym2.map (Raw.reheight fun _ => pos)))) :
    ∃ j, j < W.length ∧ (∃ k, k < W.length ∧ k ≠ j ∧ W[k]? = W[j]?) ∧ z.2 = pos j := by
  rw [Raw.points_image] at hz
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
  obtain ⟨h1, h2⟩ := mem_points_wordChords.mp hy
  exact ⟨y.2, h1, h2, rfl⟩

/-- The chords of a word in which no letter stands at more than two places, placed on the strand
by a map of the places to heights that reverses the order, form a valid raw chord set. -/
theorem isValid_image_wordChords {W : List ℕ} (hW : ∀ a, W.count a ≤ 2) {pos : ℕ → ℕ}
    (hpos : ∀ i j, i < j → j < W.length → pos j < pos i) :
    Raw.IsValid ((wordChords W).image (Sym2.map (Raw.reheight fun _ => pos))) := by
  refine (isValid_wordChords hW).image ?_
  intro x hx y hy hxy
  have hx' := (mem_points_wordChords.mp hx).1
  have hy' := (mem_points_wordChords.mp hy).1
  have h2 : pos x.2 = pos y.2 := congrArg Prod.snd hxy
  refine Prod.ext (Subsingleton.elim _ _) ?_
  rcases lt_trichotomy x.2 y.2 with h | h | h
  · exact absurd h2 (hpos _ _ h hy').ne'
  · exact h
  · exact absurd h2 (hpos _ _ h hx').ne

/-- The diagram of a word with a new letter `b` put in before place `i`, when `b` stands at
exactly one place `p` of the word and no other letter stands at more than two places.  Place the
chords of the word on the strand by a map `pos` of the places to heights that reverses the
order, and let `Y` be a height below the places before `i` and above the others: the diagram is
that of these chords and one more chord, from the place `p` to the height `Y`. -/
theorem cutDiagram_insertIdx {l : List ℕ} {b p : ℕ} (hl1 : l.count b = 1)
    (hl2 : ∀ a, a ≠ b → l.count a ≤ 2) (hp : l[p]? = some b) {i : ℕ} (hi : i ≤ l.length)
    {pos : ℕ → ℕ} (hpos : ∀ j j', j < j' → j' < l.length → pos j' < pos j) {Y : ℕ}
    (hY1 : ∀ j, j < i → Y < pos j) (hY2 : ∀ j, i ≤ j → j < l.length → pos j < Y) :
    cutDiagram (l.insertIdx i b) =
      Diagram.ofRaw (insert s((0, pos p), (0, Y))
        ((wordChords l).image (Sym2.map (Raw.reheight fun _ => pos)))) := by
  have hlen : (l.insertIdx i b).length = l.length + 1 := by
    rw [List.length_insertIdx, if_pos hi]
  have hW : ∀ a, (l.insertIdx i b).count a ≤ 2 := by
    intro a
    rw [(List.perm_insertIdx b l hi).count_eq, List.count_cons]
    by_cases hab : a = b
    · subst hab
      rw [hl1]
      simp
    · have := hl2 a hab
      have hba : ¬ b = a := fun h => hab h.symm
      simp only [beq_iff_eq, hba, if_false]
      omega
  set pos' : ℕ → ℕ := fun k => if k < i then pos k else if k = i then Y else pos (k - 1)
    with hpos'def
  have hpos' : ∀ k k', k < k' → k' < (l.insertIdx i b).length → pos' k' < pos' k := by
    intro k k' hkk' hk'
    rw [hlen] at hk'
    simp only [hpos'def]
    by_cases h1 : k' < i
    · rw [if_pos h1, if_pos (hkk'.trans h1)]
      exact hpos k k' hkk' (by omega)
    · rw [if_neg h1]
      by_cases h2 : k' = i
      · rw [if_pos h2, if_pos (by omega)]
        exact hY1 k (by omega)
      · rw [if_neg h2]
        by_cases h3 : k < i
        · rw [if_pos h3]
          exact hpos k (k' - 1) (by omega) (by omega)
        · rw [if_neg h3]
          by_cases h4 : k = i
          · rw [if_pos h4]
            exact hY2 (k' - 1) (by omega) (by omega)
          · rw [if_neg h4]
            exact hpos (k - 1) (k' - 1) (by omega) (by omega)
  have hcomp : (Raw.reheight fun _ : Fin 1 => pos') ∘ (Raw.reheight fun _ : Fin 1 => skip i) =
      Raw.reheight fun _ : Fin 1 => pos := by
    funext z
    refine Prod.ext rfl ?_
    show pos' (skip i z.2) = pos z.2
    simp only [hpos'def, skip]
    by_cases h : z.2 < i
    · rw [if_pos h, if_pos h]
    · rw [if_neg h, if_neg (by omega), if_neg (by omega), Nat.add_sub_cancel]
  have e1 : pos' i = Y := by
    show (if i < i then pos i else if i = i then Y else pos (i - 1)) = Y
    rw [if_neg (lt_irrefl i), if_pos rfl]
  have e2 : pos' (skip i p) = pos p := congrArg Prod.snd (congrFun hcomp ((0 : Fin 1), p))
  rw [← ofRaw_image_wordChords hW hpos',
    wordChords_insertIdx hp (fun j hj => eq_of_count_eq_one hl1 hj hp) hi, Finset.image_insert,
    Raw.image_image_map, hcomp, Sym2.map_mk]
  show Diagram.ofRaw (insert s((0, pos' i), (0, pos' (skip i p))) _) = _
  rw [e1, e2, Sym2.eq_swap]

/-- Two places of the word of first places of a word carry the same letter exactly when they
do so in the word. -/
theorem firstPlaces_getElem?_eq_iff {T : Type*} [DecidableEq T] (W : List T) {i j : ℕ}
    (hi : i < W.length) (hj : j < W.length) :
    (firstPlaces W)[i]? = (firstPlaces W)[j]? ↔ W[i] = W[j] := by
  unfold firstPlaces
  rw [List.getElem?_map, List.getElem?_map, List.getElem?_eq_getElem hi,
    List.getElem?_eq_getElem hj]
  simp only [Option.map_some, Option.some.injEq]
  exact List.idxOf_inj (List.getElem_mem hi)

/-- The first place of a letter in a word: it carries the letter and no earlier place does. -/
theorem idxOf_eq_iff_getElem {T : Type*} [DecidableEq T] {l : List T} {a : T} {k : ℕ}
    (hk : k < l.length) :
    l.idxOf a = k ↔ l[k] = a ∧ ∀ j (hj : j < k), l[j]'(hj.trans hk) ≠ a := by
  unfold List.idxOf
  rw [List.findIdx_eq hk]
  simp only [beq_iff_eq, beq_eq_false_iff_ne]

/-- The word of first places depends only on which places of a word carry the same letter. -/
theorem firstPlaces_congr {T T' : Type*} [DecidableEq T] [DecidableEq T'] {W : List T}
    {W' : List T'} (hlen : W.length = W'.length)
    (h : ∀ i j (hi : i < W.length) (hj : j < W.length),
      W[i] = W[j] ↔ W'[i]'(hlen ▸ hi) = W'[j]'(hlen ▸ hj)) :
    firstPlaces W = firstPlaces W' := by
  unfold firstPlaces
  refine List.ext_getElem (by rw [List.length_map, List.length_map, hlen]) fun n hn hn' => ?_
  rw [List.length_map] at hn hn'
  rw [List.getElem_map, List.getElem_map]
  have hk : W.idxOf W[n] < W.length := List.idxOf_lt_length_of_mem (List.getElem_mem hn)
  have hk' : W.idxOf W[n] < W'.length := hlen ▸ hk
  obtain ⟨h1, h2⟩ := (idxOf_eq_iff_getElem hk).mp rfl
  exact ((idxOf_eq_iff_getElem hk').mpr ⟨(h _ n hk hn).mp h1,
    fun j hj e => h2 j hj ((h j n (hj.trans hk) hn).mpr e)⟩).symm

/-- Cutting the closure of a diagram on one strand open at the join gives the diagram back. -/
theorem cutDiagram_closureWord (D : Diagram (Fin 1)) : cutDiagram (D.closureWord [0]) = D := by
  have ho : ∀ s : Fin 1, s ∈ [(0 : Fin 1)] := fun s => by
    rw [Subsingleton.elim s 0]
    exact List.mem_singleton_self 0
  rw [Diagram.closureWord_eq_firstPlaces ho (List.nodup_singleton 0)]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
  set N := D.count 0 with hN
  set W := D.strandLetters 0 with hW
  have hWlen : W.length = N := by
    rw [hW]
    unfold Diagram.strandLetters
    rw [List.length_map, List.length_reverse, List.length_range]
  have hWget : ∀ i (hi : i < W.length), W[i] = chordsAt D.chords ((0 : Fin 1), N - 1 - i) := by
    intro i hi
    simp only [hW, Diagram.strandLetters, List.getElem_map, List.getElem_reverse,
      List.getElem_range, List.length_range]
    rfl
  have hlen : (firstPlaces W).length = N := by
    unfold firstPlaces
    rw [List.length_map, hWlen]
  have hU : IsChordSet D.chords :=
    ⟨D.not_isDiag, fun c hc c' hc' x hx hx' => D.isValid_chords.eq_of_mem hc hc' hx hx'⟩
  have hpt : ∀ z ∈ Raw.points D.chords, z = ((0 : Fin 1), z.2) ∧ z.2 < N := by
    intro z hz
    have hz0 : z = ((0 : Fin 1), z.2) := Prod.ext (Subsingleton.elim _ _) rfl
    rw [hz0] at hz
    exact ⟨hz0, (D.mem_points_iff 0 z.2).mp hz⟩
  set ρ : Fin 1 × ℕ → Fin 1 × ℕ := Raw.reheight fun _ i => N - 1 - i with hρ
  have hρρ : ∀ z ∈ Raw.points D.chords, ρ (ρ z) = z := by
    intro z hz
    obtain ⟨hz0, hzN⟩ := hpt z hz
    refine Prod.ext rfl ?_
    show N - 1 - (N - 1 - z.2) = z.2
    omega
  have key : wordChords (firstPlaces W) = D.chords.image (Sym2.map ρ) := by
    ext c
    rw [mem_wordChords, Finset.mem_image]
    constructor
    · rintro ⟨i, j, hij, hj, h, rfl⟩
      rw [hlen] at hj
      have hiW : i < W.length := by omega
      have hjW : j < W.length := by omega
      rw [firstPlaces_getElem?_eq_iff W hiW hjW, hWget i hiW, hWget j hjW] at h
      have hmem : ((0 : Fin 1), N - 1 - i) ∈ Raw.points D.chords :=
        (D.mem_points_iff 0 _).mpr (by omega)
      obtain ⟨c₀, hc₀, hic₀⟩ := Raw.mem_points.mp hmem
      have hjc₀ : ((0 : Fin 1), N - 1 - j) ∈ c₀ := by
        have : c₀ ∈ chordsAt D.chords ((0 : Fin 1), N - 1 - i) :=
          Finset.mem_filter.mpr ⟨hc₀, hic₀⟩
        rw [h] at this
        exact (Finset.mem_filter.mp this).2
      have hne : ((0 : Fin 1), N - 1 - i) ≠ ((0 : Fin 1), N - 1 - j) := by
        intro e
        have := congrArg Prod.snd e
        simp only at this
        omega
      have hc₀eq := (Sym2.mem_and_mem_iff hne).mp ⟨hic₀, hjc₀⟩
      refine ⟨c₀, hc₀, ?_⟩
      rw [hc₀eq, Sym2.map_mk]
      have e1 : ρ ((0 : Fin 1), N - 1 - i) = (0, i) := by
        refine Prod.ext rfl ?_
        show N - 1 - (N - 1 - i) = i
        omega
      have e2 : ρ ((0 : Fin 1), N - 1 - j) = (0, j) := by
        refine Prod.ext rfl ?_
        show N - 1 - (N - 1 - j) = j
        omega
      rw [e1, e2]
    · rintro ⟨c₀, hc₀, rfl⟩
      induction c₀ using Sym2.ind with
      | _ x y =>
        obtain ⟨hx0, hxN⟩ := hpt x (Raw.mem_points.mpr ⟨_, hc₀, Sym2.mem_mk_left x y⟩)
        obtain ⟨hy0, hyN⟩ := hpt y (Raw.mem_points.mpr ⟨_, hc₀, Sym2.mem_mk_right x y⟩)
        have hxy : x.2 ≠ y.2 := by
          intro e
          apply D.not_isDiag _ hc₀
          rw [Sym2.mk_isDiag_iff, hx0, hy0, e]
        have hiW : N - 1 - x.2 < W.length := by omega
        have hjW : N - 1 - y.2 < W.length := by omega
        have hletters : (firstPlaces W)[N - 1 - x.2]? = (firstPlaces W)[N - 1 - y.2]? := by
          rw [firstPlaces_getElem?_eq_iff W hiW hjW, hWget _ hiW, hWget _ hjW]
          have ex : N - 1 - (N - 1 - x.2) = x.2 := by omega
          have ey : N - 1 - (N - 1 - y.2) = y.2 := by omega
          rw [ex, ey, ← hx0, ← hy0, hU.chordsAt_eq hc₀ (Sym2.mem_mk_left x y),
            hU.chordsAt_eq hc₀ (Sym2.mem_mk_right x y)]
        have := mk_mem_wordChords (W := firstPlaces W) (i := N - 1 - x.2) (j := N - 1 - y.2)
          (by rw [hlen]; omega) (by rw [hlen]; omega) (by omega) hletters
        obtain ⟨i, j, hij, hj, h, e⟩ := mem_wordChords.mp this
        refine ⟨i, j, hij, hj, h, ?_⟩
        have ex : ρ x = ((0 : Fin 1), N - 1 - x.2) := Prod.ext (Subsingleton.elim _ _) rfl
        have ey : ρ y = ((0 : Fin 1), N - 1 - y.2) := Prod.ext (Subsingleton.elim _ _) rfl
        rw [← e, Sym2.map_mk, ex, ey]
  unfold cutDiagram
  rw [hlen, key, Raw.image_image_map, Raw.image_map_eq_self (φ := ρ ∘ ρ) hρρ,
    Diagram.ofRaw_chords]

/-- In a word, a place whose letter stands at exactly two places has a partner: another place
with the same letter. -/
theorem exists_ne_of_count_eq_two {l : List ℕ} {i : ℕ} (hi : i < l.length)
    (h : l.count l[i] = 2) : ∃ k, k < l.length ∧ k ≠ i ∧ l[k]? = l[i]? := by
  have hcard := card_filter_getElem_eq_count l l[i]
  rw [h] at hcard
  obtain ⟨t, ht, hne⟩ := Finset.exists_mem_ne (by rw [hcard]; omega) (⟨i, hi⟩ : Fin l.length)
  refine ⟨t, t.2, fun e => hne (Fin.ext e), ?_⟩
  rw [List.getElem?_eq_getElem t.2, List.getElem?_eq_getElem hi]
  exact congrArg some (Finset.mem_filter.mp ht).2

namespace ChordAlgebra

variable (R : Type*) [CommRing R]

/-- On one strand the lowest end point of a diagram can be moved to the top: the diagrams of a
Gauss word and of the word with its first letter moved to the end have the same class. -/
theorem of_cutDiagram_append_singleton {a : ℕ} {u : List ℕ} (hu1 : u.count a = 1)
    (hu2 : ∀ x, x ≠ a → u.count x ≤ 2) :
    of R (Fin 1) (cutDiagram (u ++ [a])) = of R (Fin 1) (cutDiagram (a :: u)) := by
  obtain ⟨p, hp⟩ := List.mem_iff_getElem?.mp (List.count_pos_iff.mp (by omega : 0 < u.count a))
  have hpl : p < u.length := (List.getElem?_eq_some_iff.mp hp).1
  have hu : ∀ x, u.count x ≤ 2 := by
    intro x
    by_cases hx : x = a
    · rw [hx, hu1]
      omega
    · exact hu2 x hx
  set m := u.length with hm
  set pos : ℕ → ℕ := fun j => 4 * (m - j) + 2 with hposdef
  have hpos : ∀ j j', j < j' → j' < u.length → pos j' < pos j := by
    intro j j' hjj' hj'
    simp only [hposdef]
    omega
  set V := (wordChords u).image (Sym2.map (Raw.reheight fun _ : Fin 1 => pos)) with hV
  have hVvalid : Raw.IsValid V := isValid_image_wordChords hu hpos
  -- the end points of `V` lie at the heights of the places of the word other than `p`
  have hpts : ∀ z ∈ Raw.points V, ∃ j, j < m ∧ j ≠ p ∧ z.2 = 4 * (m - j) + 2 := by
    intro z hz
    obtain ⟨j, hj, ⟨k, hk, hkj, hkl⟩, hzj⟩ := exists_of_mem_points_image_wordChords hz
    refine ⟨j, hj, ?_, hzj⟩
    rintro rfl
    rw [hp] at hkl
    exact hkj (eq_of_count_eq_one hu1 hkl hp)
  have hmod : ∀ z ∈ Raw.points V, z.2 % 4 = 2 := by
    intro z hz
    obtain ⟨j, -, -, hzj⟩ := hpts z hz
    omega
  have hxV : ((0 : Fin 1), pos p) ∉ Raw.points V := by
    intro h
    obtain ⟨j, hj, hjp, hzj⟩ := hpts _ h
    simp only [hposdef] at hzj
    omega
  have key := sum_of_insert_eq_of_window' R hVvalid hmod (x := ((0 : Fin 1), pos p))
    (by simp only [hposdef]; omega) hxV {0} (lo := 1) rfl (m + 1)
    (by
      intro b _
      refine ⟨fun h => ?_, fun h => ?_⟩
      · obtain ⟨j, hj, -, hzj⟩ := hpts _ h
        simp only at hzj
        omega
      · have := congrArg Prod.snd h
        simp only [hposdef] at this
        omega)
    (by
      intro b _
      refine ⟨fun h => ?_, fun h => ?_⟩
      · obtain ⟨j, hj, -, hzj⟩ := hpts _ h
        simp only at hzj
        omega
      · have := congrArg Prod.snd h
        simp only [hposdef] at this
        omega)
    (by
      intro c hc z _ w hw _
      obtain ⟨j, hj, -, hzj⟩ := hpts w (Raw.mem_points.mpr ⟨c, hc, hw⟩)
      exact ⟨Finset.mem_singleton.mpr (Subsingleton.elim _ _), by omega, by omega⟩)
  rw [Finset.sum_singleton, Finset.sum_singleton] at key
  have e1 : cutDiagram (a :: u) =
      Diagram.ofRaw (insert s((0, pos p), (0, 1 + 4 * (m + 1) + 1)) V) := by
    rw [← List.insertIdx_zero (xs := u) (x := a)]
    refine cutDiagram_insertIdx hu1 hu2 hp (Nat.zero_le _) hpos (fun j hj => absurd hj (by omega))
      fun j _ hj => ?_
    simp only [hposdef]
    omega
  have e2 : cutDiagram (u ++ [a]) = Diagram.ofRaw (insert s((0, pos p), (0, 1 + 1)) V) := by
    rw [← List.insertIdx_length_self (l := u) (x := a)]
    refine cutDiagram_insertIdx hu1 hu2 hp le_rfl hpos (fun j hj => ?_)
      fun j hj hj' => absurd hj' (by omega)
    simp only [hposdef]
    omega
  rw [e1, e2]
  exact key.symm

/-- The diagrams of the four Gauss words of a four-term relation on a circle satisfy the
four-term relation on the strand: here the letter `b` stands at one place of the word `l`, the
letter `a` at the two places `i₁` and `i₂`, and a second letter `b` is put in just before and
just after each of these two places. -/
theorem of_cutDiagram_fourTerm {l : List ℕ} {a b : ℕ} (hl1 : l.count b = 1)
    (hl2 : ∀ x, x ≠ b → l.count x ≤ 2) {i₁ i₂ : ℕ} (h₁ : l[i₁]? = some a)
    (h₂ : l[i₂]? = some a) (hne : i₁ ≠ i₂) :
    of R (Fin 1) (cutDiagram (l.insertIdx i₁ b))
        - of R (Fin 1) (cutDiagram (l.insertIdx (i₁ + 1) b))
        + of R (Fin 1) (cutDiagram (l.insertIdx i₂ b))
        - of R (Fin 1) (cutDiagram (l.insertIdx (i₂ + 1) b)) = 0 := by
  obtain ⟨p, hp⟩ := List.mem_iff_getElem?.mp (List.count_pos_iff.mp (by omega : 0 < l.count b))
  have hpl : p < l.length := (List.getElem?_eq_some_iff.mp hp).1
  have hi₁ : i₁ < l.length := (List.getElem?_eq_some_iff.mp h₁).1
  have hi₂ : i₂ < l.length := (List.getElem?_eq_some_iff.mp h₂).1
  have hab : a ≠ b := by
    rintro rfl
    exact hne ((eq_of_count_eq_one hl1 h₁ hp).trans (eq_of_count_eq_one hl1 h₂ hp).symm)
  have hi₁p : i₁ ≠ p := by
    rintro rfl
    rw [hp] at h₁
    exact hab (Option.some.inj h₁).symm
  have hi₂p : i₂ ≠ p := by
    rintro rfl
    rw [hp] at h₂
    exact hab (Option.some.inj h₂).symm
  have hl : ∀ x, l.count x ≤ 2 := by
    intro x
    by_cases hx : x = b
    · rw [hx, hl1]
      omega
    · exact hl2 x hx
  set L := l.length with hL
  set pos : ℕ → ℕ := fun j => if j = p then 4 * (L - j) + 4 else 4 * (L - j) + 2 with hposdef
  have hpos : ∀ j j', j < j' → j' < l.length → pos j' < pos j := by
    intro j j' hjj' hj'
    simp only [hposdef]
    split_ifs <;> omega
  have hposp : pos p = 4 * (L - p) + 4 := if_pos rfl
  have hposne : ∀ j, j ≠ p → pos j = 4 * (L - j) + 2 := fun j hj => if_neg hj
  set V := (wordChords l).image (Sym2.map (Raw.reheight fun _ : Fin 1 => pos)) with hV
  have hVvalid : Raw.IsValid V := isValid_image_wordChords hl hpos
  have hmod : ∀ z ∈ Raw.points V, z.2 % 4 = 2 := by
    intro z hz
    obtain ⟨j, hj, ⟨k, hk, hkj, hkl⟩, hzj⟩ := exists_of_mem_points_image_wordChords hz
    have hjp : j ≠ p := by
      rintro rfl
      rw [hp] at hkl
      exact hkj (eq_of_count_eq_one hl1 hkl hp)
    rw [hzj, hposne j hjp]
    omega
  have hPQ : s(((0 : Fin 1), 4 * (L - i₁) + 2), ((0 : Fin 1), 4 * (L - i₂) + 2)) ∈ V := by
    refine Finset.mem_image.mpr ⟨s((0, i₁), (0, i₂)),
      mk_mem_wordChords hi₁ hi₂ hne (h₁.trans h₂.symm), ?_⟩
    rw [Sym2.map_mk]
    show s(((0 : Fin 1), pos i₁), ((0 : Fin 1), pos i₂)) = _
    rw [hposne i₁ hi₁p, hposne i₂ hi₂p]
  have quad : of R (Fin 1) (Diagram.ofRaw (insert s((0, pos p), (0, 4 * (L - i₁) + 2 - 1)) V))
        + of R (Fin 1) (Diagram.ofRaw (insert s((0, pos p), (0, 4 * (L - i₂) + 2 - 1)) V))
      = of R (Fin 1) (Diagram.ofRaw (insert s((0, pos p), (0, 4 * (L - i₁) + 2 + 1)) V))
        + of R (Fin 1) (Diagram.ofRaw (insert s((0, pos p), (0, 4 * (L - i₂) + 2 + 1)) V)) :=
    of_isFourTermQuad R
      (T := Diagram.rawFourTerm V ((0 : Fin 1), 4 * (L - i₁) + 2) ((0 : Fin 1), 4 * (L - i₂) + 2)
        ((0 : Fin 1), pos p))
      ⟨V, _, _, _, hVvalid, hmod, hPQ, by rw [hposp]; omega, rfl⟩
  -- the diagrams of the word with the new letter just before and just after a place
  have before : ∀ i, i < l.length → i ≠ p → cutDiagram (l.insertIdx i b) =
      Diagram.ofRaw (insert s((0, pos p), (0, 4 * (L - i) + 2 + 1)) V) := by
    intro i hi hip
    refine cutDiagram_insertIdx hl1 hl2 hp hi.le hpos (fun j hj => ?_) fun j hj hj' => ?_
    · simp only [hposdef]
      split_ifs <;> omega
    · simp only [hposdef]
      split_ifs with hjp
      · have : j ≠ i := fun e => hip (e ▸ hjp)
        omega
      · omega
  have after : ∀ i, i < l.length → i ≠ p → cutDiagram (l.insertIdx (i + 1) b) =
      Diagram.ofRaw (insert s((0, pos p), (0, 4 * (L - i) + 2 - 1)) V) := by
    intro i hi hip
    refine cutDiagram_insertIdx hl1 hl2 hp (Nat.succ_le_of_lt hi) hpos (fun j hj => ?_)
      fun j hj hj' => ?_
    · simp only [hposdef]
      split_ifs <;> omega
    · simp only [hposdef]
      split_ifs <;> omega
  rw [before i₁ hi₁ hi₁p, after i₁ hi₁ hi₁p, before i₂ hi₂ hi₂p, after i₂ hi₂ hi₂p]
  rw [sub_add_eq_add_sub, sub_sub, sub_eq_zero]
  exact quad.symm

/-- The closure of the diagram of a Gauss word is the class of the word. -/
theorem closure_of_cutDiagram {l : List ℕ} (hl : ∀ x ∈ l, l.count x = 2) :
    closure R [0] (of R (Fin 1) (cutDiagram l)) = Space.ofWords R (fun _ : Fin 1 => l) := by
  have ho : ∀ s : Fin 1, s ∈ [(0 : Fin 1)] := fun s => by
    rw [Subsingleton.elim s 0]
    exact List.mem_singleton_self 0
  have hl2 : ∀ a, l.count a ≤ 2 := by
    intro a
    by_cases ha : a ∈ l
    · exact (hl a ha).le
    · rw [List.count_eq_zero_of_not_mem ha]
      omega
  set L := l.length with hL
  set ρ : Fin 1 × ℕ → Fin 1 × ℕ := Raw.reheight fun _ i => L - 1 - i with hρ
  have hvalid : Raw.IsValid ((wordChords l).image (Sym2.map ρ)) :=
    isValid_image_wordChords hl2 fun i j hij hj => by omega
  have hU : IsChordSet (wordChords l) :=
    ⟨(isValid_wordChords hl2).1, fun c hc c' hc' x hx hx' =>
      (isValid_wordChords hl2).eq_of_mem hc hc' hx hx'⟩
  -- every place of the word is an end point
  have hpts : ∀ z : Fin 1 × ℕ, z ∈ chordPoints (wordChords l) ↔ z.2 < L := by
    intro z
    show z ∈ Raw.points (wordChords l) ↔ _
    rw [mem_points_wordChords]
    exact ⟨fun h => h.1, fun h => ⟨h, exists_ne_of_count_eq_two h (hl _ (List.getElem_mem h))⟩⟩
  set pts : List (Fin 1 × ℕ) := (List.range L).map fun i => ((0 : Fin 1), i) with hptsdef
  have hword : lineWord ((wordChords l).image (Sym2.map (walkKey [0] ∘ ρ)))
      = firstPlaces (pts.map (chordsAt (wordChords l))) := by
    refine lineWord_image_of_sort ?_ ?_ ?_
    · -- the places on the closed curve of different end points are different
      intro x hx y hy hxy
      have hx' := (hpts x).mp hx
      have hy' := (hpts y).mp hy
      have h1 := walkKey_injective ho hxy
      have h2 : L - 1 - x.2 = L - 1 - y.2 := congrArg Prod.snd h1
      exact Prod.ext (Subsingleton.elim _ _) (by omega)
    · intro x hx
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
      exact (hpts _).mpr (List.mem_range.mp hi)
    · refine sort_eq_of_pairwise_lt ?_ fun z => ?_
      · rw [hptsdef, List.map_map, List.pairwise_map]
        refine List.pairwise_lt_range.imp_of_mem fun {i j} hi hj hij => ?_
        rw [List.mem_range] at hi hj
        show walkKey [0] (ρ (0, i)) < walkKey [0] (ρ (0, j))
        rw [walkKey_lt_walkKey]
        refine Or.inr ⟨rfl, ?_⟩
        show L - 1 - j < L - 1 - i
        omega
      · rw [Finset.mem_image, List.mem_map]
        constructor
        · rintro ⟨x, hx, rfl⟩
          obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
          exact ⟨_, (hpts _).mpr (List.mem_range.mp hi), rfl⟩
        · rintro ⟨x, hx, rfl⟩
          refine ⟨x, List.mem_map.mpr ⟨x.2, List.mem_range.mpr ((hpts x).mp hx), ?_⟩, rfl⟩
          exact Prod.ext (Subsingleton.elim _ _) rfl
  have hlen : (pts.map (chordsAt (wordChords l))).length = l.length := by
    rw [List.length_map, hptsdef, List.length_map, List.length_range]
  have hfirst : firstPlaces (pts.map (chordsAt (wordChords l))) = firstPlaces l := by
    refine firstPlaces_congr hlen fun i j hi hj => ?_
    have hi' : i < L := lt_of_lt_of_eq hi hlen
    have hj' : j < L := lt_of_lt_of_eq hj hlen
    simp only [hptsdef, List.getElem_map, List.getElem_range]
    constructor
    · intro h
      obtain ⟨k, hk, hki, hkl⟩ := exists_ne_of_count_eq_two hi' (hl _ (List.getElem_mem hi'))
      have hc := mk_mem_wordChords hk hi' hki hkl
      have hmem : s(((0 : Fin 1), k), ((0 : Fin 1), i)) ∈ chordsAt (wordChords l) (0, i) :=
        Finset.mem_filter.mpr ⟨hc, Sym2.mem_mk_right _ _⟩
      rw [h] at hmem
      rcases Sym2.mem_iff.mp (Finset.mem_filter.mp hmem).2 with e | e
      · have : j = k := congrArg Prod.snd e
        subst this
        rw [List.getElem?_eq_getElem hj', List.getElem?_eq_getElem hi', Option.some.injEq] at hkl
        exact hkl.symm
      · have : j = i := congrArg Prod.snd e
        subst this
        rfl
    · intro h
      by_cases hij : i = j
      · subst hij
        rfl
      · have hc := mk_mem_wordChords hi' hj' hij (by
          rw [List.getElem?_eq_getElem hi', List.getElem?_eq_getElem hj', h])
        rw [hU.chordsAt_eq hc (Sym2.mem_mk_left _ _), hU.chordsAt_eq hc (Sym2.mem_mk_right _ _)]
  rw [closure_of_eq_ofWords R ho]
  unfold cutDiagram
  rw [Diagram.closureWord_ofRaw ho hvalid, Finset.image_image, ← Sym2.map_comp, hword, hfirst]
  have := Space.ofWords_firstPlaces R l id fun s _ t _ h => h
  rw [List.map_id] at this
  exact this

/-- The class of the diagram of a Gauss word does not change when the word is rotated: the
diagram on a circle can be cut open at any point. -/
theorem of_cutDiagram_rotate {l : List ℕ} (hl : ∀ x ∈ l, l.count x = 2) (n : ℕ) :
    of R (Fin 1) (cutDiagram (l.rotate n)) = of R (Fin 1) (cutDiagram l) := by
  induction n generalizing l with
  | zero => rw [List.rotate_zero]
  | succ n ih =>
    cases l with
    | nil => rw [List.rotate_nil]
    | cons a u =>
      have hcount : ∀ x, (u ++ [a]).count x = (a :: u).count x := fun x =>
        (List.perm_append_singleton a u).count_eq x
      have hl' : ∀ x ∈ u ++ [a], (u ++ [a]).count x = 2 := by
        intro x hx
        rw [hcount]
        refine hl x ?_
        rcases List.mem_append.mp hx with h | h
        · exact List.mem_cons_of_mem _ h
        · rw [List.mem_singleton.mp h]
          exact List.mem_cons_self
      rw [List.rotate_cons_succ, ih hl']
      refine of_cutDiagram_append_singleton R ?_ fun x hx => ?_
      · have := hl a List.mem_cons_self
        rw [List.count_cons_self] at this
        omega
      · by_cases hxu : x ∈ u
        · have := hl x (List.mem_cons_of_mem _ hxu)
          rw [List.count_cons_of_ne (Ne.symm hx)] at this
          omega
        · rw [List.count_eq_zero_of_not_mem hxu]
          omega

/-- Closing the strand of chord diagrams on one strand is a bijection onto the space of chord
diagrams on a circle, modulo the four-term relations on both sides: the chord diagrams on a
line and on a circle span the same space. -/
theorem closure_single_bijective :
    Function.Bijective
      (closure R [0] : ChordAlgebra R (Fin 1) →ₗ[R] ChordDiagram.Space R 1) := by
  have ho : ∀ s : Fin 1, s ∈ [(0 : Fin 1)] := fun s => by
    rw [Subsingleton.elim s 0]
    exact List.mem_singleton_self 0
  -- the inverse cuts a circle open; its value at a Gauss code is the diagram of the word
  set f : (Fin 1 → List ℕ) → ChordAlgebra R (Fin 1) :=
    fun w => of R (Fin 1) (cutDiagram (w 0)) with hf
  have hcode : ∀ {w : Fin 1 → List ℕ}, IsCode w → ∀ x ∈ w 0, (w 0).count x = 2 := by
    intro w hw
    rw [isCode_iff_flat, flat_fin_one] at hw
    exact hw
  have hrot : ∀ (w : Fin 1 → List ℕ) (r : Fin 1 → ℕ), IsCode w →
      f (fun c => (w c).rotate (r c)) = f w :=
    fun w r hw => of_cutDiagram_rotate R (hcode hw) (r 0)
  have hmap : ∀ (w : Fin 1 → List ℕ) (g : ℕ → ℕ), IsCode w →
      (∀ a ∈ flat w, ∀ b ∈ flat w, g a = g b → a = b) → f (fun c => (w c).map g) = f w := by
    intro w g _ hg
    rw [flat_fin_one] at hg
    show of R (Fin 1) (cutDiagram ((w 0).map g)) = _
    rw [cutDiagram_map hg]
  have hlift : ∀ {w : Fin 1 → List ℕ} (hw : IsCode w),
      OnCircles.lift f (OnCircles.mk w hw) = f w := fun hw => OnCircles.lift_mk f hrot hmap hw
  have hval : ∀ (w : Fin 1 → List ℕ) (i b : ℕ),
      f (insertAt w 0 i b) = of R (Fin 1) (cutDiagram ((w 0).insertIdx i b)) := by
    intro w i b
    show of R (Fin 1) (cutDiagram (insertAt w 0 i b 0)) = _
    unfold insertAt
    rw [Function.update_self]
  obtain ⟨ε, hε⟩ := Space.exists_linearMap_of_diagram (R := R) (OnCircles.lift f) (by
    intro w a b c₁ c₂ i₁ i₂ h₁ h₂ h₃ h₄ ha₁ ha₂ hne
    rw [hlift h₁, hlift h₂, hlift h₃, hlift h₄]
    obtain rfl : c₁ = 0 := Subsingleton.elim _ _
    obtain rfl : c₂ = 0 := Subsingleton.elim _ _
    have hi₁ : i₁ < (w 0).length := (List.getElem?_eq_some_iff.mp ha₁).1
    have hmiss : IsCodeMissing w b := IsCodeMissing.of_isCode_insertAt hi₁.le h₁
    unfold IsCodeMissing at hmiss
    rw [flat_fin_one] at hmiss
    show f (insertAt w 0 i₁ b) - f (insertAt w 0 (i₁ + 1) b) + f (insertAt w 0 i₂ b)
      - f (insertAt w 0 (i₂ + 1) b) = 0
    rw [hval, hval, hval, hval]
    refine of_cutDiagram_fourTerm R hmiss.1 (fun x hx => ?_) ha₁ ha₂ fun e => hne (by rw [e])
    by_cases hxw : x ∈ w 0
    · exact (hmiss.2 x hxw hx).le
    · rw [List.count_eq_zero_of_not_mem hxw]
      omega)
  -- cutting open after closing gives the diagram back
  have hleft : ε.comp (closure R [0]) = LinearMap.id := by
    refine LinearMap.ext_on (span_range_of R) ?_
    rintro _ ⟨D, rfl⟩
    rw [LinearMap.comp_apply, closure_of R ho, hε, hlift, LinearMap.id_apply]
    show of R (Fin 1) (cutDiagram (D.closureWord [0])) = _
    rw [cutDiagram_closureWord]
  -- closing after cutting open gives the diagram on the circle back
  have hright : (closure R [0]).comp ε = LinearMap.id := by
    refine Space.hom_ext fun D => ?_
    obtain ⟨w, hw, rfl⟩ := OnCircles.exists_mk D
    rw [LinearMap.comp_apply, hε, hlift hw, LinearMap.id_apply]
    show closure R [0] (of R (Fin 1) (cutDiagram (w 0))) = _
    rw [closure_of_cutDiagram R (hcode hw), ← Space.ofWords_of_isCode (R := R) hw]
    congr 1
    funext c
    rw [Subsingleton.elim c 0]
  exact ⟨Function.LeftInverse.injective (g := ε) fun x => LinearMap.congr_fun hleft x,
    Function.RightInverse.surjective (g := ε) fun x => LinearMap.congr_fun hright x⟩

end ChordAlgebra

end StrandChord
