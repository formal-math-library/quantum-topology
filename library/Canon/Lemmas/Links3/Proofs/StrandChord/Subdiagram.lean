import Canon.Lemmas.FurtherTheory.StringLinkIntegral.SplitFeet
import Canon.Lemmas.Links3.Proofs.StrandChord.WordChords
import Canon.Lemmas.StrandChord.Sliding
import Canon.Published3.ChordDiagram.Subdiagram

/-!
# Sub-diagrams of a chord diagram that is given by its feet

A chord diagram on `m` strands with `d` numbered chords can be given by the lists `W i` of the feet
of its chords along the strands.  The lists `keepFeet f W` of the feet of a family `f` of chords
give the official sub-diagram `Published3.chordSubdiagram` that the chords of the family span.

## Main results

* `Published3.Links.ChordSubdiagram.diagram`: the chord diagram with given lists of feet.
* `Published3.Links.ChordSubdiagram.diagram_keepFeet`: the lists of the feet of a family of chords
  give the sub-diagram of this family.
-/

open Finset StrandChord StrandChord.Diagram
open FurtherTheory.StringLinkIntegral Kontsevich.stringLinkIntegral

namespace Published3.Links.ChordSubdiagram

section List

variable {β γ : Type*} {g : β → Option γ} {l : List β} {k : ℕ} {b : β} {c : γ}

/-- A kept element of a list stands in the list of the kept elements behind those that come
before it. -/
theorem getElem?_filterMap_take (hb : l[k]? = some b) (hc : g b = some c) :
    (l.filterMap g)[((l.take k).filterMap g).length]? = some c := by
  obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.1 hb
  conv_lhs => rw [← List.take_append_drop k l, List.drop_eq_getElem_cons hk, List.filterMap_append,
    List.filterMap_cons_some hc]
  simp

/-- A kept element has fewer kept elements before it than every later element. -/
theorem length_filterMap_take_lt {k' : ℕ} (hk : k < k') (hb : l[k]? = some b) (hc : g b = some c) :
    ((l.take k).filterMap g).length < ((l.take k').filterMap g).length := by
  obtain ⟨hkl, rfl⟩ := List.getElem?_eq_some_iff.1 hb
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt hk
  rw [Nat.add_assoc, List.take_add, List.drop_eq_getElem_cons hkl, List.take_succ_cons,
    List.filterMap_append, List.filterMap_cons_some hc, List.length_append, List.length_cons]
  omega

/-- The elements of the list of the kept elements come from the list, with as many kept elements
before them as their place says. -/
theorem exists_of_getElem?_filterMap {j : ℕ} (h : (l.filterMap g)[j]? = some c) :
    ∃ k b, l[k]? = some b ∧ g b = some c ∧ ((l.take k).filterMap g).length = j := by
  induction l generalizing j with
  | nil => simp at h
  | cons x l ih =>
    rcases hx : g x with _ | y
    · rw [List.filterMap_cons_none hx] at h
      obtain ⟨k, b, h1, h2, h3⟩ := ih h
      exact ⟨k + 1, b, by simpa using h1, h2, by simpa [List.filterMap_cons_none hx] using h3⟩
    · rw [List.filterMap_cons_some hx] at h
      rcases j with _ | j
      · exact ⟨0, x, rfl, hx.trans (by simpa using h), rfl⟩
      · obtain ⟨k, b, h1, h2, h3⟩ := ih (j := j) (by simpa using h)
        exact ⟨k + 1, b, by simpa using h1, h2, by simp [List.filterMap_cons_some hx, h3]⟩

end List

variable {m a d : ℕ}

/-- The names of the chords at the feet of a chord diagram, along the strands. -/
def names (W : Fin m → List (Fin d × Bool)) (i : Fin m) : List (Fin d) := (W i).map Prod.fst

/-- Every chord has two feet. -/
theorem sum_count_names {W : Fin m → List (Fin d × Bool)} (hW : IsFeetCode W) (c : Fin d) :
    ∑ i, (names W i).count c = 2 := by
  have h1 : ∀ l : List (Fin d × Bool),
      (l.map Prod.fst).count c = l.count (c, false) + l.count (c, true) := fun l => by
    induction l with
    | nil => rfl
    | cons g l ih =>
      obtain ⟨x, s⟩ := g
      rw [List.map_cons, List.count_cons, ih, List.count_cons, List.count_cons]
      by_cases hx : x = c <;> cases s <;> simp [hx] <;> omega
  have h2 : ∀ s, ∑ i, (W i).count (c, s) = 1 := fun s => by
    obtain ⟨i, hi⟩ := hW.2.2 (c, s)
    rw [sum_eq_single i (fun i' _ h => List.count_eq_zero.2 fun h' => hW.2.1 i' i h h' hi)
      fun h => absurd (mem_univ i) h]
    exact List.count_eq_one_of_mem (hW.1 i) hi
  simp only [names, h1, sum_add_distrib, h2]

/-- The chord diagram whose feet are listed along the strands by `W`. -/
def diagram (W : Fin m → List (Fin d × Bool)) : Diagram (Fin m) :=
  ofRaw (StrandWord.chords (names W))

/-- The chords of the diagram that belong to the family `f`: both feet carry the name `f y` of a
chord of the family. -/
def family (f : Fin a ↪ Fin d) (W : Fin m → List (Fin d × Bool)) : Finset (Sym2 (Fin m × ℕ)) :=
  (StrandWord.chords (names W)).filter fun c =>
    ∃ y, c.map (StrandWord.letter (names W)) = s(some (f y), some (f y))

/-- The place of a foot of a family of chords when the other feet are removed. -/
noncomputable def place (f : Fin a ↪ Fin d) (W : Fin m → List (Fin d × Bool)) (z : Fin m × ℕ) :
    Fin m × ℕ :=
  (z.1, (keepFeet f (fun i => (W i).take z.2) z.1).length)

/-- A foot of the chord `f y` becomes a foot of the chord `y` of the part. -/
theorem letter_place {f : Fin a ↪ Fin d} {W : Fin m → List (Fin d × Bool)} {z : Fin m × ℕ}
    {y : Fin a} (h : StrandWord.letter (names W) z = some (f y)) :
    StrandWord.letter (names (keepFeet f W)) (place f W z) = some y := by
  simp only [StrandWord.letter, names, List.getElem?_map, Option.map_eq_some_iff] at h ⊢
  obtain ⟨⟨x, s⟩, h, rfl⟩ := h
  exact ⟨(y, s), getElem?_filterMap_take h (by simp [Function.partialInv_left f.injective]), rfl⟩

/-- The feet of the family keep their order on each strand. -/
theorem place_lt {f : Fin a ↪ Fin d} {W : Fin m → List (Fin d × Bool)} {z z' : Fin m × ℕ}
    {y : Fin a} (h : StrandWord.letter (names W) z = some (f y)) (h1 : z.1 = z'.1)
    (h2 : z.2 < z'.2) : (place f W z).2 < (place f W z').2 := by
  simp only [StrandWord.letter, names, List.getElem?_map, Option.map_eq_some_iff] at h
  obtain ⟨⟨x, s⟩, h, rfl⟩ := h
  rw [place, place, ← h1]
  exact length_filterMap_take_lt (c := (y, s)) h2 h (by simp [Function.partialInv_left f.injective])

/-- Every foot of the chord `y` of the part comes from a foot of the chord `f y`. -/
theorem exists_place_eq {f : Fin a ↪ Fin d} {W : Fin m → List (Fin d × Bool)} {z : Fin m × ℕ}
    {y : Fin a} (h : StrandWord.letter (names (keepFeet f W)) z = some y) :
    ∃ z', StrandWord.letter (names W) z' = some (f y) ∧ place f W z' = z := by
  simp only [StrandWord.letter, names, List.getElem?_map, Option.map_eq_some_iff] at h
  obtain ⟨⟨x, s⟩, h, rfl⟩ := h
  obtain ⟨k, ⟨b, t⟩, h1, h2, h3⟩ := exists_of_getElem?_filterMap h
  obtain ⟨x', hx, h2⟩ := Option.map_eq_some_iff.1 h2
  obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h2
  obtain rfl := (f.injective.isPartialInv _ _).1 hx
  exact ⟨(z.1, k), by simp [StrandWord.letter, names, h1], Prod.ext rfl h3⟩

/-- **The sub-diagram spanned by a family of chords.**  The lists of the feet of a family of chords
of a chord diagram give the official sub-diagram spanned by the family. -/
theorem diagram_keepFeet (f : Fin a ↪ Fin d) {W : Fin m → List (Fin d × Bool)}
    (hW : IsFeetCode W) :
    diagram (keepFeet f W) = chordSubdiagram (diagram W) (family f W) := by
  have hJ : (diagram W).chords ∩ family f W = family f W := by
    rw [diagram, StrandWord.chords_ofRaw fun _ c _ => sum_count_names hW c]
    exact inter_eq_right.2 (filter_subset _ _)
  have hmem : ∀ u v, s(u, v) ∈ family f W ↔ u ≠ v ∧ ∃ y,
      StrandWord.letter (names W) u = some (f y) ∧
        StrandWord.letter (names W) v = some (f y) := fun u v => by
    simp only [family, mem_filter, StrandWord.mk_mem_chords, Sym2.map_mk, Sym2.eq_iff]
    constructor
    · rintro ⟨⟨h, -⟩, y, h' | h'⟩ <;> exact ⟨h, y, h'.1, h'.2⟩
    · rintro ⟨h, y, h1, h2⟩
      exact ⟨⟨h, f y, h1, h2⟩, y, .inl ⟨h1, h2⟩⟩
  have hpt : ∀ z ∈ Raw.points (family f W), ∃ y, StrandWord.letter (names W) z = some (f y) := by
    intro z hz
    obtain ⟨c, hc, v, rfl⟩ := Raw.mem_points.1 hz
    obtain ⟨-, y, hy, -⟩ := (hmem z v).1 hc
    exact ⟨y, hy⟩
  have hv : Raw.IsValid (family f W) :=
    Raw.IsValid.subset (StrandWord.isValid_chords fun _ c _ => sum_count_names hW c)
      (filter_subset _ _)
  rw [chordSubdiagram, hJ, ← ofRaw_image (φ := place f W) hv (fun _ _ => rfl)
    fun x hx y _ h1 h2 => (hpt x hx).elim fun _ h => place_lt h h1 h2]
  refine congrArg ofRaw (Finset.ext fun c => ?_)
  induction c using Sym2.ind with
  | _ u v =>
  rw [StrandWord.mk_mem_chords, mem_image]
  constructor
  · rintro ⟨hne, y, hu, hv⟩
    obtain ⟨u', hu', rfl⟩ := exists_place_eq hu
    obtain ⟨v', hv', rfl⟩ := exists_place_eq hv
    exact ⟨s(u', v'), (hmem u' v').2 ⟨fun h => hne (h ▸ rfl), y, hu', hv'⟩, rfl⟩
  · rintro ⟨c, hc, hcu⟩
    induction c using Sym2.ind with
    | _ u' v' =>
    obtain ⟨hne, y, hu, hv⟩ := (hmem u' v').1 hc
    have hne' : place f W u' ≠ place f W v' := fun h => by
      have h1 : u'.1 = v'.1 := (Prod.ext_iff.1 h).1
      rcases lt_trichotomy u'.2 v'.2 with hlt | heq | hlt
      · exact (place_lt hu h1 hlt).ne (congrArg Prod.snd h)
      · exact hne (Prod.ext h1 heq)
      · exact (place_lt hv h1.symm hlt).ne (congrArg Prod.snd h).symm
    rw [Sym2.map_mk, Sym2.eq_iff] at hcu
    rcases hcu with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hne', y, letter_place hu, letter_place hv⟩
    · exact ⟨hne'.symm, y, letter_place hv, letter_place hu⟩

end Published3.Links.ChordSubdiagram
