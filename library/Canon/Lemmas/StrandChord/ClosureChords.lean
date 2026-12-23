/-
The closure of a product of chords between strands.
-/
import Canon.Lemmas.StrandChord.Closure
import Canon.Lemmas.StrandChord.Chords

/-!
# The closure of a product of chords

* `StrandChord.Diagram.closureWord_eq_firstPlaces`: the Gauss word of the closure of a diagram,
  read strand by strand, each strand from the top.
* `StrandChord.Diagram.closureWord_prod_chord`: the Gauss word of the closure of a product of
  chords between different strands lists, strand by strand, the chords that end on the strand,
  in the order of the product.
-/

namespace StrandChord

open ChordDiagram

variable {ι : Type*} [DecidableEq ι]

namespace Diagram

/-- The letters of a strand of a diagram: the sets of chords that end at its end points, read
from the top of the strand. -/
def strandLetters (D : Diagram ι) (x : ι) : List (Finset (Sym2 (ι × ℕ))) :=
  (List.range (D.count x)).reverse.map fun h => chordsAt D.chords (x, h)

/-- The Gauss word of the closure of a diagram, read strand by strand: when the list `o` holds
every strand once, it is the word of first places of the letters of the strands, in the order of
the list. -/
theorem closureWord_eq_firstPlaces {o : List ι} (ho : ∀ s, s ∈ o) (hnd : o.Nodup)
    (D : Diagram ι) : D.closureWord o = firstPlaces (o.flatMap D.strandLetters) := by
  set l : List (ι × ℕ) :=
    o.flatMap fun x => (List.range (D.count x)).reverse.map fun h => (x, h) with hl
  have hmem : ∀ z : ι × ℕ, z ∈ l ↔ z ∈ chordPoints D.chords := by
    intro z
    rw [hl, List.mem_flatMap]
    constructor
    · rintro ⟨x, -, hz⟩
      obtain ⟨h, hh, rfl⟩ := List.mem_map.mp hz
      rw [List.mem_reverse, List.mem_range] at hh
      exact (D.mem_points_iff x h).mpr hh
    · intro hz
      refine ⟨z.1, ho z.1, List.mem_map.mpr ⟨z.2, ?_, rfl⟩⟩
      rw [List.mem_reverse, List.mem_range]
      exact (D.mem_points_iff z.1 z.2).mp hz
  have hidx : o.Pairwise fun x x' => o.idxOf x < o.idxOf x' := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    rw [hnd.idxOf_getElem i hi, hnd.idxOf_getElem j hj]
    exact hij
  have hsorted : (l.map (walkKey o)).Pairwise (· < ·) := by
    rw [List.pairwise_map, hl, List.pairwise_flatMap]
    refine ⟨fun x _ => ?_, hidx.imp ?_⟩
    · rw [List.pairwise_map, List.pairwise_reverse]
      refine (List.pairwise_lt_range (n := D.count x)).imp ?_
      intro a b hab
      exact walkKey_lt_walkKey.mpr (Or.inr ⟨rfl, hab⟩)
    · intro x x' hxx' p hp q hq
      obtain ⟨h, -, rfl⟩ := List.mem_map.mp hp
      obtain ⟨h', -, rfl⟩ := List.mem_map.mp hq
      exact walkKey_lt_walkKey.mpr (Or.inl hxx')
  have hs : ((chordPoints D.chords).image (walkKey o)).sort (· ≤ ·) = l.map (walkKey o) := by
    refine sort_eq_of_pairwise_lt hsorted fun z => ?_
    rw [List.mem_map, Finset.mem_image]
    exact ⟨fun ⟨p, hp, e⟩ => ⟨p, (hmem p).mp hp, e⟩, fun ⟨p, hp, e⟩ => ⟨p, (hmem p).mpr hp, e⟩⟩
  unfold closureWord
  rw [lineWord_image_of_sort (walkKey_injective ho).injOn (fun x hx => (hmem x).mp hx) hs, hl,
    List.map_flatMap]
  congr 2
  funext x
  rw [List.map_map]
  rfl

/-- The chords of a chord between two different strands stacked on a diagram: one more chord,
which ends on top of the two strands. -/
theorem chords_chord_mul {a b : ι} (hab : a ≠ b) (D : Diagram ι) :
    (chord a b * D).chords = insert s((a, D.count a), (b, D.count b)) D.chords := by
  rw [chords_mul, chords_chord hab, Finset.image_singleton, Sym2.map_mk, Finset.union_comm,
    ← Finset.insert_eq]
  simp only [zero_add]

/-- The chord put on top of a diagram is not a chord of the diagram. -/
theorem top_chord_notMem (a b : ι) (D : Diagram ι) :
    s((a, D.count a), (b, D.count b)) ∉ D.chords := by
  intro h
  have h1 : (a, D.count a) ∈ Raw.points D.chords :=
    Raw.mem_points.mpr ⟨_, h, Sym2.mem_mk_left _ _⟩
  exact lt_irrefl _ ((D.mem_points_iff a (D.count a)).mp h1)

/-- The letters of a strand after a chord between two different strands is stacked on a
diagram: the two strands of the chord get the new chord as their first letter. -/
theorem strandLetters_chord_mul {a b : ι} (hab : a ≠ b) (D : Diagram ι) (x : ι) :
    (chord a b * D).strandLetters x
      = (if a = x ∨ b = x then [{s((a, D.count a), (b, D.count b))}] else [])
        ++ D.strandLetters x := by
  have hold : ∀ h, h < D.count x →
      chordsAt (insert s((a, D.count a), (b, D.count b)) D.chords) (x, h)
        = chordsAt D.chords (x, h) := by
    intro h hh
    unfold chordsAt
    rw [Finset.filter_insert, if_neg]
    intro hmem
    rcases Sym2.mem_iff.mp hmem with e | e
    · have h1 : x = a := (Prod.mk.inj e).1
      have h2 : h = D.count a := (Prod.mk.inj e).2
      rw [← h1] at h2
      omega
    · have h1 : x = b := (Prod.mk.inj e).1
      have h2 : h = D.count b := (Prod.mk.inj e).2
      rw [← h1] at h2
      omega
  have hmap : (List.range (D.count x)).reverse.map
        (fun h => chordsAt (insert s((a, D.count a), (b, D.count b)) D.chords) (x, h))
      = D.strandLetters x := by
    refine List.map_congr_left fun h hh => ?_
    rw [List.mem_reverse, List.mem_range] at hh
    exact hold h hh
  unfold strandLetters at hmap ⊢
  rw [count_mul, count_chord hab, chords_chord_mul hab]
  by_cases hx : a = x ∨ b = x
  · have hx' : x = a ∨ x = b := hx.imp Eq.symm Eq.symm
    rw [if_pos hx, if_pos hx', add_comm, List.range_succ, List.reverse_append,
      List.reverse_singleton, List.singleton_append, List.map_cons, hmap, List.singleton_append]
    congr 1
    ext c
    simp only [chordsAt, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | hc, h⟩
      · rfl
      · exact absurd ((D.mem_points_iff x (D.count x)).mp (Raw.mem_points.mpr ⟨c, hc, h⟩))
          (lt_irrefl _)
    · rintro rfl
      refine ⟨Or.inl rfl, ?_⟩
      rcases hx with rfl | rfl
      · exact Sym2.mem_mk_left _ _
      · exact Sym2.mem_mk_right _ _
  · have hx' : ¬ (x = a ∨ x = b) := fun h => hx (h.imp Eq.symm Eq.symm)
    rw [if_neg hx, if_neg hx', zero_add, List.nil_append, hmap]

/-- The letters of the strands of a product of chords between different strands: on every
strand, the chords that end on it, in the order of the product, each named by its set. -/
theorem exists_strandLetters_prod_chord {T : Type*} [DecidableEq T] (cs : List (T × ι × ι))
    (hcs : ∀ c ∈ cs, c.2.1 ≠ c.2.2) (hT : (cs.map Prod.fst).Nodup) :
    ∃ g : T → Finset (Sym2 (ι × ℕ)),
      (∀ t ∈ cs.map Prod.fst, ∃ c ∈ ((cs.map fun c => chord c.2.1 c.2.2).prod).chords, g t = {c}) ∧
      (∀ t ∈ cs.map Prod.fst, ∀ t' ∈ cs.map Prod.fst, g t = g t' → t = t') ∧
      ∀ x, ((cs.map fun c => chord c.2.1 c.2.2).prod).strandLetters x
        = ((cs.filter fun c => c.2.1 = x ∨ c.2.2 = x).map Prod.fst).map g := by
  induction cs with
  | nil =>
    refine ⟨fun _ => ∅, by simp, by simp, fun x => ?_⟩
    simp [strandLetters]
  | cons c cs ih =>
    have hcs' : ∀ c' ∈ cs, c'.2.1 ≠ c'.2.2 := fun c' hc' => hcs c' (List.mem_cons_of_mem _ hc')
    rw [List.map_cons, List.nodup_cons] at hT
    obtain ⟨g, hg1, hg2, hg3⟩ := ih hcs' hT.2
    have hab : c.2.1 ≠ c.2.2 := hcs c List.mem_cons_self
    set P := (cs.map fun c => chord c.2.1 c.2.2).prod with hP
    set c₀ : Sym2 (ι × ℕ) := s((c.2.1, P.count c.2.1), (c.2.2, P.count c.2.2)) with hc₀
    have hc₀P : c₀ ∉ P.chords := top_chord_notMem _ _ P
    have hne : ∀ t ∈ cs.map Prod.fst, t ≠ c.1 := fun t ht e => hT.1 (e ▸ ht)
    have hgt : ∀ t ∈ cs.map Prod.fst, Function.update g c.1 {c₀} t = g t := fun t ht =>
      Function.update_of_ne (hne t ht) _ _
    have hgc : Function.update g c.1 {c₀} c.1 = {c₀} := Function.update_self _ _ _
    have hchords : (chord c.2.1 c.2.2 * P).chords = insert c₀ P.chords := chords_chord_mul hab P
    refine ⟨Function.update g c.1 {c₀}, ?_, ?_, fun x => ?_⟩
    · intro t ht
      rw [List.map_cons, List.prod_cons, hchords]
      rcases List.mem_cons.mp ht with rfl | ht
      · exact ⟨c₀, Finset.mem_insert_self _ _, hgc⟩
      · obtain ⟨c', hc', e⟩ := hg1 t ht
        exact ⟨c', Finset.mem_insert_of_mem hc', (hgt t ht).trans e⟩
    · intro t ht t' ht' h
      rcases List.mem_cons.mp ht with rfl | ht <;> rcases List.mem_cons.mp ht' with rfl | ht'
      · rfl
      · obtain ⟨c', hc', e⟩ := hg1 t' ht'
        rw [hgc, hgt t' ht', e, Finset.singleton_inj] at h
        exact absurd (h ▸ hc') hc₀P
      · obtain ⟨c', hc', e⟩ := hg1 t ht
        rw [hgc, hgt t ht, e, Finset.singleton_inj] at h
        exact absurd (h ▸ hc') hc₀P
      · rw [hgt t ht, hgt t' ht'] at h
        exact hg2 t ht t' ht' h
    · rw [List.map_cons, List.prod_cons, strandLetters_chord_mul hab P x, hg3 x]
      have hmap : ((cs.filter fun c => c.2.1 = x ∨ c.2.2 = x).map Prod.fst).map
            (Function.update g c.1 {c₀})
          = ((cs.filter fun c => c.2.1 = x ∨ c.2.2 = x).map Prod.fst).map g := by
        refine List.map_congr_left fun t ht => hgt t ?_
        obtain ⟨c', hc', rfl⟩ := List.mem_map.mp ht
        exact List.mem_map.mpr ⟨c', List.mem_of_mem_filter hc', rfl⟩
      by_cases hx : c.2.1 = x ∨ c.2.2 = x
      · rw [if_pos hx, List.filter_cons_of_pos (by simpa using hx), List.map_cons, List.map_cons,
          hgc, hmap, List.singleton_append]
      · rw [if_neg hx, List.filter_cons_of_neg (by simpa using hx), hmap, List.nil_append]

/-- **The closure of a product of chords.** For a list of chords between different strands,
named without repetition, and a list `o` that holds every strand once, the Gauss word of the
closure of the product of the chords is the word of first places of the word that lists, strand
by strand in the order of `o`, the names of the chords that end on the strand, in the order of
the product. -/
theorem closureWord_prod_chord {T : Type*} [DecidableEq T] {o : List ι} (ho : ∀ s, s ∈ o)
    (hnd : o.Nodup) (cs : List (T × ι × ι)) (hcs : ∀ c ∈ cs, c.2.1 ≠ c.2.2)
    (hT : (cs.map Prod.fst).Nodup) :
    ((cs.map fun c => chord c.2.1 c.2.2).prod).closureWord o
      = firstPlaces
        (o.flatMap fun x => (cs.filter fun c => c.2.1 = x ∨ c.2.2 = x).map Prod.fst) := by
  obtain ⟨g, -, hg2, hg3⟩ := exists_strandLetters_prod_chord cs hcs hT
  rw [closureWord_eq_firstPlaces ho hnd]
  have h : o.flatMap ((cs.map fun c => chord c.2.1 c.2.2).prod).strandLetters
      = (o.flatMap fun x => (cs.filter fun c => c.2.1 = x ∨ c.2.2 = x).map Prod.fst).map g := by
    rw [List.map_flatMap]
    congr 1
    funext x
    exact hg3 x
  rw [h]
  refine firstPlaces_map _ g ?_
  intro t ht t' ht' e
  have hmem : ∀ u ∈ o.flatMap (fun x => (cs.filter fun c => c.2.1 = x ∨ c.2.2 = x).map Prod.fst),
      u ∈ cs.map Prod.fst := by
    intro u hu
    obtain ⟨x, -, hu⟩ := List.mem_flatMap.mp hu
    obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hu
    exact List.mem_map.mpr ⟨c', List.mem_of_mem_filter hc', rfl⟩
  exact hg2 t (hmem t ht) t' (hmem t' ht') e

end Diagram

end StrandChord
