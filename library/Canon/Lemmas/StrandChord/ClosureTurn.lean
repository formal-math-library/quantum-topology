/-
The closure of a chord diagram on strands some of which are turned upside down.
-/
import Canon.Lemmas.StrandChord.ClosureChords
import Canon.Lemmas.StrandChord.ClosureGlue

/-!
# The closure after turning strands

Turning a strand of a chord diagram upside down reverses the order of its end points.  The
closure of the turned diagram therefore meets the end points of a turned strand from the bottom
to the top, and those of the other strands from the top to the bottom.

* `StrandChord.Diagram.closureWord_glue_turn`: the Gauss word of the closure of a diagram some
  of whose strands are turned, read strand by strand.
-/

namespace StrandChord

open ChordDiagram

variable {ι : Type*} [DecidableEq ι]

namespace Diagram

/-- The Gauss word of the closure of a diagram some of whose strands are turned upside down,
read strand by strand: the letters of a turned strand are read from the bottom of the strand. -/
theorem closureWord_glue_turn {o : List ι} (ho : ∀ s, s ∈ o) (hnd : o.Nodup) (r : ι → Bool)
    (D : Diagram ι) :
    (D.glue (fun s => (s, 0)) r).closureWord o =
      firstPlaces (o.flatMap fun x =>
        if r x then (D.strandLetters x).reverse else D.strandLetters x) := by
  have hp : Function.Injective (fun s : ι => (s, 0)) := fun a b h => (Prod.mk.inj h).1
  unfold glue
  rw [closureWord_ofRaw ho (isValid_image_gluePt hp _ D), Finset.image_image, ← Sym2.map_comp]
  set M := 2 * D.degree with hM
  set l : List (ι × ℕ) := o.flatMap fun x =>
    (if r x then List.range (D.count x) else (List.range (D.count x)).reverse).map
      fun h => (x, h) with hl
  have hmem : ∀ z : ι × ℕ, z ∈ l ↔ z ∈ chordPoints D.chords := by
    intro z
    rw [hl, List.mem_flatMap]
    constructor
    · rintro ⟨x, -, hz⟩
      obtain ⟨h, hh, rfl⟩ := List.mem_map.mp hz
      have hh' : h < D.count x := by
        split_ifs at hh
        · exact List.mem_range.mp hh
        · exact List.mem_range.mp (List.mem_reverse.mp hh)
      exact (D.mem_points_iff x h).mpr hh'
    · intro hz
      refine ⟨z.1, ho z.1, List.mem_map.mpr ⟨z.2, ?_, rfl⟩⟩
      have := (D.mem_points_iff z.1 z.2).mp hz
      split_ifs
      · exact List.mem_range.mpr this
      · exact List.mem_reverse.mpr (List.mem_range.mpr this)
  have hidx : o.Pairwise fun x x' => o.idxOf x < o.idxOf x' := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    rw [hnd.idxOf_getElem i hi, hnd.idxOf_getElem j hj]
    exact hij
  have hlt : ∀ x h, h < D.count x → h < M := fun x h hh =>
    D.snd_lt_two_mul_degree (x := (x, h)) ((D.mem_points_iff x h).mpr hh)
  have hsorted : (l.map (walkKey o ∘ gluePt (fun s => (s, 0)) r M)).Pairwise (· < ·) := by
    rw [List.pairwise_map, hl, List.pairwise_flatMap]
    refine ⟨fun x _ => ?_, hidx.imp ?_⟩
    · rw [List.pairwise_map]
      by_cases hr : r x
      · rw [if_pos hr]
        refine (List.pairwise_lt_range (n := D.count x)).imp_of_mem ?_
        intro a b ha hb hab
        have hb' := hlt x b (List.mem_range.mp hb)
        rw [Function.comp_apply, Function.comp_apply, walkKey_lt_walkKey]
        refine Or.inr ⟨rfl, ?_⟩
        simp only [gluePt, hr, if_true]
        omega
      · rw [if_neg hr, List.pairwise_reverse]
        refine (List.pairwise_lt_range (n := D.count x)).imp ?_
        intro a b hab
        rw [Function.comp_apply, Function.comp_apply, walkKey_lt_walkKey]
        refine Or.inr ⟨rfl, ?_⟩
        simp only [gluePt, hr]
        simpa using hab
    · intro x x' hxx' p hp q hq
      obtain ⟨h, -, rfl⟩ := List.mem_map.mp hp
      obtain ⟨h', -, rfl⟩ := List.mem_map.mp hq
      rw [Function.comp_apply, Function.comp_apply, walkKey_lt_walkKey]
      exact Or.inl hxx'
  have hinj : Set.InjOn (walkKey o ∘ gluePt (fun s => (s, 0)) r M)
      (chordPoints D.chords : Set (ι × ℕ)) := by
    intro x hx y hy h
    exact gluePt_injOn hp r (D.snd_lt_two_mul_degree hx) (D.snd_lt_two_mul_degree hy)
      (walkKey_injective ho h)
  have hs : ((chordPoints D.chords).image
      (walkKey o ∘ gluePt (fun s => (s, 0)) r M)).sort (· ≤ ·)
      = l.map (walkKey o ∘ gluePt (fun s => (s, 0)) r M) := by
    refine sort_eq_of_pairwise_lt hsorted fun z => ?_
    rw [List.mem_map, Finset.mem_image]
    exact ⟨fun ⟨p, hp, e⟩ => ⟨p, (hmem p).mp hp, e⟩,
      fun ⟨p, hp, e⟩ => ⟨p, (hmem p).mpr hp, e⟩⟩
  rw [lineWord_image_of_sort hinj (fun x hx => (hmem x).mp hx) hs, hl, List.map_flatMap]
  congr 2
  funext x
  rw [List.map_map]
  by_cases hr : r x
  · rw [if_pos hr, if_pos hr]
    unfold strandLetters
    rw [← List.map_reverse, List.reverse_reverse]
    rfl
  · rw [if_neg hr, if_neg hr]
    rfl

end Diagram

end StrandChord
