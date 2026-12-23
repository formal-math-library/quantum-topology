/-
The closure to several circles of a product of chords, every strand turned upside down.
-/
import Canon.Lemmas.StrandChord.Closures
import Canon.Lemmas.StrandChord.ClosureChords
import Canon.Lemmas.StrandChord.GlueRules
import Canon.Lemmas.StrandChord.GlueAlgebra
import Canon.Lemmas.StrandChord.GlueSlide
import Canon.Lemmas.StrandChord.GlueSupport

/-!
# Closing a product of chords along closed curves

`StrandChord.ChordAlgebra.closures_glue_prod_chord` reads off the words of the circles of the
closure of a product of chords between different strands, when every strand is turned upside
down before the closing: the word of a circle lists, strand by strand, the names of the chords
that end on the strand, the lowest chord first.
`StrandChord.ChordAlgebra.closures_glue_const_prod_chord` has the case in which no strand is
turned as well: then the highest chord of a strand comes first.
-/

namespace StrandChord

open ChordDiagram

variable {ι : Type*} [DecidableEq ι] {k : ℕ}

namespace Diagram

/-- Turning every strand upside down gives no sign to a chord between two different strands:
it has one end point on each. -/
theorem glueSign_chord_true {i j : ι} (h : i ≠ j) : glueSign (fun _ => true) (chord i j) = 1 := by
  unfold glueSign
  rw [chords_chord h, Raw.points_singleton, Finset.filter_true_of_mem (fun _ _ => rfl),
    Finset.card_pair (fun e => h (Prod.mk.inj e).1)]
  norm_num

/-- Turning every strand upside down gives no sign to a product of chords between different
strands. -/
theorem glueSign_prod_chord_true {T : Type*} (cs : List (T × ι × ι))
    (hcs : ∀ c ∈ cs, c.2.1 ≠ c.2.2) :
    glueSign (fun _ => true) ((cs.map fun c => chord c.2.1 c.2.2).prod) = 1 := by
  induction cs with
  | nil =>
    rw [List.map_nil, List.prod_nil]
    exact glueSign_one _
  | cons c cs ih =>
    rw [List.map_cons, List.prod_cons, glueSign_mul, glueSign_chord_true (hcs c List.mem_cons_self),
      ih fun c' hc' => hcs c' (List.mem_cons_of_mem _ hc'), one_mul]

/-- Moving the strands to other strands, each strand the only piece of its new strand and not
turned, sends the chord between two different strands to the chord between their new strands. -/
theorem glue_chord_of_injective_fst {κ : Type*} [DecidableEq κ] {p : ι → κ × ℕ}
    (he : Function.Injective fun s => (p s).1) {i j : ι} (h : i ≠ j) :
    (chord i j).glue p (fun _ => false) = chord (p i).1 (p j).1 := by
  rw [glue_of_injective_fst he, chords_chord h, Finset.image_singleton, Sym2.map_mk,
    chord_eq_ofRaw fun e => h (he e)]

end Diagram

namespace ChordAlgebra

open Diagram

variable (R : Type*) [CommRing R]

/-- Moving the strands to other strands, each strand the only piece of its new strand and not
turned, sends the class of the chord between two different strands to the class of the chord
between their new strands. -/
theorem glue_of_chord_of_injective_fst {κ : Type*} [DecidableEq κ] {p : ι → κ × ℕ}
    (he : Function.Injective fun s => (p s).1) {i j : ι} (h : i ≠ j) :
    glue R p (fun _ => false) (of R ι (chord i j)) = of R κ (chord (p i).1 (p j).1) := by
  rw [glue_of R fun a b hab => he (congrArg Prod.fst hab), glueSign_eq_one fun _ _ => rfl,
    one_smul, glue_chord_of_injective_fst he h]

/-- **Closing a product of chords.**  For a list of chords between different strands, named
without repetition, and lists `o` that hold once every strand of each circle and no other, the
closure of the product of the chords, with every strand turned upside down first when `b` is
`true` and no strand turned when it is `false`, has on each circle the word that lists strand
by strand the names of the chords ending on the strand: those of the last factors first when
the strands are turned, those of the first factors first when they are not, under any naming
of the chords by natural numbers without repetition. -/
theorem closures_glue_const_prod_chord {T : Type*} [DecidableEq T] {comp : ι → Fin k}
    {o : Fin k → List ι} (ho : ∀ s i, s ∈ o i ↔ comp s = i) (hnd : ∀ i, (o i).Nodup)
    (cs : List (T × ι × ι)) (hcs : ∀ c ∈ cs, c.2.1 ≠ c.2.2) (hT : (cs.map Prod.fst).Nodup)
    (a : T → ℕ) (ha : ∀ s ∈ cs.map Prod.fst, ∀ t ∈ cs.map Prod.fst, a s = a t → s = t)
    (b : Bool) :
    closures R comp o (glue R (fun s => (s, 0)) (fun _ => b)
        ((cs.map fun c => of R ι (chord c.2.1 c.2.2)).prod)) =
      Space.ofWords R fun i => (o i).flatMap fun x =>
        if b then ((cs.filter fun c => c.2.1 = x ∨ c.2.2 = x).map fun c => a c.1).reverse
        else (cs.filter fun c => c.2.1 = x ∨ c.2.2 = x).map fun c => a c.1 := by
  classical
  have hp : Function.Injective (fun s : ι => (s, 0)) := fun _ _ h => (Prod.mk.inj h).1
  have ho' : ∀ s, s ∈ o (comp s) := fun s => (ho s _).mpr rfl
  set D : Diagram ι := (cs.map fun c => chord c.2.1 c.2.2).prod with hD
  have hprod : (cs.map fun c => of R ι (chord c.2.1 c.2.2)).prod = of R ι D := by
    rw [hD, map_list_prod, List.map_map]
    rfl
  have hsign : glueSign (fun _ => b) D = 1 := by
    cases b with
    | false => exact glueSign_eq_one fun _ _ => rfl
    | true => exact glueSign_prod_chord_true cs hcs
  obtain ⟨g, -, hg2, hg3⟩ := exists_strandLetters_prod_chord cs hcs hT
  let a' : Finset (Sym2 (ι × ℕ)) → ℕ := fun L =>
    if h : ∃ t ∈ cs.map Prod.fst, g t = L then a h.choose else 0
  have ha' : ∀ t ∈ cs.map Prod.fst, a' (g t) = a t := by
    intro t ht
    have h : ∃ t' ∈ cs.map Prod.fst, g t' = g t := ⟨t, ht, rfl⟩
    simp only [a', dif_pos h]
    rw [hg2 _ h.choose_spec.1 t ht h.choose_spec.2]
  have hletter : ∀ x ∈ chordPoints D.chords, ∃ t ∈ cs.map Prod.fst, chordsAt D.chords x = g t := by
    intro x hx
    have hlt : x.2 < D.count x.1 := (D.mem_points_iff x.1 x.2).mp hx
    have hmem : chordsAt D.chords x ∈ D.strandLetters x.1 := by
      unfold strandLetters
      exact List.mem_map.mpr ⟨x.2, List.mem_reverse.mpr (List.mem_range.mpr hlt), rfl⟩
    rw [hg3 x.1] at hmem
    obtain ⟨t, ht, e⟩ := List.mem_map.mp hmem
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp ht
    exact ⟨c.1, List.mem_map.mpr ⟨c, List.mem_of_mem_filter hc, rfl⟩, e.symm⟩
  rw [hprod, glue_of R hp, hsign, one_smul, closures_of R ho',
    closuresClass_glue_turn R ho hnd (fun _ => b) D a' ?_]
  · congr 1
    funext i
    rw [List.map_flatMap]
    refine List.flatMap_congr fun x _ => ?_
    have hmap : (D.strandLetters x).map a' =
        (cs.filter fun c => c.2.1 = x ∨ c.2.2 = x).map fun c => a c.1 := by
      rw [hg3 x, List.map_map, List.map_map]
      refine List.map_congr_left fun c hc => ?_
      exact ha' c.1 (List.mem_map.mpr ⟨c, List.mem_of_mem_filter hc, rfl⟩)
    cases b with
    | false => rw [if_neg (by decide), if_neg (by decide), hmap]
    | true => rw [if_pos rfl, if_pos rfl, List.map_reverse, hmap]
  · intro x hx y hy e
    obtain ⟨t, ht, ex⟩ := hletter x hx
    obtain ⟨t', ht', ey⟩ := hletter y hy
    rw [ex, ey, ha' t ht, ha' t' ht'] at e
    rw [ex, ey, ha t ht t' ht' e]

/-- Closing a product of chords with every strand turned upside down: each circle reads the
chords of its strands, strand by strand, the lowest chord of a strand first. -/
theorem closures_glue_prod_chord {T : Type*} [DecidableEq T] {comp : ι → Fin k}
    {o : Fin k → List ι} (ho : ∀ s i, s ∈ o i ↔ comp s = i) (hnd : ∀ i, (o i).Nodup)
    (cs : List (T × ι × ι)) (hcs : ∀ c ∈ cs, c.2.1 ≠ c.2.2) (hT : (cs.map Prod.fst).Nodup)
    (a : T → ℕ) (ha : ∀ s ∈ cs.map Prod.fst, ∀ t ∈ cs.map Prod.fst, a s = a t → s = t) :
    closures R comp o (glue R (fun s => (s, 0)) (fun _ => true)
        ((cs.map fun c => of R ι (chord c.2.1 c.2.2)).prod)) =
      Space.ofWords R fun i => (o i).flatMap fun x =>
        ((cs.filter fun c => c.2.1 = x ∨ c.2.2 = x).map fun c => a c.1).reverse :=
  closures_glue_const_prod_chord R ho hnd cs hcs hT a ha true

end ChordAlgebra

end StrandChord
