/-
Isolated chords in the closure of strands to several circles.
-/
import Canon.Lemmas.StrandChord.Closures
import Canon.Lemmas.StrandChord.ClosureIsolated

/-!
# Isolated chords under the closure to several circles

Turn some strands of a chord diagram upside down and join the strands of each circle to a closed
curve, in the order of a list.  When a turned strand `u` is followed on its circle by a strand
`y` that is not turned, the tops of `u` and `y` are neighbours on the curve: a chord between the
highest end points of `u` and `y` is isolated, so the closure of a product with upper factor
the chord between `u` and `y` is zero in the space of unframed chord diagrams.  In the same way,
when `u` is not turned and `y` is turned the bottoms are neighbours, and the closure of a
product with this chord as lower factor is zero.

* `StrandChord.Diagram.toReduced_closuresClass_glue_eq_zero`: the class of a closure with two
  neighbouring equal letters.
* `StrandChord.ChordAlgebra.toReduced_closures_glue_chord_mul`,
  `StrandChord.ChordAlgebra.toReduced_closures_glue_mul_chord`: the chord of a cap above, the
  chord of a cup below.
-/

namespace List

variable {α β : Type*}

/-- Rotating a list rotates the concatenation of the images of its elements. -/
theorem isRotated_flatMap_of_isRotated {l l' : List α} (h : l ~r l') (f : α → List β) :
    l.flatMap f ~r l'.flatMap f := by
  obtain ⟨n, rfl⟩ := h
  rw [rotate_eq_drop_append_take_mod, flatMap_append]
  conv_lhs => rw [← take_append_drop (n % l.length) l, flatMap_append]
  exact isRotated_append

end List

namespace StrandChord

open ChordDiagram

variable {ι : Type*} [DecidableEq ι] {k : ℕ}

namespace Diagram

variable (R : Type*) [CommRing R]

/-- The class of the closure to several circles of a diagram some of whose strands are turned
is zero in the space of unframed chord diagrams when a strand `u` is followed on its circle by a
strand `y`, and the last letter of `u` is the first letter of `y`, both read along the curve. -/
theorem toReduced_closuresClass_glue_eq_zero {comp : ι → Fin k} {o : Fin k → List ι}
    (ho : ∀ s i, s ∈ o i ↔ comp s = i) (hnd : ∀ i, (o i).Nodup) (r : ι → Bool) (D : Diagram ι)
    {u y : ι} {l : List ι} (hrot : o (comp u) ~r u :: y :: l)
    {L : Finset (Sym2 (ι × ℕ))} {A B : List (Finset (Sym2 (ι × ℕ)))}
    (hu : (if r u then (D.strandLetters u).reverse else D.strandLetters u) = A ++ [L])
    (hy : (if r y then (D.strandLetters y).reverse else D.strandLetters y) = L :: B) :
    Space.toReduced R k ((D.glue (fun s => (s, 0)) r).closuresClass R comp o) = 0 := by
  classical
  -- a naming of the letters
  set S : List (Finset (Sym2 (ι × ℕ))) :=
    ((chordPoints D.chords).image (chordsAt D.chords)).toList with hS
  have ha : ∀ x ∈ chordPoints D.chords, ∀ z ∈ chordPoints D.chords,
      S.idxOf (chordsAt D.chords x) = S.idxOf (chordsAt D.chords z) →
        chordsAt D.chords x = chordsAt D.chords z := by
    intro x hx z _ h
    refine (List.idxOf_inj ?_).1 h
    rw [hS, Finset.mem_toList]
    exact Finset.mem_image_of_mem _ hx
  rw [closuresClass_glue_turn R ho hnd r D S.idxOf ha]
  set W : Fin k → List ℕ := fun i => ((o i).flatMap fun x =>
    if r x then (D.strandLetters x).reverse else D.strandLetters x).map S.idxOf with hW
  by_cases hcode : IsCode W
  · rw [Space.ofWords_of_isCode R hcode, Space.toReduced_of]
    refine ReducedSpace.of_eq_zero_of_hasIsolatedChord R
      (OnCircles.hasIsolatedChord_mk_of_isRotated_pair hcode (c := comp u) (a := S.idxOf L)
        (v := (B ++ (l.flatMap fun x =>
          if r x then (D.strandLetters x).reverse else D.strandLetters x) ++ A).map S.idxOf) ?_)
    have h1 := (List.isRotated_flatMap_of_isRotated hrot fun x =>
      if r x then (D.strandLetters x).reverse else D.strandLetters x).map S.idxOf
    refine h1.trans ?_
    rw [List.flatMap_cons, List.flatMap_cons, hu, hy]
    have h2 : A ++ [L] ++ (L :: B ++ l.flatMap fun x =>
        if r x then (D.strandLetters x).reverse else D.strandLetters x) =
        A ++ (L :: L :: (B ++ l.flatMap fun x =>
          if r x then (D.strandLetters x).reverse else D.strandLetters x)) := by
      simp
    rw [h2]
    have h3 : (L :: L :: (B ++ (l.flatMap fun x =>
        if r x then (D.strandLetters x).reverse else D.strandLetters x) ++ A)) =
        (L :: L :: (B ++ l.flatMap fun x =>
          if r x then (D.strandLetters x).reverse else D.strandLetters x)) ++ A := by
      simp
    have h4 := (List.isRotated_append (l := A) (l' := L :: L :: (B ++ l.flatMap fun x =>
        if r x then (D.strandLetters x).reverse else D.strandLetters x))).map S.idxOf
    rw [← h3] at h4
    exact h4
  · unfold Space.ofWords
    rw [dif_neg hcode, map_zero]

/-- The letters of a strand with at least one end point, read from the top: the letter of the
highest end point comes first. -/
theorem strandLetters_eq_cons (D : Diagram ι) (x : ι) {n : ℕ} (hn : D.count x = n + 1) :
    D.strandLetters x = chordsAt D.chords (x, n) ::
      (List.range n).reverse.map fun h => chordsAt D.chords (x, h) := by
  unfold strandLetters
  rw [hn, List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
    List.map_cons]

/-- The letters of a strand with at least one end point, read from the top: the letter of the
lowest end point comes last. -/
theorem strandLetters_eq_append (D : Diagram ι) (x : ι) {n : ℕ} (hn : D.count x = n + 1) :
    D.strandLetters x = ((List.range n).reverse.map fun h => chordsAt D.chords (x, h + 1)) ++
      [chordsAt D.chords (x, 0)] := by
  unfold strandLetters
  rw [hn, List.range_succ_eq_map, List.reverse_cons, List.map_append, List.map_singleton,
    ← List.map_reverse, List.map_map]
  rfl

end Diagram

namespace ChordAlgebra

open Diagram

variable (R : Type*) [CommRing R]

/-- The chord of a cap: when a turned strand `u` is followed on its circle by a strand `y` that
is not turned, the closure of a product whose upper factor is the chord between `u` and `y` is
zero in the space of unframed chord diagrams. -/
theorem toReduced_closures_glue_chord_mul {comp : ι → Fin k} {o : Fin k → List ι}
    (ho : ∀ s i, s ∈ o i ↔ comp s = i) (hnd : ∀ i, (o i).Nodup) (r : ι → Bool) {u y : ι}
    (huy : u ≠ y) (hu : r u = true) (hy : r y = false) {l : List ι}
    (hrot : o (comp u) ~r u :: y :: l) (X : ChordAlgebra R ι) :
    Space.toReduced R k (closures R comp o
      (glue R (fun s => (s, 0)) r (of R ι (chord u y) * X))) = 0 := by
  have ho' : ∀ s : ι, s ∈ o (comp s) := fun s => (ho s _).mpr rfl
  have hp : Function.Injective (fun s : ι => (s, 0)) := fun a b h => (Prod.mk.inj h).1
  have hX : X ∈ Submodule.span R (Set.range (of R ι)) := by
    rw [span_range_of]
    exact Submodule.mem_top
  induction hX using Submodule.span_induction with
  | zero => simp
  | add a b _ _ ha hb => simp only [map_add, mul_add, ha, hb, add_zero]
  | smul c a _ ha => simp only [map_smul, mul_smul_comm, ha, smul_zero]
  | mem X hX =>
    obtain ⟨E, rfl⟩ := hX
    rw [← map_mul, glue_of R hp, map_zsmul, map_zsmul, closures_of R ho']
    have hc : s((u, E.count u), (y, E.count y)) ∈ (chord u y * E).chords := by
      rw [chords_mul, chords_chord huy]
      refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨s((u, 0), (y, 0)),
        Finset.mem_singleton_self _, ?_⟩)
      rw [Sym2.map_mk]
      simp
    have hcu : (chord u y * E).count u = E.count u + 1 := by
      rw [count_mul, count_chord huy, if_pos (Or.inl rfl), add_comm]
    have hcy : (chord u y * E).count y = E.count y + 1 := by
      rw [count_mul, count_chord huy, if_pos (Or.inr rfl), add_comm]
    have hL : chordsAt (chord u y * E).chords (y, E.count y) =
        chordsAt (chord u y * E).chords (u, E.count u) := by
      rw [(chord u y * E).isChordSet_chords.chordsAt_eq hc (Sym2.mem_mk_right _ _),
        (chord u y * E).isChordSet_chords.chordsAt_eq hc (Sym2.mem_mk_left _ _)]
    rw [toReduced_closuresClass_glue_eq_zero R ho hnd r _ hrot
      (L := chordsAt (chord u y * E).chords (u, E.count u))
      (A := ((List.range (E.count u)).reverse.map fun h =>
        chordsAt (chord u y * E).chords (u, h)).reverse)
      (B := (List.range (E.count y)).reverse.map fun h =>
        chordsAt (chord u y * E).chords (y, h)) ?_ ?_, smul_zero]
    · rw [if_pos hu, strandLetters_eq_cons _ u hcu, List.reverse_cons]
    · rw [if_neg (by rw [hy]; exact Bool.false_ne_true), strandLetters_eq_cons _ y hcy, hL]

/-- The chord of a cup: when a strand `u` that is not turned is followed on its circle by a
turned strand `y`, the closure of a product whose lower factor is the chord between `u` and `y`
is zero in the space of unframed chord diagrams. -/
theorem toReduced_closures_glue_mul_chord {comp : ι → Fin k} {o : Fin k → List ι}
    (ho : ∀ s i, s ∈ o i ↔ comp s = i) (hnd : ∀ i, (o i).Nodup) (r : ι → Bool) {u y : ι}
    (huy : u ≠ y) (hu : r u = false) (hy : r y = true) {l : List ι}
    (hrot : o (comp u) ~r u :: y :: l) (X : ChordAlgebra R ι) :
    Space.toReduced R k (closures R comp o
      (glue R (fun s => (s, 0)) r (X * of R ι (chord u y)))) = 0 := by
  have ho' : ∀ s : ι, s ∈ o (comp s) := fun s => (ho s _).mpr rfl
  have hp : Function.Injective (fun s : ι => (s, 0)) := fun a b h => (Prod.mk.inj h).1
  have hX : X ∈ Submodule.span R (Set.range (of R ι)) := by
    rw [span_range_of]
    exact Submodule.mem_top
  induction hX using Submodule.span_induction with
  | zero => simp
  | add a b _ _ ha hb => simp only [map_add, add_mul, ha, hb, add_zero]
  | smul c a _ ha => simp only [map_smul, smul_mul_assoc, ha, smul_zero]
  | mem X hX =>
    obtain ⟨E, rfl⟩ := hX
    rw [← map_mul, glue_of R hp, map_zsmul, map_zsmul, closures_of R ho']
    have hc : s((u, 0), (y, 0)) ∈ (E * chord u y).chords := by
      rw [chords_mul, chords_chord huy]
      exact Finset.mem_union_left _ (Finset.mem_singleton_self _)
    have hcu : (E * chord u y).count u = E.count u + 1 := by
      rw [count_mul, count_chord huy, if_pos (Or.inl rfl)]
    have hcy : (E * chord u y).count y = E.count y + 1 := by
      rw [count_mul, count_chord huy, if_pos (Or.inr rfl)]
    have hL : chordsAt (E * chord u y).chords (y, 0) =
        chordsAt (E * chord u y).chords (u, 0) := by
      rw [(E * chord u y).isChordSet_chords.chordsAt_eq hc (Sym2.mem_mk_right _ _),
        (E * chord u y).isChordSet_chords.chordsAt_eq hc (Sym2.mem_mk_left _ _)]
    rw [toReduced_closuresClass_glue_eq_zero R ho hnd r _ hrot
      (L := chordsAt (E * chord u y).chords (u, 0))
      (A := (List.range (E.count u)).reverse.map fun h =>
        chordsAt (E * chord u y).chords (u, h + 1))
      (B := ((List.range (E.count y)).reverse.map fun h =>
        chordsAt (E * chord u y).chords (y, h + 1)).reverse) ?_ ?_, smul_zero]
    · rw [if_neg (by rw [hu]; exact Bool.false_ne_true), strandLetters_eq_append _ u hcu]
    · rw [if_pos hy, strandLetters_eq_append _ y hcy, List.reverse_append,
        List.reverse_singleton, List.singleton_append, hL]

end ChordAlgebra

end StrandChord
