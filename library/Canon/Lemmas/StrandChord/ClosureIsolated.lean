/-
The closure of a chord diagram on strands with a chord between neighbouring points of a strand.
-/
import Canon.Lemmas.StrandChord.ClosureChords
import Canon.Lemmas.StrandChord.ClosureCyclic
import Canon.Lemmas.ChordDiagram.IsolatedEndpoints

/-!
# Isolated chords in the closure

A chord of a diagram on strands whose two end points are neighbours on one strand becomes an
isolated chord of the closure.  So the closure of a product with a factor `chord i i`, the chord
with both end points on the strand `i`, vanishes in the space of unframed chord diagrams.

* `StrandChord.Diagram.hasIsolatedChord_closureWord`: the closure of a diagram with a chord
  between neighbouring points of a strand has an isolated chord.
* `StrandChord.ChordAlgebra.toReduced_closure_mul_chord_mul`,
  `StrandChord.ChordAlgebra.toReduced_closurePerm_mul_chord_mul`: the closure of
  `x * chord i i * y` is zero in the space of unframed chord diagrams.
-/

namespace ChordDiagram

/-- The word of first places of a word with two equal neighbouring letters reads `a a v` from a
suitable starting point. -/
theorem exists_isRotated_firstPlaces_pair {T : Type*} [DecidableEq T] (A B : List T) (L : T) :
    ∃ a v, firstPlaces (A ++ L :: L :: B) ~r a :: a :: v := by
  refine ⟨(A ++ L :: L :: B).idxOf L, (B ++ A).map (A ++ L :: L :: B).idxOf, ?_⟩
  unfold firstPlaces
  rw [List.map_append, List.map_cons, List.map_cons, List.map_append]
  exact List.isRotated_append

end ChordDiagram

namespace StrandChord

open ChordDiagram

variable {ι : Type*} [DecidableEq ι]

namespace Diagram

/-- The chords of a diagram form a chord set. -/
theorem isChordSet_chords (D : Diagram ι) : IsChordSet D.chords :=
  ⟨D.isValid_chords.1, fun _ hc _ hc' _ hx hx' => D.isValid_chords.eq_of_mem hc hc' hx hx'⟩

/-- The closure of a diagram with a chord between two neighbouring end points of a strand has an
isolated chord. -/
theorem hasIsolatedChord_closureWord {o : List ι} (ho : ∀ s, s ∈ o) (hnd : o.Nodup)
    (D : Diagram ι) {i : ι} {h : ℕ} (hc : s((i, h), (i, h + 1)) ∈ D.chords) :
    (OnCircles.mk (fun _ : Fin 1 => D.closureWord o)
      (D.isCode_closureWord ho)).HasIsolatedChord := by
  have hlt : h + 1 < D.count i :=
    (D.mem_points_iff i (h + 1)).mp (Raw.mem_points.mpr ⟨_, hc, Sym2.mem_mk_right _ _⟩)
  obtain ⟨m, hm⟩ : ∃ m, D.count i = h + 2 + m := ⟨D.count i - (h + 2), by omega⟩
  have hL : chordsAt D.chords (i, h + 1) = chordsAt D.chords (i, h) := by
    rw [D.isChordSet_chords.chordsAt_eq hc (Sym2.mem_mk_right _ _),
      D.isChordSet_chords.chordsAt_eq hc (Sym2.mem_mk_left _ _)]
  have hblock : ∃ A B, D.strandLetters i
      = A ++ chordsAt D.chords (i, h) :: chordsAt D.chords (i, h) :: B := by
    unfold strandLetters
    rw [hm, List.range_add, List.range_succ, List.range_succ]
    refine ⟨((List.range m).map (h + 2 + ·)).reverse.map fun k => chordsAt D.chords (i, k),
      (List.range h).reverse.map fun k => chordsAt D.chords (i, k), ?_⟩
    simp [hL]
  obtain ⟨A, B, hAB⟩ := hblock
  obtain ⟨o₁, o₂, ho₁₂⟩ := List.append_of_mem (ho i)
  have hW : o.flatMap D.strandLetters = (o₁.flatMap D.strandLetters ++ A)
      ++ chordsAt D.chords (i, h) :: chordsAt D.chords (i, h)
        :: (B ++ o₂.flatMap D.strandLetters) := by
    rw [ho₁₂, List.flatMap_append, List.flatMap_cons, hAB]
    simp
  obtain ⟨a, v, hrot⟩ := exists_isRotated_firstPlaces_pair (o₁.flatMap D.strandLetters ++ A)
    (B ++ o₂.flatMap D.strandLetters) (chordsAt D.chords (i, h))
  refine OnCircles.hasIsolatedChord_mk_of_isRotated_pair _ (c := 0) (a := a) (v := v) ?_
  show D.closureWord o ~r a :: a :: v
  rw [closureWord_eq_firstPlaces ho hnd, hW]
  exact hrot

/-- The chords of the diagram with one chord, both of whose end points lie on the strand `i`. -/
theorem chords_chord_diag (i : ι) : (chord i i).chords = {s((i, 0), (i, 1))} := by
  refine chords_ofRaw (Raw.isValid_singleton (fun e => by simpa using (Prod.mk.inj e).2)) ?_
  intro x hx k hk
  rw [Raw.points_singleton, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
  rcases hx with rfl | rfl
  · exact absurd hk (Nat.not_lt_zero _)
  · left
    have : k = 0 := by simpa using hk
    rw [this]

/-- A product with a factor `chord i i` has a chord between two neighbouring end points of the
strand `i`. -/
theorem mem_chords_mul_chord_self_mul (D E : Diagram ι) (i : ι) :
    s((i, E.count i), (i, E.count i + 1)) ∈ (D * chord i i * E).chords := by
  rw [chords_mul]
  refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨s((i, 0), (i, 1)), ?_, ?_⟩)
  · rw [chords_mul, chords_chord_diag]
    exact Finset.mem_union_left _ (Finset.mem_singleton_self _)
  · rw [Sym2.map_mk]
    simp only [zero_add]
    rw [Nat.add_comm 1]

end Diagram

namespace ChordAlgebra

open Diagram

variable (R : Type*) [CommRing R]

/-- The closure of a product with a factor `chord i i`, the chord with both end points on the
strand `i`, is zero in the space of unframed chord diagrams. -/
theorem toReduced_closure_mul_chord_mul {o : List ι} (hnd : o.Nodup) (i : ι)
    (x y : ChordAlgebra R ι) :
    Space.toReduced R 1 (closure R o (x * of R ι (chord i i) * y)) = 0 := by
  by_cases ho : ∀ s, s ∈ o
  · have hx : x ∈ Submodule.span R (Set.range (of R ι)) := by
      rw [span_range_of]
      exact Submodule.mem_top
    have hy : y ∈ Submodule.span R (Set.range (of R ι)) := by
      rw [span_range_of]
      exact Submodule.mem_top
    induction hx using Submodule.span_induction with
    | zero => simp
    | add a b _ _ ha hb => simp only [map_add, add_mul, ha, hb, add_zero]
    | smul c a _ ha => simp only [map_smul, smul_mul_assoc, ha, smul_zero]
    | mem x hx =>
      obtain ⟨D, rfl⟩ := hx
      induction hy using Submodule.span_induction with
      | zero => simp
      | add a b _ _ ha hb => simp only [map_add, mul_add, ha, hb, add_zero]
      | smul c a _ ha => simp only [map_smul, mul_smul_comm, ha, smul_zero]
      | mem y hy =>
        obtain ⟨E, rfl⟩ := hy
        rw [← map_mul, ← map_mul, closure_of R ho, Space.toReduced_of]
        exact ReducedSpace.of_eq_zero_of_hasIsolatedChord R
          (hasIsolatedChord_closureWord ho hnd _ (mem_chords_mul_chord_self_mul D E i))
  · rw [closure_eq_zero R ho]
    simp

/-- The closure along a permutation of a product with a factor `chord i i` is zero in the space
of unframed chord diagrams. -/
theorem toReduced_closurePerm_mul_chord_mul [Fintype ι] (s : Equiv.Perm ι) (x₀ i : ι)
    (x y : ChordAlgebra R ι) :
    Space.toReduced R 1 (closurePerm R s x₀ (x * of R ι (chord i i) * y)) = 0 := by
  unfold closurePerm
  by_cases ho : ∀ a, a ∈ List.iterate (⇑s⁻¹) x₀ (Fintype.card ι)
  · exact toReduced_closure_mul_chord_mul R (Equiv.Perm.nodup_iterate_of_mem ho) i x y
  · rw [closure_eq_zero R ho]
    simp

end ChordAlgebra

end StrandChord
