/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Surface.BoundaryGluing.ModelBands

/-!
# The letters of the large boundary circle spell the relator

The large boundary circle of the model of a surface with glued boundary circles reads one
letter off each third of each of its arcs (`Surface.gluingLetters`).  Read backwards, the
letters of a handle spell the word of the handle, those of a folded circle the word of the
fold, those of the two circles of a tube the word of the tube, and those of a free circle the
word of the free circle.  Hence the reverse product of all letters is the relator
`Surface.gluingWord (Surface.gluingBlocks g a sg d)`, and the blocks of the relator use every
generator exactly once.

## Main statements

* `Surface.GluingIndex.map_equivFin_symm_finRange`: the boundary circles in the order of their
  lone bands.
* `Surface.prod_reverse_gluingLetters`: the reverse product of the letters is the relator.
* `Surface.isGluingSystem_gluingBlocks`: the blocks of the relator form a gluing system.
-/

/-- The product of a concatenation of lists, read backwards, piece by piece. -/
theorem List.prod_reverse_flatMap {ι M : Type*} [Monoid M] (l : List ι) (f : ι → List M)
    (w : ι → M) (h : ∀ i, (f i).reverse.prod = w i) :
    (l.flatMap f).reverse.prod = (l.map w).reverse.prod := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.flatMap_cons, List.reverse_append, List.prod_append, ih, h, List.map_cons,
      List.reverse_cons, List.prod_append, List.prod_singleton]

/-- The first `2 b` natural numbers in pairs. -/
theorem List.range_two_mul_eq_flatMap (b : ℕ) :
    List.range (2 * b) = (List.range b).flatMap fun i => [2 * i, 2 * i + 1] := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [List.range_succ, List.flatMap_append, ← ih, show 2 * (b + 1) = 2 * b + 1 + 1 by ring,
      List.range_succ, List.range_succ]
    simp

/-- A list of elements of a finite type which contains every element and has as many entries as
the type has elements has no repetition. -/
theorem List.nodup_of_forall_mem_of_length_eq_card {α : Type*} [Fintype α] {l : List α}
    (h : ∀ x, x ∈ l) (hl : l.length = Fintype.card α) : l.Nodup := by
  classical
  have h1 : l.toFinset = Finset.univ :=
    Finset.eq_univ_iff_forall.2 fun x => List.mem_toFinset.2 (h x)
  have h2 : l.toFinset.card = l.length := by rw [h1, Finset.card_univ, hl]
  exact Multiset.coe_nodup.1 (Multiset.toFinset_card_eq_card_iff_nodup.1 h2)

namespace Surface

namespace GluingIndex

variable {a b d : ℕ}

/-- The boundary circles in the order of their lone bands: the folded circles, the two circles
of each tube next to each other, the free circles. -/
theorem map_equivFin_symm_finRange (a b d : ℕ) :
    (List.finRange (a + 2 * b + d)).map (equivFin a b d).symm =
      (List.finRange a).map Sum.inl ++
        ((List.finRange b).flatMap fun i =>
          [Sum.inr (Sum.inl (i, false)), Sum.inr (Sum.inl (i, true))]) ++
        (List.finRange d).map fun i => Sum.inr (Sum.inr i) := by
  have key : ((List.finRange a).map Sum.inl ++
      ((List.finRange b).flatMap fun i =>
        [Sum.inr (Sum.inl (i, false)), Sum.inr (Sum.inl (i, true))]) ++
      (List.finRange d).map fun i => Sum.inr (Sum.inr i) : List (GluingIndex a b d)).map
      (equivFin a b d) = List.finRange (a + 2 * b + d) := by
    apply List.map_injective_iff.2 Fin.val_injective
    rw [List.map_coe_finRange_eq_range, List.range_add, List.range_add,
      List.range_two_mul_eq_flatMap]
    simp only [List.map_append, List.map_map, List.map_flatMap]
    have h1 : (Fin.val ∘ equivFin a b d ∘ Sum.inl : Fin a → ℕ) = Fin.val :=
      funext fun i => equivFin_fold i
    have h2 : (fun i : Fin b => List.map (Fin.val ∘ equivFin a b d)
        [Sum.inr (Sum.inl (i, false)), Sum.inr (Sum.inl (i, true))]) =
        (fun x : ℕ => List.map (fun y => a + y) [2 * x, 2 * x + 1]) ∘ Fin.val := by
      funext i
      simp [equivFin_tube, add_assoc]
    have h3 : (Fin.val ∘ equivFin a b d ∘ fun i : Fin d => Sum.inr (Sum.inr i)) =
        (fun x : ℕ => a + 2 * b + x) ∘ Fin.val := funext fun i => equivFin_free i
    rw [h1, h2, h3, List.map_coe_finRange_eq_range,
      ← List.map_coe_finRange_eq_range (n := b), ← List.map_coe_finRange_eq_range (n := d),
      List.flatMap_map, List.map_map]
    rfl
  rw [← key, List.map_map]
  simp

end GluingIndex

variable {α : Type*} {g a b d : ℕ} {sg : Fin b → Bool}

/-! ### The letters spell the relator -/

/-- The letters of a handle, read backwards, spell the word of the handle. -/
theorem prod_reverse_handleLetters (j : Fin g) :
    (handleLetters (a := a) (b := b) (d := d) j).reverse.prod =
      (GluingBlock.handle (Sum.inl (Sum.inl j)) (Sum.inl (Sum.inr j))).word := by
  simp [handleLetters, GluingBlock.word, mul_assoc]

/-- The letters of a folded circle, read backwards, spell the word of the fold. -/
theorem prod_reverse_loneLetters_fold (i : Fin a) :
    (loneLetters (g := g) (d := d) sg (Sum.inl i)).reverse.prod =
      (GluingBlock.fold (Sum.inr (Sum.inl i))).word := by
  simp [loneLetters, GluingIndex.isFlipped, GluingIndex.partner, GluingBlock.word]

/-- The letters of a free circle, read backwards, spell the word of the free circle. -/
theorem prod_reverse_loneLetters_free (i : Fin d) :
    (loneLetters (g := g) (a := a) sg (Sum.inr (Sum.inr i))).reverse.prod =
      (GluingBlock.free (Sum.inr (Sum.inr (Sum.inr i)))).word := by
  simp [loneLetters, GluingBlock.word]

/-- The letters of the two circles of a tube, read backwards, spell the word of the tube. -/
theorem prod_reverse_loneLetters_tube (i : Fin b) :
    (loneLetters (g := g) (a := a) (d := d) sg (Sum.inr (Sum.inl (i, false))) ++
      loneLetters sg (Sum.inr (Sum.inl (i, true)))).reverse.prod =
      (if sg i then GluingBlock.tubeMinus (Sum.inr (Sum.inr (Sum.inl (i, false))))
          (Sum.inr (Sum.inr (Sum.inl (i, true))))
        else GluingBlock.tubePlus (Sum.inr (Sum.inr (Sum.inl (i, false))))
          (Sum.inr (Sum.inr (Sum.inl (i, true))))).word := by
  cases h : sg i <;>
    simp [loneLetters, GluingIndex.isFlipped, GluingIndex.partner, GluingBlock.word, h,
      mul_assoc]

/-- **The letters of the large boundary circle spell the relator.**  The product, in the
reverse order, of the letters that the large boundary circle of the model reads off the bands of
the glued space is the relator: the product of the words of the blocks
`Surface.gluingBlocks g a sg d`. -/
theorem prod_reverse_gluingLetters (g a : ℕ) {b : ℕ} (sg : Fin b → Bool) (d : ℕ) :
    (gluingLetters g a sg d).reverse.prod = gluingWord (gluingBlocks g a sg d) := by
  have hL : ((List.finRange (a + 2 * b + d)).flatMap fun k =>
      loneLetters (g := g) sg ((GluingIndex.equivFin a b d).symm k)) =
      ((List.finRange (a + 2 * b + d)).map (GluingIndex.equivFin a b d).symm).flatMap
        (loneLetters sg) := by
    rw [List.flatMap_map]
  have hT : ((List.finRange b).flatMap fun i : Fin b =>
      ([Sum.inr (Sum.inl (i, false)), Sum.inr (Sum.inl (i, true))] :
        List (GluingIndex a b d))).flatMap (loneLetters (g := g) sg) =
      (List.finRange b).flatMap fun i =>
        loneLetters (g := g) sg (Sum.inr (Sum.inl (i, false))) ++
          loneLetters sg (Sum.inr (Sum.inl (i, true))) := by
    rw [List.flatMap_assoc]
    simp
  rw [gluingLetters, hL, GluingIndex.map_equivFin_symm_finRange, List.flatMap_append,
    List.flatMap_append, hT, List.flatMap_map, List.flatMap_map, List.reverse_append,
    List.reverse_append, List.reverse_append, List.prod_append, List.prod_append,
    List.prod_append,
    List.prod_reverse_flatMap _ _ _ (prod_reverse_handleLetters (a := a) (b := b) (d := d)),
    List.prod_reverse_flatMap _ _ _
      (prod_reverse_loneLetters_fold (g := g) (d := d) (sg := sg)),
    List.prod_reverse_flatMap _ _ _
      (prod_reverse_loneLetters_tube (g := g) (a := a) (d := d) (sg := sg)),
    List.prod_reverse_flatMap _ _ _
      (prod_reverse_loneLetters_free (g := g) (a := a) (sg := sg))]
  rw [gluingWord, gluingBlocks, List.map_reverse, List.map_append, List.map_append,
    List.map_append, List.reverse_append, List.reverse_append, List.reverse_append,
    List.prod_append, List.prod_append, List.prod_append, List.map_map, List.map_map,
    List.map_map, List.map_map, mul_assoc, mul_assoc]
  rfl

/-! ### The blocks form a gluing system -/

/-- The number of generators used by a list of blocks with supports of the same length. -/
theorem length_flatMap_support_map {ι : Type*} (l : List ι) (f : ι → GluingBlock α) (c : ℕ)
    (h : ∀ i, (f i).support.length = c) :
    ((l.map f).flatMap GluingBlock.support).length = l.length * c := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons, List.flatMap_cons, List.length_append, ih, h, List.length_cons]
    ring

/-- **The blocks of the relator form a gluing system**: they use every generator, and each
generator once. -/
theorem isGluingSystem_gluingBlocks (g a : ℕ) {b : ℕ} (sg : Fin b → Bool) (d : ℕ) :
    IsGluingSystem (gluingBlocks g a sg d) := by
  have hmem : ∀ x : (Fin g ⊕ Fin g) ⊕ GluingIndex a b d,
      x ∈ (gluingBlocks g a sg d).flatMap GluingBlock.support := by
    intro x
    rw [List.mem_flatMap]
    rcases x with (j | j) | i | ⟨i, s⟩ | i
    · exact ⟨GluingBlock.handle (Sum.inl (Sum.inl j)) (Sum.inl (Sum.inr j)),
        by simp [gluingBlocks], by simp [GluingBlock.support]⟩
    · exact ⟨GluingBlock.handle (Sum.inl (Sum.inl j)) (Sum.inl (Sum.inr j)),
        by simp [gluingBlocks], by simp [GluingBlock.support]⟩
    · exact ⟨GluingBlock.fold (Sum.inr (Sum.inl i)), by simp [gluingBlocks],
        by simp [GluingBlock.support]⟩
    · refine ⟨if sg i then GluingBlock.tubeMinus (Sum.inr (Sum.inr (Sum.inl (i, false))))
          (Sum.inr (Sum.inr (Sum.inl (i, true))))
        else GluingBlock.tubePlus (Sum.inr (Sum.inr (Sum.inl (i, false))))
          (Sum.inr (Sum.inr (Sum.inl (i, true)))), by simp [gluingBlocks], ?_⟩
      cases s <;> cases sg i <;> simp [GluingBlock.support]
    · exact ⟨GluingBlock.free (Sum.inr (Sum.inr (Sum.inr i))), by simp [gluingBlocks],
        by simp [GluingBlock.support]⟩
  refine ⟨List.nodup_of_forall_mem_of_length_eq_card hmem ?_, hmem⟩
  have hperm := ((List.reverse_perm ((((List.finRange g).map fun j =>
      GluingBlock.handle (α := (Fin g ⊕ Fin g) ⊕ GluingIndex a b d) (Sum.inl (Sum.inl j))
        (Sum.inl (Sum.inr j)))
    ++ ((List.finRange a).map fun i => GluingBlock.fold (Sum.inr (Sum.inl i)))
    ++ ((List.finRange b).map fun i =>
      if sg i then GluingBlock.tubeMinus (Sum.inr (Sum.inr (Sum.inl (i, false))))
        (Sum.inr (Sum.inr (Sum.inl (i, true))))
      else GluingBlock.tubePlus (Sum.inr (Sum.inr (Sum.inl (i, false))))
        (Sum.inr (Sum.inr (Sum.inl (i, true)))))
    ++ ((List.finRange d).map fun i => GluingBlock.free (Sum.inr (Sum.inr (Sum.inr i))))))
    ).flatMap_right GluingBlock.support).length_eq
  rw [gluingBlocks, hperm, List.flatMap_append, List.flatMap_append, List.flatMap_append,
    List.length_append, List.length_append, List.length_append,
    length_flatMap_support_map _ _ 2 fun _ => rfl, length_flatMap_support_map _ _ 1 fun _ => rfl,
    length_flatMap_support_map _ _ 2 fun i => by cases sg i <;> rfl,
    length_flatMap_support_map _ _ 1 fun _ => rfl]
  simp only [List.length_finRange, Fintype.card_sum, Fintype.card_fin, Fintype.card_prod,
    Fintype.card_bool]
  ring

end Surface
