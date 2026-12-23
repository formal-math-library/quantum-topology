import Canon.Lemmas.StatementNotions.WebsterWilliamson.Edge.Basic
import Mathlib.Data.Finset.Sum

/-!
# The coordinates of the linear stack of a closed braid

A closed braid has a linear stack: a torus acts on a vector space through characters. There is one
coordinate for every relation and one for every letter, the entry below the diagonal. A vertex of
the cube removes coordinates of letters from the functions and from the coefficients. What remains
is the Koszul complex of the vertex.

## Main definitions

* `StatementNotions.WebsterWilliamson.Edge.Coordinate`: the coordinates.
* `StatementNotions.WebsterWilliamson.Edge.locus`: the coordinates that vanish together.
* `StatementNotions.WebsterWilliamson.Edge.coordinateCharacter`: the characters.
* `StatementNotions.WebsterWilliamson.Edge.support`,
  `StatementNotions.WebsterWilliamson.Edge.restriction`: the letters that a vertex removes.

## Main results

* `StatementNotions.WebsterWilliamson.Edge.card_sdiff_restriction`: the weights of the symbols.
* `StatementNotions.WebsterWilliamson.Edge.prod_sdiff_restriction`: the relations.
* `StatementNotions.WebsterWilliamson.Edge.prod_cross`: the maps of the crossings.
-/

noncomputable section

namespace StatementNotions.WebsterWilliamson.Edge

open MvPolynomial Soergel

variable {n : ℕ} (w : List (Fin (n - 1) × Bool))

/-- The coordinates of the linear stack of a closed braid: one for every relation and, for every
letter, the entry below the diagonal. -/
abbrev Coordinate : Type := Index w ⊕ Fin w.length

variable {w}

/-- The coordinates that vanish on a locus: a second one, if it belongs to the first column of a
letter. -/
def locus (b : Index w) : Finset (Coordinate w) :=
  insert (.inl b) ((Finset.univ.filter fun a => special a = b).map .inr)

/-- The letters with sections supported on the triangular matrices. -/
def support (T : Finset (Fin w.length)) : Finset (Coordinate w) :=
  (Finset.univ.filter fun a => (w.get a).2 ∧ a ∉ T).map .inr

/-- The letters with restriction to the triangular matrices. -/
def restriction (T : Finset (Fin w.length)) : Finset (Fin w.length) :=
  Finset.univ.filter fun a => ¬ (w.get a).2 ∧ a ∈ T

variable {T : Finset (Fin w.length)} {B : Finset (Index w)} {a : Fin w.length} {b : Index w}

@[simp]
theorem inl_mem_locus {b' : Index w} : (.inl b' : Coordinate w) ∈ locus b ↔ b' = b := by
  simp [locus]

@[simp]
theorem inr_mem_locus : (.inr a : Coordinate w) ∈ locus b ↔ special a = b := by
  simp [locus]

@[simp]
theorem inl_notMem_support : (.inl b : Coordinate w) ∉ support T := by
  simp [support]

theorem inr_mem_support : (.inr a : Coordinate w) ∈ support T ↔ (w.get a).2 ∧ a ∉ T := by
  simp [support]

theorem mem_restriction : a ∈ restriction T ↔ ¬ (w.get a).2 ∧ a ∈ T := by
  simp [restriction]

theorem isTriangular_iff :
    IsTriangular T a ↔ (w.get a).2 ∧ a ∉ T ∨ ¬ (w.get a).2 ∧ a ∈ T := by
  rw [IsTriangular]
  split <;> tauto

theorem inr_mem_support_union :
    (.inr a : Coordinate w) ∈ support T ∪ B.biUnion locus ↔
      ((w.get a).2 ∧ a ∉ T) ∨ special a ∈ B := by
  simp only [Finset.mem_union, Finset.mem_biUnion, inr_mem_locus, exists_eq_right', inr_mem_support]

theorem inl_mem_support_union :
    (.inl b : Coordinate w) ∈ support T ∪ B.biUnion locus ↔ b ∈ B := by
  simp

theorem support_le_support_erase (T : Finset (Fin w.length)) (a : Fin w.length) :
    support T ≤ support (T.erase a) :=
  Finset.map_subset_map.2 fun b => by simp +contextual

theorem restriction_erase_le_restriction (T : Finset (Fin w.length)) (a : Fin w.length) :
    restriction (T.erase a) ≤ restriction T :=
  fun b => by simp +contextual [restriction]

/-- The weight of the symbol of a set of relations counts the coordinates. -/
theorem card_sdiff_restriction (T : Finset (Fin w.length)) (B : Finset (Index w)) :
    ((support T ∪ B.biUnion locus) \ (restriction T).map .inr).card = halfWeight w T B := by
  have h1 : ((support T ∪ B.biUnion locus) \ (restriction T).map .inr).toLeft = B := by
    ext b
    simp
  have h2 : ((support T ∪ B.biUnion locus) \ (restriction T).map .inr).toRight =
      (Finset.univ.filter fun a => (w.get a).2 ∧ a ∉ T) ∪
        Finset.univ.filter fun a => special a ∈ B ∧ ¬ IsTriangular T a := by
    ext a
    rw [Finset.mem_toRight, Finset.mem_sdiff, inr_mem_support_union]
    simp only [Finset.mem_map, Function.Embedding.inr_apply, Sum.inr.injEq, exists_eq_right,
      mem_restriction, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      isTriangular_iff]
    tauto
  rw [← Finset.card_toLeft_add_card_toRight, h1, h2, Finset.card_union_of_disjoint, halfWeight]
  · omega
  · exact Finset.disjoint_filter.2 fun a _ h h' => h'.2 (isTriangular_iff.2 (.inl h))

variable (K : Type) [CommRing K]

/-- The character by which the torus acts on a coordinate. -/
def coordinateCharacter : Coordinate w → Poly K w
  | .inr a => character K a
  | .inl b =>
    let q := (finProdFinEquiv.symm b).2
    Fin.cases (X (0, q) - X (Fin.last _, q))
      (fun a => if q = snd a then X (a.castSucc, fst a) + X (a.castSucc, snd a) -
          X (a.succ, fst a) - X (a.succ, snd a)
        else X (a.castSucc, q) - X (a.succ, q)) (finProdFinEquiv.symm b).1

/-- The product of the characters of the coordinates that a locus adds is the relation. -/
theorem prod_sdiff_restriction (T : Finset (Fin w.length)) (hb : b ∉ B) :
    ∏ j ∈ ((support T ∪ (insert b B).biUnion locus) \ (support T ∪ B.biUnion locus)) \
      (restriction T).map .inr, coordinateCharacter K j = relation K w T b := by
  have h1 : (((support T ∪ (insert b B).biUnion locus) \ (support T ∪ B.biUnion locus)) \
      (restriction T).map .inr).toLeft = {b} := by
    ext b'
    simp only [Finset.mem_toLeft, Finset.mem_sdiff, inl_mem_support_union]
    simp
    grind
  have h2 : (((support T ∪ (insert b B).biUnion locus) \ (support T ∪ B.biUnion locus)) \
      (restriction T).map .inr).toRight =
        Finset.univ.filter fun a => special a = b ∧ ¬ IsTriangular T a := by
    ext a
    simp only [Finset.mem_toRight, Finset.mem_sdiff, inr_mem_support_union, Finset.mem_map,
      Function.Embedding.inr_apply, Sum.inr.injEq, exists_eq_right, mem_restriction,
      Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, isTriangular_iff]
    grind
  rw [Finset.prod_sum_eq_prod_toLeft_mul_prod_toRight, h1, h2, Finset.prod_singleton]
  obtain ⟨⟨r, q⟩, rfl⟩ := finProdFinEquiv.surjective b
  simp only [coordinateCharacter, relation, Equiv.symm_apply_apply]
  cases r using Fin.cases with
  | zero =>
    have h (a : Fin w.length) : special a ≠ finProdFinEquiv (0, q) := fun h =>
      Fin.succ_ne_zero a (congrArg Prod.fst (finProdFinEquiv.injective h))
    simp [h]
  | succ a =>
    have h (a' : Fin w.length) : special a' = finProdFinEquiv (a.succ, q) ↔ a' = a ∧ q = fst a := by
      rw [special, finProdFinEquiv.injective.eq_iff, Prod.mk.injEq, Fin.succ_inj]
      grind
    simp only [h, Fin.cases_succ]
    by_cases hq : q = fst a
    · subst hq
      have h' : fst a ≠ snd a := fun h => by simpa [fst, snd, lo, hi] using congrArg Fin.val h
      rw [if_neg h', if_pos rfl]
      by_cases ht : IsTriangular T a
      · rw [if_pos ht, Finset.filter_false_of_mem, Finset.prod_empty]
        rintro a' - ⟨⟨rfl, -⟩, h''⟩
        exact h'' ht
      · rw [if_neg ht, Finset.prod_eq_single_of_mem a]
        · simpa using ht
        · simp +contextual
    · simp [hq]

/-- The product of the characters of the coordinates that a crossing moves. -/
theorem prod_cross (ha : a ∈ T) (B : Finset (Index w)) :
    (∏ i ∈ restriction T \ restriction (T.erase a) with
        .inr i ∈ support T ∪ B.biUnion locus, character K i) *
      ∏ j ∈ ((support (T.erase a) ∪ B.biUnion locus) \ (support T ∪ B.biUnion locus)) \
        (restriction (T.erase a)).map .inr, coordinateCharacter K j =
      if special a ∈ B ↔ (w.get a).2 then 1 else character K a := by
  by_cases h : (w.get a).2
  · have h1 : restriction T \ restriction (T.erase a) = ∅ := by
      ext a'
      simp only [Finset.mem_sdiff, mem_restriction, Finset.mem_erase, Finset.notMem_empty]
      grind
    have h2 : ((support (T.erase a) ∪ B.biUnion locus) \ (support T ∪ B.biUnion locus)) \
        (restriction (T.erase a)).map .inr = if special a ∈ B then ∅ else {.inr a} := by
      ext (b | a')
      · split <;> simp
      · simp only [Finset.mem_sdiff, inr_mem_support_union, Finset.mem_map,
          Function.Embedding.inr_apply, Sum.inr.injEq, exists_eq_right, mem_restriction,
          Finset.mem_erase]
        split <;> simp only [Finset.notMem_empty, Finset.mem_singleton, Sum.inr.injEq] <;> grind
    rw [h1, h2, Finset.filter_empty, Finset.prod_empty, one_mul,
      if_congr (iff_true_right h) rfl rfl]
    split <;> simp [coordinateCharacter]
  · have h1 : ((restriction T \ restriction (T.erase a)).filter fun i =>
        .inr i ∈ support T ∪ B.biUnion locus) = if special a ∈ B then {a} else ∅ := by
      ext a'
      simp only [Finset.mem_filter, Finset.mem_sdiff, inr_mem_support_union, mem_restriction,
        Finset.mem_erase]
      split <;> simp only [Finset.notMem_empty, Finset.mem_singleton] <;> grind
    have h2 : support (T.erase a) = support T := by
      ext (b | a')
      · simp
      · simp only [inr_mem_support, Finset.mem_erase]
        grind
    rw [h1, h2, sdiff_self, Finset.bot_eq_empty, Finset.empty_sdiff, Finset.prod_empty, mul_one,
      if_congr (iff_false_right h) rfl rfl, ite_not]
    split <;> simp

end StatementNotions.WebsterWilliamson.Edge
