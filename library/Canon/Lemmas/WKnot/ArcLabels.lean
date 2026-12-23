/-
Labellings of the pieces of a long Gauss diagram by elements of a group.
-/
import Canon.Lemmas.WKnot.WirtingerGroup

/-!
# Labellings of a long Gauss diagram

The passages of a long Gauss diagram cut the line into pieces, numbered from `0`.  A homomorphism
from the group of the diagram is the same as a labelling of these pieces that changes at the under
passages only, and there by conjugation with the label at the over passage.

## Main definitions

* `WKnot.LongGaussDiagram.IsLabelling`: these labellings.

## Main results

* `WKnot.LongGaussDiagram.isLabelling_arcAt`: the labelling by the generators.
* `WKnot.LongGaussDiagram.IsLabelling.exists_hom`: the homomorphism of a labelling.
-/

open List

namespace WKnot.LongGaussDiagram

variable (K : LongGaussDiagram) {G : Type*} [Group G]

/-- Elements of a group, one for each piece of the line, form a **labelling** if they satisfy the
relations of the crossings. -/
structure IsLabelling (x : ℕ → G) : Prop where
  overPassage : ∀ i < K.crossings, x (K.position (.inl i) + 1) = x (K.position (.inl i))
  underPassage : ∀ i < K.crossings, x (K.position (.inr i) + 1) =
    x (K.position (.inl i)) ^ (-K.sign i) * x (K.position (.inr i)) *
      x (K.position (.inl i)) ^ K.sign i

/-- Every place is that of a passage. -/
theorem exists_position_eq {p : ℕ} (hp : p < K.word.length) :
    ∃ i < K.crossings, p = K.position (.inl i) ∨ p = K.position (.inr i) := by
  have hd : (K.word.map (Sum.map Prod.fst Prod.fst)).Nodup :=
    K.valid_word.nodup.map_on fun x hx y hy h =>
      map_letter_injOn K.fst_injOn_arrows_word hx hy h
  have h1 : p < (K.word.map (Sum.map Prod.fst Prod.fst)).length := by rwa [length_map]
  have h2 := hd.idxOf_getElem p h1
  have h3 {a : ℕ × ℤˣ} (ha : a ∈ tails K.word) : a.1 < K.crossings := by
    have h : a.1 ∈ (tails K.word).map Prod.fst := mem_map_of_mem ha
    rwa [K.isGaussWord.1, mem_range] at h
  rw [getElem_map] at h2
  have h4 := getElem_mem hp
  rcases hx : K.word[p] with a | a <;> rw [hx] at h2 h4
  · exact ⟨a.1, h3 (mem_tails.2 h4), .inl h2.symm⟩
  · exact ⟨a.1, h3 (mem_tails.2 (K.valid_word.inr_mem_iff.1 h4)), .inr h2.symm⟩

/-- An arc is determined by the under passages before it. -/
theorem eq_of_isAfter_iff {a b : Option (Fin K.crossings)}
    (h : ∀ j, K.IsAfter j a ↔ K.IsAfter j b) : a = b := by
  have h1 {j k : Fin K.crossings} : K.IsAfter j (some k) ↔
      K.position (.inr j) ≤ K.position (.inr k) := by simp [IsAfter]
  have h2 (j : Fin K.crossings) : ¬ K.IsAfter j none := by simp [IsAfter]
  rcases a with _ | j <;> rcases b with _ | k
  · rfl
  · exact (h2 k ((h k).2 (h1.2 le_rfl))).elim
  · exact (h2 j ((h j).1 (h1.2 le_rfl))).elim
  · by_contra hjk
    exact K.position_inr_ne_inr k.2 (fun e => hjk (congrArg some (Fin.ext e)))
      (le_antisymm (h1.1 ((h k).2 (h1.2 le_rfl))) (h1.1 ((h j).1 (h1.2 le_rfl))))

theorem arcAt_zero : K.arcAt 0 = none :=
  K.eq_of_isAfter_iff fun j => by
    rw [isAfter_arcAt]
    simp [IsAfter]

theorem arcAt_position_inl (i : ℕ) : K.arcAt (K.position (.inl i) + 1) = K.arcTo (.inl i) :=
  K.eq_of_isAfter_iff fun j => by
    have := K.position_inr_ne_inl (i := i) j.2
    rw [isAfter_arcAt, isAfter_arcTo]
    omega

theorem arcAt_position_inr (i : Fin K.crossings) :
    K.arcAt (K.position (.inr i) + 1) = some i :=
  K.eq_of_isAfter_iff fun j => by
    rw [isAfter_arcAt]
    simp [IsAfter]

/-- The generators of the arcs form a labelling. -/
theorem isLabelling_arcAt : K.IsLabelling fun p =>
    (PresentedGroup.of (K.arcAt p) : PresentedGroup (Set.range K.wirtingerRelator)) where
  overPassage i _ := congrArg PresentedGroup.of (K.arcAt_position_inl i)
  underPassage i hi := by
    have h : PresentedGroup.mk (Set.range K.wirtingerRelator) (K.wirtingerRelator ⟨i, hi⟩) = 1 :=
      PresentedGroup.one_of_mem ⟨_, rfl⟩
    simp only [wirtingerRelator, map_mul, map_zpow, map_inv, mul_inv_eq_one] at h
    exact (congrArg PresentedGroup.of (K.arcAt_position_inr ⟨i, hi⟩)).trans h.symm

variable {K}

/-- **The homomorphism of a labelling** takes the generators to the labels. -/
theorem IsLabelling.exists_hom {x : ℕ → G} (hx : K.IsLabelling x) :
    ∃ φ : PresentedGroup (Set.range K.wirtingerRelator) →* G,
      ∀ p ≤ K.word.length, φ (.of (K.arcAt p)) = x p := by
  let f (a : Option (Fin K.crossings)) : G := a.elim (x 0) fun j => x (K.position (.inr j) + 1)
  have key (p : ℕ) (hp : p ≤ K.word.length) : f (K.arcAt p) = x p := by
    induction p with
    | zero => rw [arcAt_zero]; rfl
    | succ p ih =>
      obtain ⟨i, hi, rfl | rfl⟩ := K.exists_position_eq hp
      · rw [arcAt_position_inl, hx.overPassage i hi]
        exact ih (Nat.le_of_succ_le hp)
      · exact congrArg f (K.arcAt_position_inr ⟨i, hi⟩)
  have hle (y : ℕ ⊕ ℕ) : K.position y ≤ K.word.length :=
    idxOf_le_length.trans_eq (length_map _)
  refine ⟨PresentedGroup.toGroup (f := f) ?_, fun p hp => (PresentedGroup.toGroup.of _).trans
    (key p hp)⟩
  rintro _ ⟨i, rfl⟩
  simp only [wirtingerRelator, map_mul, map_zpow, map_inv, FreeGroup.lift_apply_of]
  rw [mul_inv_eq_one]
  exact (congrArg₂ (fun a b => a ^ (-K.sign i) * b * a ^ K.sign i) (key _ (hle (.inl i)))
    (key _ (hle (.inr i)))).trans (hx.underPassage i i.2).symm

end WKnot.LongGaussDiagram
