/-
Sums over the products of two vertices with two contracted pairs of fields.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.InteriorFaces.SingleEdge
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.SortingDeterminant

/-!
# Two vertices with two contracted pairs

The fields at two vertices are listed by a numbering in which the first four form two contracted
pairs, the `A`-field first in each, and the others stand at the letters of a word.  Such products
are summed with their Koszul signs.  Exchanging the two vertices together with the two pairs
changes the sign, and exchanging the pairs alone costs `(-1) ^ n`.

## Main definitions

* `QuantisationTheory.BVBFV.IsPairNumbering`: such a numbering.
* `QuantisationTheory.BVBFV.pairSum`: the signed sum over numberings with a condition.

## Main results

* `QuantisationTheory.BVBFV.pairSum_relabel`: exchanging vertices and pairs changes the sign.
* `QuantisationTheory.BVBFV.pairSum_exchange`: exchanging the pairs.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV

variable {n r : ℕ} {P : PolarisedManifold n} {ι : Type} (V : Interaction n P.M ι)
  (G : GaugeData n P.M P.N)

/-- The fields at two bulk vertices. -/
abbrev PairSlot (τ : Fin (0 + 2) → V.Monomial) : Type :=
  HalfEdge V G τ ([] : List (G.variables ι).Point)

variable {V G}

/-- The vertex of a field. -/
def slotVertex {τ : Fin (0 + 2) → V.Monomial} : PairSlot V G τ → Fin (0 + 2) :=
  Sum.elim (fun g => g.1) fun g => g.1.elim0

/-- The field numbered `π⁻¹ k` is paired with the next one for `k = 0, 2`, and the others stand at
the letters of the word `w`. -/
def IsPairNumbering (w : Fin r → ι ⊕ ι) {τ : Fin (0 + 2) → V.Monomial}
    (π : PairSlot V G τ ≃ Fin (4 + r)) : Prop :=
  (∃ c, (π.symm (Fin.castAdd r 0)).field = Sum.inl c ∧
    (π.symm (Fin.castAdd r 1)).field = Sum.inr c) ∧
  (∃ c, (π.symm (Fin.castAdd r 2)).field = Sum.inl c ∧
    (π.symm (Fin.castAdd r 3)).field = Sum.inr c) ∧
  ∀ k, (π.symm (Fin.natAdd 4 k)).field = w k

/-- The vertices of the four contracted fields. -/
def HasPattern (p : Fin 4 → Fin (0 + 2)) {τ : Fin (0 + 2) → V.Monomial}
    (π : PairSlot V G τ ≃ Fin (4 + r)) : Prop :=
  ∀ k, slotVertex (π.symm (Fin.castAdd r k)) = p k

/-- The sign of bringing the product of two vertices into the order of the numbering. -/
def pairNumberingSign {τ : Fin (0 + 2) → V.Monomial} (π : PairSlot V G τ ≃ Fin (4 + r)) : ℤˣ :=
  sortingSign (actionOrder V G τ [] fun h => 2 + (π h).1)

variable (V G) in
open Classical in
/-- The signed sum, over the numberings with the property `C`, of `Φ` at the two coefficients. -/
def pairSum (w : Fin r → ι ⊕ ι) (x : P.M)
    (Φ : HomForm (EuclideanSpace ℝ (Fin (n + 1))) →
      HomForm (EuclideanSpace ℝ (Fin (n + 1))) → ℝ)
    (C : ∀ {τ : Fin (0 + 2) → V.Monomial}, (PairSlot V G τ ≃ Fin (4 + r)) → Prop) : ℝ :=
  ∑ τ : Fin (0 + 2) → V.Monomial, ∑ π : PairSlot V G τ ≃ Fin (4 + r),
    if IsPairNumbering w π ∧ C π then
      signValue (pairNumberingSign π) * Φ (V.coeffAt (τ 0) x) (V.coeffAt (τ 1) x)
    else 0

section Items

variable {τ : Fin (0 + 2) → V.Monomial}

variable (G) in
/-- The coefficient and the fields at a vertex. -/
def vertexBlock (τ : Fin (0 + 2) → V.Monomial) (d : Fin (0 + 2)) :
    List (Fin (0 + 2) ⊕ PairSlot V G τ) :=
  Sum.inl d :: (List.finRange (V.arity (τ d))).map fun p => Sum.inr (Sum.inl ⟨d, p⟩)

/-- The degree of a coefficient or field. -/
def itemDegree : Fin (0 + 2) ⊕ PairSlot V G τ → ℤ :=
  Sum.elim (fun d => (V.coeffDegree (τ d) : ℤ)) fun h => fieldDegree n h.field

/-- The key of a coefficient or field for a numbering. -/
def itemKey (π : PairSlot V G τ ≃ Fin (4 + r)) : Fin (0 + 2) ⊕ PairSlot V G τ → ℕ :=
  Sum.elim (fun d => d.1) fun h => 2 + (π h).1

/-- The action of two vertices in terms of their blocks. -/
theorem actionOrder_eq_keyed (rank : PairSlot V G τ → ℕ) :
    actionOrder V G τ [] rank =
      keyed itemDegree (Sum.elim (fun d => d.1) rank) (vertexBlock G τ 0 ++ vertexBlock G τ 1) := by
  rw [actionOrder_two]
  simp [keyed, vertexBlock, itemDegree, Function.comp_def, HalfEdge.field]

/-- The sign in terms of the two blocks. -/
theorem pairNumberingSign_eq (π : PairSlot V G τ ≃ Fin (4 + r)) :
    pairNumberingSign π =
      sortingSign (keyed itemDegree (itemKey π) (vertexBlock G τ 0 ++ vertexBlock G τ 1)) :=
  congrArg sortingSign (actionOrder_eq_keyed _)

/-- The total degree at a vertex. -/
theorem degreeTotal_vertexBlock (key : Fin (0 + 2) ⊕ PairSlot V G τ → ℕ) (d : Fin (0 + 2)) :
    degreeTotal (keyed itemDegree key (vertexBlock G τ d)) = (n : ℤ) + 1 := by
  rw [← coeffDegree_add_sum_fieldDegree (τ d)]
  simp [degreeTotal, keyed, vertexBlock, itemDegree, Function.comp_def, HalfEdge.field]

/-- The items in the order of the numbering. -/
def sortedItems (π : PairSlot V G τ ≃ Fin (4 + r)) : List (Fin (0 + 2) ⊕ PairSlot V G τ) :=
  [Sum.inl 0, Sum.inl 1] ++ (List.finRange (4 + r)).map fun k => Sum.inr (π.symm k)

/-- The two blocks are the items of the numbering. -/
theorem vertexBlock_perm_sortedItems (π : PairSlot V G τ ≃ Fin (4 + r)) :
    (vertexBlock G τ 0 ++ vertexBlock G τ 1).Perm (sortedItems π) := by
  refine (List.perm_ext_iff_of_nodup ?_ ?_).2 fun a => ?_
  · have hd : ∀ d, (vertexBlock G τ d).Nodup := fun d => by
      simp only [vertexBlock, List.nodup_cons, List.mem_map, reduceCtorEq, and_false, exists_false,
        not_false_eq_true, true_and]
      exact (List.nodup_finRange _).map fun p q h => by simpa using h
    refine List.Nodup.append (hd 0) (hd 1) fun a ha hb => ?_
    simp only [vertexBlock, List.mem_cons, List.mem_map] at ha hb
    rcases ha with rfl | ⟨p, -, rfl⟩ <;> rcases hb with hb | ⟨p', -, hb⟩ <;> simp at hb
  · refine List.nodup_cons.2 ⟨by simp, List.nodup_cons.2 ⟨by simp, ?_⟩⟩
    exact (List.nodup_finRange _).map (Sum.inr_injective.comp π.symm.injective)
  · rcases a with d | h
    · refine iff_of_true ?_ ?_
      · have : d = 0 ∨ d = 1 := by fin_cases d <;> simp
        rcases this with rfl | rfl <;> simp [vertexBlock]
      · have : d = 0 ∨ d = 1 := by fin_cases d <;> simp
        rcases this with rfl | rfl <;> simp [sortedItems]
    · refine iff_of_true ?_ ?_
      · rcases h with ⟨d, p⟩ | g
        swap
        · exact g.1.elim0
        have : d = 0 ∨ d = 1 := by fin_cases d <;> simp
        rcases this with rfl | rfl <;> simp [vertexBlock]
      · simp [sortedItems]
        exact ⟨π h, by simp⟩

/-- The numbering puts its items in increasing order. -/
theorem pairwise_itemKey_sortedItems (π : PairSlot V G τ ≃ Fin (4 + r)) :
    (sortedItems π).Pairwise fun a b => itemKey π a < itemKey π b := by
  simp only [sortedItems, List.cons_append, List.nil_append, List.pairwise_cons,
    List.pairwise_map, List.mem_cons, List.mem_map]
  refine ⟨?_, ?_, (List.pairwise_lt_finRange _).imp fun {k l} h => ?_⟩
  · rintro _ (rfl | ⟨k, -, rfl⟩) <;> simp [itemKey]
  · rintro _ ⟨k, -, rfl⟩
    simp [itemKey]
    omega
  · simp only [itemKey, Sum.elim_inr, Equiv.apply_symm_apply]
    exact Nat.add_lt_add_left h 2

/-- Changing the keys multiplies by the sign of the new keys in the order of the numbering. -/
theorem sortingSign_change_key (π : PairSlot V G τ ≃ Fin (4 + r))
    {g : Fin (0 + 2) ⊕ PairSlot V G τ → ℕ} (hg : Function.Injective g) :
    sortingSign (keyed itemDegree g (vertexBlock G τ 0 ++ vertexBlock G τ 1)) =
      pairNumberingSign π * sortingSign (keyed itemDegree g (sortedItems π)) := by
  have hperm := vertexBlock_perm_sortedItems π
  have hn : ((vertexBlock G τ 0 ++ vertexBlock G τ 1).map (itemKey π)).Nodup :=
    (hperm.map _).nodup_iff.2 (List.pairwise_map.2 ((pairwise_itemKey_sortedItems π).imp ne_of_lt))
  rw [pairNumberingSign_eq π, sortingSign_perm itemDegree hperm
    ((List.Nodup.of_map _ hn).map hg) hn
    ((pairwise_itemKey_sortedItems π).imp le_of_lt)]

end Items

/-- Exchanging the two pairs of numbers. -/
def pairExchange (r : ℕ) : Equiv.Perm (Fin (4 + r)) :=
  finSumFinEquiv.symm.trans (((finRotate 4).trans (finRotate 4)).sumCongr (Equiv.refl _) |>.trans
    finSumFinEquiv)

theorem pairExchange_castAdd (k : Fin 4) :
    pairExchange r (Fin.castAdd r k) = Fin.castAdd r (![2, 3, 0, 1] k) := by
  fin_cases k <;> simp [pairExchange]

theorem pairExchange_natAdd (k : Fin r) :
    pairExchange r (Fin.natAdd 4 k) = Fin.natAdd 4 k := by
  simp [pairExchange]

theorem pairExchange_symm (r : ℕ) : (pairExchange r).symm = pairExchange r := by
  refine Equiv.ext fun k => (Equiv.symm_apply_eq _).2 ?_
  induction k using Fin.addCases with
  | left k => fin_cases k <;> simp [pairExchange_castAdd]
  | right k => simp [pairExchange_natAdd]

section Exchange

variable {τ : Fin (0 + 2) → V.Monomial} {w : Fin r → ι ⊕ ι}

/-- The sign of exchanging the pairs, and possibly the two coefficients, in the order of the
numbering. -/
theorem sortingSign_sortedItems_exchange {π : PairSlot V G τ ≃ Fin (4 + r)}
    (hπ : IsPairNumbering w π) (c : Fin (0 + 2) → Fin (0 + 2)) :
    sortingSign (keyed itemDegree
        (Sum.elim (fun d => (c d).1) fun h => 2 + (pairExchange r (π h)).1) (sortedItems π)) =
      (if (c 1).1 < (c 0).1 then (V.coeffDegree (τ 0) : ℤ) * V.coeffDegree (τ 1) else 0).negOnePow *
        ((n : ℤ) * n).negOnePow := by
  obtain ⟨⟨i, hi, hi'⟩, ⟨j, hj, hj'⟩, -⟩ := hπ
  have hsplit : List.finRange (4 + r) =
      (List.finRange 4).map (Fin.castAdd r) ++ (List.finRange r).map (Fin.natAdd 4) := by
    simp only [List.finRange, List.ofFn_add, List.map_ofFn]
    rfl
  set deg : Fin (4 + r) → ℤ := fun k => fieldDegree n (π.symm k).field
  set key : Fin (4 + r) → ℕ := fun k => 2 + (pairExchange r k).1
  set rest : List (ℤ × ℕ) := (List.finRange r).map fun k =>
    (deg (Fin.natAdd 4 k), key (Fin.natAdd 4 k))
  have hlist : keyed itemDegree
      (Sum.elim (fun d => (c d).1) fun h => 2 + (pairExchange r (π h)).1) (sortedItems π) =
      [((V.coeffDegree (τ 0) : ℤ), (c 0).1), ((V.coeffDegree (τ 1) : ℤ), (c 1).1)] ++
        ([((1 : ℤ), 4), ((n : ℤ) - 1, 5)] ++ ([((1 : ℤ), 2), ((n : ℤ) - 1, 3)] ++ rest)) := by
    simp only [sortedItems, keyed, List.map_append, List.map_map, hsplit]
    simp [List.finRange, List.ofFn_succ, itemDegree, pairExchange_castAdd, rest, deg, key, hi, hi',
      hj, hj', fieldDegree, Function.comp_def]
  have hkey : ∀ y ∈ rest, 6 ≤ y.2 := fun y hy => by
    obtain ⟨k, -, rfl⟩ := List.mem_map.1 hy
    simp [key, pairExchange_natAdd]
    omega
  have hrest : rest.Pairwise fun a b => a.2 ≤ b.2 := by
    simp only [rest, List.pairwise_map]
    refine (List.pairwise_lt_finRange _).imp fun {k l} h => ?_
    have : k.1 < l.1 := h
    simp [key, pairExchange_natAdd]
    omega
  have htail : sortingSign ([((1 : ℤ), 4), ((n : ℤ) - 1, 5)] ++
      ([((1 : ℤ), 2), ((n : ℤ) - 1, 3)] ++ rest)) = ((n : ℤ) * n).negOnePow := by
    have h := sortingSign_swap_blocks [] [((1 : ℤ), 4), ((n : ℤ) - 1, 5)]
      [((1 : ℤ), 2), ((n : ℤ) - 1, 3)] rest (by simp)
    simp only [List.nil_append] at h
    rw [h, sortingSign_eq_one, mul_one]
    · simp [degreeTotal]
    · simp only [List.cons_append, List.nil_append, List.pairwise_cons, List.mem_cons]
      refine ⟨?_, ?_, ?_, ?_, hrest⟩ <;>
        intro y hy <;>
        repeat' rcases hy with rfl | hy
      all_goals first
        | simp
        | (have := hkey y hy; simp; omega)
  rw [hlist, sortingSign_append, htail, crossParity_eq_zero, Int.negOnePow_zero, mul_one]
  · congr 1
    simp only [sortingSign, sortingParity]
    congr 1
    by_cases h : (c 1).1 < (c 0).1 <;> simp [h]
  · intro a ha b hb
    have h0 : ∀ d, (c d).1 < 2 := fun d => (c d).2
    have hb2 : 2 ≤ b.2 := by
      simp only [List.cons_append, List.nil_append, List.mem_cons] at hb
      rcases hb with rfl | rfl | rfl | rfl | hb
      all_goals first
        | simp
        | (have := hkey b hb; omega)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · have := h0 0; simp; omega
    · have := h0 1; simp; omega

/-- The fields of an exchanged numbering. -/
theorem isPairNumbering_trans_exchange {τ' : Fin (0 + 2) → V.Monomial}
    {π : PairSlot V G τ ≃ Fin (4 + r)} (ρ : PairSlot V G τ' ≃ PairSlot V G τ)
    (hρ : ∀ h, (ρ h).field = h.field) :
    IsPairNumbering w ((ρ.trans π).trans (pairExchange r)) ↔ IsPairNumbering w π := by
  have hs : ∀ k, (((ρ.trans π).trans (pairExchange r)).symm k).field =
      (π.symm (pairExchange r k)).field := fun k => by
    rw [← hρ]
    simp [pairExchange_symm]
  simp only [IsPairNumbering, hs, pairExchange_castAdd, pairExchange_natAdd]
  exact and_left_comm

end Exchange

variable (G) in
/-- Renaming the two vertices. -/
def slotRev (τ : Fin (0 + 2) → V.Monomial) :
    PairSlot V G (τ ∘ Fin.rev) ≃ PairSlot V G τ :=
  Equiv.sumCongr (Equiv.sigmaCongrLeft (β := fun d => Fin (V.arity (τ d))) Fin.revPerm)
    (Equiv.refl _)

theorem slotRev_inl {τ : Fin (0 + 2) → V.Monomial} (d : Fin (0 + 2))
    (p : Fin (V.arity (τ d.rev))) :
    slotRev G τ (Sum.inl ⟨d, p⟩) = Sum.inl ⟨d.rev, p⟩ :=
  rfl

theorem field_slotRev {τ : Fin (0 + 2) → V.Monomial} (h : PairSlot V G (τ ∘ Fin.rev)) :
    (slotRev G τ h).field = h.field := by
  rcases h with ⟨d, p⟩ | g
  · rfl
  · exact g.1.elim0

theorem slotVertex_slotRev {τ : Fin (0 + 2) → V.Monomial} (h : PairSlot V G (τ ∘ Fin.rev)) :
    slotVertex (slotRev G τ h) = (slotVertex h).rev := by
  rcases h with ⟨d, p⟩ | g
  · rfl
  · exact g.1.elim0

theorem slotVertex_slotRev_symm {τ : Fin (0 + 2) → V.Monomial} (h : PairSlot V G τ) :
    slotVertex ((slotRev G τ).symm h) = (slotVertex h).rev := by
  obtain ⟨h, rfl⟩ := (slotRev G τ).surjective h
  rw [Equiv.symm_apply_apply, slotVertex_slotRev, Fin.rev_rev]

theorem pairExchange_index (k : Fin 4) :
    (![2, 3, 0, 1] : Fin 4 → Fin 4) (![2, 3, 0, 1] k) = k := by
  fin_cases k <;> rfl

/-- The pattern of a numbering with exchanged pairs. -/
theorem hasPattern_exchange {τ : Fin (0 + 2) → V.Monomial} {π : PairSlot V G τ ≃ Fin (4 + r)}
    (p : Fin 4 → Fin (0 + 2)) :
    HasPattern p (π.trans (pairExchange r)) ↔ HasPattern (p ∘ ![2, 3, 0, 1]) π := by
  constructor <;> intro h k <;> have h' := h (![2, 3, 0, 1] k) <;>
    simpa [pairExchange_symm, pairExchange_castAdd, pairExchange_index] using h'

/-- The pattern of a numbering with exchanged vertices and pairs. -/
theorem hasPattern_relabel {τ : Fin (0 + 2) → V.Monomial} {π : PairSlot V G τ ≃ Fin (4 + r)}
    (p : Fin 4 → Fin (0 + 2)) :
    HasPattern p (((slotRev G τ).trans π).trans (pairExchange r)) ↔
      HasPattern (fun k => (p (![2, 3, 0, 1] k)).rev) π := by
  constructor <;> intro h k <;> have h' := h (![2, 3, 0, 1] k) <;>
    simpa [pairExchange_symm, pairExchange_castAdd, pairExchange_index, slotVertex_slotRev_symm,
      Fin.rev_eq_iff] using h'

/-- **Exchanging the two vertices and the two pairs changes the sign.** -/
theorem pairNumberingSign_relabel {w : Fin r → ι ⊕ ι} {τ : Fin (0 + 2) → V.Monomial}
    {π : PairSlot V G τ ≃ Fin (4 + r)} (hπ : IsPairNumbering w π) :
    pairNumberingSign (((slotRev G τ).trans π).trans (pairExchange r)) =
      -(pairNumberingSign π *
        Int.negOnePow ((V.coeffDegree (τ 0) * V.coeffDegree (τ 1) : ℕ) : ℤ)) := by
  set g : Fin (0 + 2) ⊕ PairSlot V G τ → ℕ :=
    Sum.elim (fun d => d.rev.1) fun h => 2 + (pairExchange r (π h)).1 with hgdef
  have hg : Function.Injective g := by
    refine Function.Injective.sumElim (Fin.val_injective.comp Fin.rev_injective)
      (fun a b h => π.injective ((pairExchange r).injective (Fin.ext (by simpa using h))))
      fun d h => ?_
    have := d.rev.2
    omega
  have hlist : actionOrder V G (τ ∘ Fin.rev) []
      (fun h => 2 + ((((slotRev G τ).trans π).trans (pairExchange r)) h).1) =
      keyed itemDegree g (vertexBlock G τ 1) ++ keyed itemDegree g (vertexBlock G τ 0) := by
    rw [actionOrder_two]
    simp [keyed, vertexBlock, itemDegree, g, Function.comp_def, HalfEdge.field, slotRev_inl]
  have hne : ∀ a ∈ keyed itemDegree g (vertexBlock G τ 1),
      ∀ b ∈ keyed itemDegree g (vertexBlock G τ 0), b.2 ≠ a.2 := by
    intro a ha b hb he
    obtain ⟨a, ha', rfl⟩ := List.mem_map.1 ha
    obtain ⟨b, hb', rfl⟩ := List.mem_map.1 hb
    obtain rfl := hg he
    simp only [vertexBlock, List.mem_cons, List.mem_map] at ha' hb'
    rcases ha' with rfl | ⟨p, -, rfl⟩ <;> rcases hb' with hb' | ⟨p', -, hb'⟩ <;> simp at hb'
  have h := sortingSign_swap_blocks [] _ _ [] hne
  simp only [List.nil_append, List.append_nil] at h
  rw [pairNumberingSign, hlist, h, degreeTotal_vertexBlock, degreeTotal_vertexBlock,
    show keyed itemDegree g (vertexBlock G τ 0) ++ keyed itemDegree g (vertexBlock G τ 1) =
      keyed itemDegree g (vertexBlock G τ 0 ++ vertexBlock G τ 1) from List.map_append.symm,
    sortingSign_change_key π hg, hgdef, sortingSign_sortedItems_exchange hπ Fin.rev,
    if_pos (by simp), Nat.cast_mul]
  have e : (((n : ℤ) + 1) * ((n : ℤ) + 1)).negOnePow * ((n : ℤ) * n).negOnePow = -1 := by
    rw [← Int.negOnePow_add, Int.negOnePow_odd _ ⟨(n : ℤ) * n + n, by ring⟩]
  calc (((n : ℤ) + 1) * ((n : ℤ) + 1)).negOnePow *
        (pairNumberingSign π * (((V.coeffDegree (τ 0) : ℤ) * V.coeffDegree (τ 1)).negOnePow *
          ((n : ℤ) * n).negOnePow))
      = ((((n : ℤ) + 1) * ((n : ℤ) + 1)).negOnePow * ((n : ℤ) * n).negOnePow) *
          (pairNumberingSign π *
            ((V.coeffDegree (τ 0) : ℤ) * V.coeffDegree (τ 1)).negOnePow) := by ac_rfl
    _ = _ := by rw [e, neg_one_mul]

/-- Exchanging the two pairs alone. -/
theorem pairNumberingSign_exchange {w : Fin r → ι ⊕ ι} {τ : Fin (0 + 2) → V.Monomial}
    {π : PairSlot V G τ ≃ Fin (4 + r)} (hπ : IsPairNumbering w π) :
    pairNumberingSign (π.trans (pairExchange r)) =
      pairNumberingSign π * ((n : ℤ) * n).negOnePow := by
  have hg : Function.Injective (itemKey (π.trans (pairExchange r))) := by
    refine Function.Injective.sumElim Fin.val_injective
      (fun a b h => (π.trans (pairExchange r)).injective (Fin.ext (by simpa using h)))
      fun d h => ?_
    have := d.2
    omega
  rw [pairNumberingSign_eq, sortingSign_change_key π hg]
  refine congrArg (_ * ·) ?_
  refine (sortingSign_sortedItems_exchange hπ id).trans ?_
  simp

variable [Fintype ι]

omit [Fintype ι] in
/-- **Exchanging vertices and pairs changes the sum by a sign**, for `Φ` graded symmetric. -/
theorem pairSum_relabel (w : Fin r → ι ⊕ ι) (x : P.M)
    {Φ : HomForm (EuclideanSpace ℝ (Fin (n + 1))) →
      HomForm (EuclideanSpace ℝ (Fin (n + 1))) → ℝ}
    (hΦ : ∀ a b, Φ b a = (-1) ^ (a.1 * b.1) * Φ a b)
    {C C' : ∀ {τ : Fin (0 + 2) → V.Monomial}, (PairSlot V G τ ≃ Fin (4 + r)) → Prop}
    (hC : ∀ (τ : Fin (0 + 2) → V.Monomial) (π : PairSlot V G τ ≃ Fin (4 + r)),
      IsPairNumbering w π → (C' (((slotRev G τ).trans π).trans (pairExchange r)) ↔ C π)) :
    pairSum V G w x Φ C' = -pairSum V G w x Φ C := by
  classical
  simp only [pairSum, ← Finset.sum_neg_distrib]
  refine (Fintype.sum_equiv (Fin.revPerm.arrowCongr (Equiv.refl _)) _ _ fun τ => ?_).symm
  refine Fintype.sum_equiv ((slotRev G τ).symm.equivCongr (pairExchange r)) _ _ fun π => ?_
  rw [show (slotRev G τ).symm.equivCongr (pairExchange r) π =
    ((slotRev G τ).trans π).trans (pairExchange r) from Equiv.ext fun _ => rfl]
  by_cases hπ : IsPairNumbering w π ∧ C π
  · rw [if_pos hπ, if_pos ⟨(isPairNumbering_trans_exchange _ field_slotRev).2 hπ.1,
      (hC τ π hπ.1).2 hπ.2⟩]
    have hcoeff : Φ (V.coeffAt (τ 1) x) (V.coeffAt (τ 0) x) =
        signValue (Int.negOnePow ((V.coeffDegree (τ 0) * V.coeffDegree (τ 1) : ℕ) : ℤ)) *
          Φ (V.coeffAt (τ 0) x) (V.coeffAt (τ 1) x) := by
      rw [signValue_negOnePow]; exact hΦ _ _
    show _ = signValue (pairNumberingSign (τ := τ ∘ Fin.rev)
        (((slotRev G τ).trans π).trans (pairExchange r))) *
      Φ (V.coeffAt (τ 1) x) (V.coeffAt (τ 0) x)
    rw [pairNumberingSign_relabel hπ.1, hcoeff]
    generalize Int.negOnePow ((V.coeffDegree (τ 0) * V.coeffDegree (τ 1) : ℕ) : ℤ) = s
    have hneg : ∀ t : ℤˣ, signValue (-t) = -signValue t := fun t => by simp [signValue]
    rw [hneg, signValue_mul]
    linear_combination
      (-(signValue (pairNumberingSign π) * Φ (V.coeffAt (τ 0) x) (V.coeffAt (τ 1) x))) *
      (signValue_mul_self s).symm
  · rw [if_neg hπ, neg_zero, if_neg fun h => hπ ?_]
    have h1 := (isPairNumbering_trans_exchange _ field_slotRev).1 h.1
    exact ⟨h1, (hC τ π h1).1 h.2⟩

omit [Fintype ι] in
/-- **Exchanging the pairs** multiplies the sum by `(-1) ^ n`. -/
theorem pairSum_exchange (w : Fin r → ι ⊕ ι) (x : P.M)
    {Φ : HomForm (EuclideanSpace ℝ (Fin (n + 1))) →
      HomForm (EuclideanSpace ℝ (Fin (n + 1))) → ℝ}
    {C C' : ∀ {τ : Fin (0 + 2) → V.Monomial}, (PairSlot V G τ ≃ Fin (4 + r)) → Prop}
    (hC : ∀ (τ : Fin (0 + 2) → V.Monomial) (π : PairSlot V G τ ≃ Fin (4 + r)),
      IsPairNumbering w π → (C' (π.trans (pairExchange r)) ↔ C π)) :
    pairSum V G w x Φ C' = (-1) ^ n * pairSum V G w x Φ C := by
  classical
  simp only [pairSum, Finset.mul_sum]
  refine (Finset.sum_congr rfl fun τ _ => ?_).symm
  refine Fintype.sum_equiv ((Equiv.refl _).equivCongr (pairExchange r)) _ _ fun π => ?_
  have hp : IsPairNumbering w (π.trans (pairExchange r)) ↔ IsPairNumbering w π :=
    isPairNumbering_trans_exchange (Equiv.refl _) fun _ => rfl
  rw [show (Equiv.refl _).equivCongr (pairExchange r) π = π.trans (pairExchange r) from
    Equiv.ext fun _ => rfl]
  by_cases hπ : IsPairNumbering w π ∧ C π
  · rw [if_pos hπ, if_pos ⟨hp.2 hπ.1, (hC τ π hπ.1).2 hπ.2⟩, pairNumberingSign_exchange hπ.1,
      signValue_mul, show ((n : ℤ) * n) = ((n * n : ℕ) : ℤ) by push_cast; ring,
      signValue_negOnePow, neg_one_pow_congr (R := ℝ)
        (show Even (n * n) ↔ Even n by simp [Nat.even_mul])]
    ring
  · rw [if_neg hπ, mul_zero, if_neg fun h => hπ ⟨hp.1 h.1, (hC τ π (hp.1 h.1)).1 h.2⟩]

end QuantisationTheory.BVBFV
