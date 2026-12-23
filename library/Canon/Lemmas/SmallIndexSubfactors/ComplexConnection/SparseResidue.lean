/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.SmallIndexSubfactors.ComplexConnection.SparseData

/-!
# Deciding the equations of sparse rows on residues

The rows of products and of fields are built from the tables by products only, so they
commute with every map of the tables that respects products, and a bound for the tables bounds
them. A sum of boundedly many bounded elements that vanishes modulo a large modulus vanishes.
Hence the equations may be evaluated in a cheap ring of residues, together with a length test.

## Main definitions

* `SmallIndexSubfactors.SparseRow.mapRow`, `mapTable`: change of the coordinates of rows.
* `SmallIndexSubfactors.SparseRow.sumAt`: the exact sum at a column.
* `SmallIndexSubfactors.SparseRow.Bounded`: all entries have height at most a bound.

## Main results

* `SmallIndexSubfactors.SparseRow.entry_fieldRow_congr`: values in a ring can be computed after a
  change of coordinates.
* `SmallIndexSubfactors.SparseRow.entry_eq_zero_of_height`: vanishing from vanishing residues.
-/

namespace SmallIndexSubfactors

namespace SparseRow

variable {C C' : Type}

/-- Change the coordinates of a row. -/
noncomputable def mapRow (φ : C → C') (l : List (ℕ × C)) : List (ℕ × C') :=
  mapEval (fun p => (p.1, φ p.2)) l

/-- Change the coordinates of a table of rows. -/
noncomputable def mapTable (φ : C → C') (T : ℕ → List (ℕ × C)) (i : ℕ) : List (ℕ × C') :=
  mapRow φ (T i)

/-- Changing the coordinates changes only the values. -/
theorem entry_mapRow {R : Type*} [CommRing R] (φ : C → C') (val : C' → R) (l : List (ℕ × C))
    (j : ℕ) : entry val (mapRow φ l) j = entry (fun x => val (φ x)) l j := by
  simp [entry, mapRow, Function.comp_def]

section Naturality

variable [Mul C] [Mul C'] {φ : C → C'} (hφ : ∀ x y, φ (x * y) = φ x * φ y)
include hφ

/-- The rows of products commute with multiplicative changes of coordinates. -/
theorem mapTable_compRow (m : ℕ) (ends ends' : ℕ → ℕ × ℕ) (T T' : ℕ → List (ℕ × C)) :
    mapTable φ (compRow m ends ends' T T') =
      compRow m ends ends' (mapTable φ T) (mapTable φ T') := by
  funext q
  simp [mapTable, mapRow, compRow, List.map_flatMap, List.flatMap_map, List.filter_map,
    Function.comp_def, hφ]

/-- Scaled rows commute with multiplicative changes of coordinates. -/
theorem mapTable_scaleRow (S : ℕ → List (ℕ × C)) (D : ℕ → C) :
    mapTable φ (scaleRow S D) = scaleRow (mapTable φ S) (fun i => φ (D i)) := by
  funext q
  simp [mapTable, mapRow, scaleRow, Function.comp_def, hφ]

/-- Transposed rows commute with multiplicative changes of coordinates that respect the
conjugations. -/
theorem mapTable_dualRow {cj : C → C} {cj' : C' → C'} (hcj : ∀ x, φ (cj x) = cj' (φ x))
    (S : ℕ → List (ℕ × C)) (D : ℕ → C) :
    mapTable φ (dualRow cj S D) = dualRow cj' (mapTable φ S) (fun i => φ (D i)) := by
  funext q
  simp [mapTable, mapRow, dualRow, Function.comp_def, hφ, hcj]

/-- The rows of the field equations commute with multiplicative changes of coordinates. -/
theorem mapRow_fieldRow (T T' c : ℕ → List (ℕ × C)) (κ' negκ : C) (f : ℕ) :
    mapRow φ (fieldRow T T' c κ' negκ f) =
      fieldRow (mapTable φ T) (mapTable φ T') (mapTable φ c) (φ κ') (φ negκ) f := by
  simp [mapTable, mapRow, fieldRow, List.map_flatMap, List.flatMap_map, Function.comp_def, hφ]

/-- The rows of the unitarity conditions commute with multiplicative changes of coordinates. -/
theorem mapRow_unitaryRow (N : ℕ) (u v : ℕ → ℕ) (nb : ℕ → List ℕ) (S : ℕ → List (ℕ × C))
    (W P : ℕ → C) (negk : C) (i : ℕ) :
    mapRow φ (unitaryRow N u v nb S W P negk i) =
      unitaryRow N u v nb (mapTable φ S) (fun i => φ (W i)) (fun i => φ (P i)) (φ negk) i := by
  simp [mapTable, mapRow, unitaryRow, List.map_flatMap, List.flatMap_map, List.filter_map,
    Function.comp_def, hφ]

end Naturality

section Congr

variable [Mul C] [Mul C'] {R : Type} [CommRing R] {ψ : C → R} {ρ : C' → R} {φ : C → C'}
  (hψ : ∀ x y, ψ (x * y) = ψ x * ψ y) (hρ : ∀ x y, ρ (x * y) = ρ x * ρ y)
  (hφ : ∀ x, ρ (φ x) = ψ x)
include hψ hρ hφ

/-- **The field equations evaluated in other coordinates.** -/
theorem entry_fieldRow_congr {T T' c : ℕ → List (ℕ × C)} {U U' : ℕ → List (ℕ × C')}
    (hU : mapTable ρ U = mapTable ψ T) (hU' : mapTable ρ U' = mapTable ψ T') (κ' negκ : C)
    (f q : ℕ) :
    entry ψ (fieldRow T T' c κ' negκ f) q =
      entry ρ (fieldRow U U' (mapTable φ c) (φ κ') (φ negκ) f) q := by
  have hc : mapTable ρ (mapTable φ c) = mapTable ψ c := by
    funext i
    simp [mapTable, mapRow, hφ]
  have h1 := entry_mapRow ψ id (fieldRow T T' c κ' negκ f) q
  have h2 := entry_mapRow ρ id (fieldRow U U' (mapTable φ c) (φ κ') (φ negκ) f) q
  rw [mapRow_fieldRow hψ] at h1
  rw [mapRow_fieldRow hρ, hU, hU', hc, hφ, hφ] at h2
  exact h1.symm.trans h2

end Congr

variable [Zero C] [Add C] [Mul C]

/-- The exact sum of the entries in one column. -/
def sumAt (l : List (ℕ × C)) (q : ℕ) : C :=
  match l with
  | [] => 0
  | p :: l => if p.1 = q then p.2 + sumAt l q else sumAt l q

/-- The value of the exact sum is the value of the row. -/
theorem val_sumAt {R : Type*} [CommRing R] {val : C → R} (h : IsValuation val)
    (l : List (ℕ × C)) (q : ℕ) : val (sumAt l q) = entry val l q := by
  induction l with
  | nil => exact h.map_zero
  | cons p l ih =>
    rw [sumAt, entry_cons]
    split_ifs
    · rw [h.map_add, ih]
    · rw [ih, zero_add]

/-- A height: subadditive, submultiplicative up to the factor `K`. -/
structure IsHeight (ht : C → ℕ) (K : ℕ) : Prop where
  /-- Zero has height zero. -/
  map_zero : ht 0 = 0
  /-- The height is subadditive. -/
  map_add : ∀ x y, ht (x + y) ≤ ht x + ht y
  /-- The height is submultiplicative up to `K`. -/
  map_mul : ∀ x y, ht (x * y) ≤ K * (ht x * ht y)

omit [Zero C] [Add C] [Mul C] in
/-- All entries of a row have height at most `B`. -/
def Bounded (ht : C → ℕ) (B : ℕ) (l : List (ℕ × C)) : Prop :=
  ∀ p ∈ l, ht p.2 ≤ B

variable {ht : C → ℕ} {K : ℕ}

/-- The height of an exact sum. -/
theorem height_sumAt (h : IsHeight ht K) {B : ℕ} {l : List (ℕ × C)} (hl : Bounded ht B l)
    (q : ℕ) : ht (sumAt l q) ≤ l.length * B := by
  induction l with
  | nil => simp [sumAt, h.map_zero]
  | cons p l ih =>
    rw [Bounded, List.forall_mem_cons] at hl
    have ih := ih hl.2
    rw [sumAt, List.length_cons, Nat.succ_mul]
    split_ifs
    · exact (h.map_add _ _).trans (by have := hl.1; omega)
    · omega

/-- **Vanishing from vanishing residues.** -/
theorem entry_eq_zero_of_height {R : Type*} [CommRing R] {val : C → ℂ} {ψ : C → R}
    (hval : IsValuation val) (hψ : IsValuation ψ) (h : IsHeight ht K) {lim : ℕ}
    (hsmall : ∀ x, ψ x = 0 → ht x < lim → val x = 0) {B : ℕ} {l : List (ℕ × C)}
    (hl : Bounded ht B l) (hlen : l.length * B < lim) (q : ℕ) (h0 : entry ψ l q = 0) :
    entry val l q = 0 := by
  rw [← val_sumAt hval]
  exact hsmall _ (by rw [val_sumAt hψ, h0]) ((height_sumAt h hl q).trans_lt hlen)

/-- The bound for scaled rows. -/
theorem bounded_scaleRow (h : IsHeight ht K) {B H : ℕ} {S : ℕ → List (ℕ × C)} {D : ℕ → C}
    (hS : ∀ i, Bounded ht B (S i)) (hD : ∀ i, ht (D i) ≤ H) (i : ℕ) :
    Bounded ht (K * (B * H)) (scaleRow S D i) := by
  intro p hp
  simp only [scaleRow, mapEval_eq] at hp
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hp
  exact (h.map_mul _ _).trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul (hS i a ha) (hD _)))

/-- The bound for transposed rows. -/
theorem bounded_dualRow (h : IsHeight ht K) {cj : C → C} (hcj : ∀ x, ht (cj x) = ht x) {B H : ℕ}
    {S : ℕ → List (ℕ × C)} {D : ℕ → C} (hS : ∀ i, Bounded ht B (S i)) (hD : ∀ i, ht (D i) ≤ H)
    (i : ℕ) : Bounded ht (K * (B * H)) (dualRow cj S D i) := by
  intro p hp
  simp only [dualRow, mapEval_eq] at hp
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hp
  exact (h.map_mul _ _).trans
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul ((hcj _).trans_le (hS i a ha)) (hD _)))

/-- The bound for rows of products. -/
theorem bounded_compRow (h : IsHeight ht K) {B B' m : ℕ} {ends ends' : ℕ → ℕ × ℕ}
    {T T' : ℕ → List (ℕ × C)} (hT : ∀ i, Bounded ht B (T i)) (hT' : ∀ i, Bounded ht B' (T' i))
    (q : ℕ) : Bounded ht (K * (B * B')) (compRow m ends ends' T T' q) := by
  intro p hp
  simp only [compRow, bindEval_eq, mapEval_eq, filterEval_eq, List.mem_flatMap, List.mem_map,
    List.mem_filter] at hp
  obtain ⟨a, ha, b, ⟨hb, -⟩, rfl⟩ := hp
  exact (h.map_mul _ _).trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul (hT _ a ha) (hT' _ b hb)))

/-- The bound for the rows of the field equations. -/
theorem bounded_fieldRow (h : IsHeight ht K) {B B' Bc H : ℕ} {T T' c : ℕ → List (ℕ × C)}
    {κ' negκ : C} (hT : ∀ i, Bounded ht B (T i)) (hT' : ∀ i, Bounded ht B' (T' i))
    (hc : ∀ i, Bounded ht Bc (c i)) (hκ : ht κ' ≤ H) (hκ' : ht negκ ≤ H) (f : ℕ) :
    Bounded ht (K * (K * (H * (Bc * max B B')))) (fieldRow T T' c κ' negκ f) := by
  intro p hp
  simp only [fieldRow, appendEval_eq, bindEval_eq, mapEval_eq, List.mem_append, List.mem_flatMap,
    List.mem_map] at hp
  rcases hp with ⟨a, ha, b, hb, rfl⟩ | ⟨a, ha, b, hb, rfl⟩
  · calc ht (κ' * a.2 * b.2) ≤ K * (ht (κ' * a.2) * ht b.2) := h.map_mul _ _
      _ ≤ K * (K * (H * Bc) * max B B') := by
        gcongr
        · exact (h.map_mul _ _).trans
            (Nat.mul_le_mul_left _ (Nat.mul_le_mul hκ (hc _ a ha)))
        · exact (hT _ b hb).trans (le_max_left _ _)
      _ = _ := by ring
  · calc ht (negκ * a.2 * b.2) ≤ K * (ht (negκ * a.2) * ht b.2) := h.map_mul _ _
      _ ≤ K * (K * (H * max B B') * Bc) := by
        gcongr
        · exact (h.map_mul _ _).trans
            (Nat.mul_le_mul_left _ (Nat.mul_le_mul hκ' ((hT' _ a ha).trans (le_max_right _ _))))
        · exact hc _ b hb
      _ = _ := by ring

/-- The bound for a row of the unitarity conditions, from bounds on the rows of the first `n`
edges. -/
theorem bounded_unitaryRow (h : IsHeight ht K) {B H n N : ℕ} {u v : ℕ → ℕ} {nb : ℕ → List ℕ}
    {S : ℕ → List (ℕ × C)} {W P : ℕ → C} {negk : C} (hn : ∀ i < n, ∀ p ∈ S i, p.1 < n)
    (hS : ∀ i < n, Bounded ht B (S i)) (hW : ∀ i < n, ht (W i) ≤ H) (hP : ∀ i < n, ht (P i) ≤ H)
    (hk : ht negk ≤ H) {i : ℕ} (hi : i < n) :
    Bounded ht (K * (K * (H * (K * (B * H))) * B) + H) (unitaryRow N u v nb S W P negk i) := by
  intro p hp
  simp only [unitaryRow, appendEval_eq, bindEval_eq, mapEval_eq, filterEval_eq, List.mem_append,
    List.mem_flatMap, List.mem_map, List.mem_filter] at hp
  rcases hp with ⟨a, ha, b, ⟨hb, -⟩, rfl⟩ | ⟨d, -, rfl⟩
  · refine le_trans ((h.map_mul _ _).trans (Nat.mul_le_mul_left _ ?_)) (Nat.le_add_right _ _)
    refine Nat.mul_le_mul ((h.map_mul _ _).trans (Nat.mul_le_mul_left _ ?_))
      (hS _ (hn i hi a ha) b hb)
    exact Nat.mul_le_mul (hP i hi) ((h.map_mul _ _).trans (Nat.mul_le_mul_left _
      (Nat.mul_le_mul (hS i hi a ha) (hW _ (hn i hi a ha)))))
  · exact hk.trans (Nat.le_add_left _ _)

end SparseRow

end SmallIndexSubfactors
