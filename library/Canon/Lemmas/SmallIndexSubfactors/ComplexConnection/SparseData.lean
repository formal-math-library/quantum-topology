/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.SmallIndexSubfactors.ComplexConnection.SparseField

/-!
# Scaled data from sparse rows

The conditions of complex scaled data, tested on rows. The rows of the cells are Hermitian and
supported on pairs of adjacent edges; for each edge the products of two cells with a common middle
edge, added up by the far end of the middle edge, give the identity matrix.

## Main definitions

* `SmallIndexSubfactors.SparseRow.cellCheck`: Hermitian and supported.
* `SmallIndexSubfactors.SparseRow.unitaryRow`, `endCheck`: one of the two unitarity
  conditions.

## Main results

* `SmallIndexSubfactors.SparseRow.entry_conj_of_cellCheck`,
  `entry_eq_zero_of_cellCheck`, `unitary_of_rows`: soundness.
* `SmallIndexSubfactors.SparseRow.presents_scaling`, `presents_dualScaling`: the presentations of
  scaled data and of its conjugate.
-/

open Subfactor
open scoped ComplexConjugate ComplexOrder

namespace SmallIndexSubfactors

namespace SparseRow

variable {C : Type} {val : C → ℂ}

/-- In a row with distinct columns the value at a column is its entry. -/
theorem entry_eq_of_mem {l : List (ℕ × C)} (hl : (l.map Prod.fst).Nodup) {p : ℕ × C} (hp : p ∈ l) :
    entry val l p.1 = val p.2 := by
  induction l with
  | nil => exact absurd hp List.not_mem_nil
  | cons q l ih =>
    rw [List.map_cons, List.nodup_cons] at hl
    rcases List.mem_cons.1 hp with rfl | hp
    · rw [entry_cons, if_pos rfl, entry_eq_zero fun r hr h => hl.1 (List.mem_map.2 ⟨r, hr, h⟩),
        add_zero]
    · rw [entry_cons, if_neg fun h => hl.1 (List.mem_map.2 ⟨p, hp, h.symm⟩), zero_add, ih hl.2 hp]

/-- The cells are supported on the pairs of adjacent edges among the first `n`, have distinct
columns in each row and are Hermitian under the conjugation `cj`. -/
def cellCheck [DecidableEq C] (cj : C → C) (n : ℕ) (nbK nbL : ℕ → List ℕ) (ends : ℕ → ℕ × ℕ)
    (S : ℕ → List (ℕ × C)) : Bool :=
  (List.range n).all fun i =>
    decide ((S i).map Prod.fst).Nodup &&
      (S i).all fun p => decide (p.1 < n) && (nbK (ends i).1).contains (ends p.1).1 &&
        (nbL (ends i).2).contains (ends p.1).2 && (S p.1).contains (i, cj p.2)

section Cells

variable [DecidableEq C] {cj : C → C} {n : ℕ} {nbK nbL : ℕ → List ℕ} {ends : ℕ → ℕ × ℕ}
  {S : ℕ → List (ℕ × C)}

/-- What the test says about one row. -/
theorem of_cellCheck (h : cellCheck cj n nbK nbL ends S = true) {i : ℕ} (hi : i < n) :
    ((S i).map Prod.fst).Nodup ∧ ∀ p ∈ S i, p.1 < n ∧ (ends p.1).1 ∈ nbK (ends i).1 ∧
      (ends p.1).2 ∈ nbL (ends i).2 ∧ (i, cj p.2) ∈ S p.1 := by
  have h' := List.all_eq_true.1 h i (List.mem_range.2 hi)
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, List.contains_eq_mem] at h'
  exact ⟨h'.1, fun p hp => ⟨(h'.2 p hp).1.1.1, (h'.2 p hp).1.1.2, (h'.2 p hp).1.2, (h'.2 p hp).2⟩⟩

/-- Cells that pass the test are Hermitian. -/
theorem entry_conj_of_cellCheck (hcj : ∀ x, conj (val x) = val (cj x))
    (h : cellCheck cj n nbK nbL ends S = true) {i j : ℕ} (hi : i < n) (hj : j < n) :
    conj (entry val (S i) j) = entry val (S j) i := by
  obtain ⟨hni, hpi⟩ := of_cellCheck h hi
  obtain ⟨hnj, hpj⟩ := of_cellCheck h hj
  by_cases hex : ∃ p ∈ S i, p.1 = j
  · obtain ⟨p, hp, rfl⟩ := hex
    rw [entry_eq_of_mem hni hp, hcj]
    exact (entry_eq_of_mem (p := (i, cj p.2)) hnj (hpi p hp).2.2.2).symm
  · rw [entry_eq_zero fun p hp h => hex ⟨p, hp, h⟩, map_zero, entry_eq_zero fun p hp h => ?_]
    exact hex ⟨(j, cj p.2), h ▸ (hpj p hp).2.2.2, rfl⟩

/-- Cells that pass the test vanish off the pairs of adjacent edges. -/
theorem entry_eq_zero_of_cellCheck (h : cellCheck cj n nbK nbL ends S = true) {i j : ℕ}
    (hi : i < n) (hij : ¬ ((ends j).1 ∈ nbK (ends i).1 ∧ (ends j).2 ∈ nbL (ends i).2)) :
    entry val (S i) j = 0 := by
  refine entry_eq_zero fun p hp h' => hij ?_
  obtain ⟨-, h1, h2, -⟩ := (of_cellCheck h hi).2 p hp
  exact h' ▸ ⟨h1, h2⟩

end Cells

section Unitary

variable [Zero C] [Add C] [Mul C]

/-- The products of the two cells through the middle edges, weighted by `W` and multiplied by
`P`, at the column `e₂ * N + v e'` for the last edge `e₂` and the far end `v e'` of the middle
edge; then the identity with the negative constant. -/
noncomputable def unitaryRow (N : ℕ) (u v : ℕ → ℕ) (nb : ℕ → List ℕ) (S : ℕ → List (ℕ × C))
    (W P : ℕ → C) (negk : C) (i : ℕ) : List (ℕ × C) :=
  appendEval
    (bindEval (fun a =>
      let w := P i * (a.2 * W a.1)
      mapEval (fun b => (b.1 * N + v a.1, w * b.2))
        (filterEval (fun b => Nat.beq (u b.1) (u i)) (S a.1))) (S i))
    (mapEval (fun d => (i * N + d, negk)) (nb (v i)))

/-- The far ends and their neighbours are vertices below `N`, none repeated. -/
def endCheck (n N : ℕ) (v : ℕ → ℕ) (nb : ℕ → List ℕ) : Bool :=
  (List.range n).all fun i =>
    decide (v i < N) && (nb (v i)).all (fun d => decide (d < N)) && decide (nb (v i)).Nodup

omit [Zero C] [Add C] [Mul C] in
/-- The value of a constant row on distinct columns. -/
theorem entry_map_const (x : C) {l : List ℕ} (hl : l.Nodup) {f : ℕ → ℕ}
    (hf : Function.Injective f) (d : ℕ) :
    entry val (l.map fun a => (f a, x)) (f d) = if d ∈ l then val x else 0 := by
  by_cases hd : d ∈ l
  · rw [if_pos hd]
    refine entry_eq_of_mem (p := (f d, x)) ?_ (List.mem_map.2 ⟨d, hd, rfl⟩)
    rw [List.map_map]
    exact hl.map hf
  · rw [if_neg hd, entry_eq_zero]
    intro p hp h
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hp
    exact hd (hf h ▸ ha)

/-- **The unitarity condition from vanishing rows.** -/
theorem unitary_of_rows (hval : IsValuation val) {E : Type} [Fintype E]
    [DecidableEq E] {key : E → ℕ} (hkey : Function.Injective key) {n : ℕ}
    (hn : ∀ j, j < n ↔ ∃ e, key e = j) {N : ℕ} {u v : ℕ → ℕ} {nb : ℕ → List ℕ}
    {S : ℕ → List (ℕ × C)} {W P : ℕ → C} {k negk : C}
    (hk : k * k + negk = 0) (hS : ∀ i < n, ∀ p ∈ S i, p.1 < n)
    (h : endCheck n N v nb = true) (hzero : ∀ i < n, ∀ q, entry val
      (unitaryRow N u v nb S W P negk i) q = 0) (e₁ e₂ : E) {d : ℕ} (hd : d < N)
    (he : u (key e₁) = u (key e₂)) (hd₁ : d ∈ nb (v (key e₁))) :
    (∑ e', if v (key e') = d then entry val (S (key e₁)) (key e') *
        entry val (S (key e')) (key e₂) * val (W (key e')) else 0) * val (P (key e₁)) =
      if e₁ = e₂ then val k * val k else 0 := by
  have hlt : ∀ e, key e < n := fun e => (hn _).2 ⟨e, rfl⟩
  have hall := fun i hi => List.all_eq_true.1 h i (List.mem_range.2 (Nat.lt_of_lt_of_le hi le_rfl))
  have h1 := hall _ (hlt e₁)
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h1
  have h0 := hzero _ (hlt e₁) (key e₂ * N + d)
  have hv : ∀ i < n, v i < N := fun i hi => by
    have := hall i hi
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    exact this.1.1
  have hdec : ∀ i x, x < N → i * N + x = key e₂ * N + d → i = key e₂ ∧ x = d := by
    intro i x hx h
    have e1 : ∀ i x, x < N → (i * N + x) / N = i ∧ (i * N + x) % N = x := fun i x hx => by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hx, Nat.zero_add,
        Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hx]
      exact ⟨rfl, rfl⟩
    exact ⟨by rw [← (e1 i x hx).1, h, (e1 _ _ hd).1], by rw [← (e1 i x hx).2, h, (e1 _ _ hd).2]⟩
  simp only [unitaryRow, appendEval_eq, bindEval_eq, mapEval_eq, filterEval_eq] at h0
  rw [entry_append, entry_flatMap] at h0
  have hinner : ∀ a ∈ S (key e₁),
      entry val (((S a.1).filter fun b => Nat.beq (u b.1) (u (key e₁))).map fun b =>
        (b.1 * N + v a.1, P (key e₁) * (a.2 * W a.1) * b.2)) (key e₂ * N + d) =
      val a.2 * (if v a.1 = d then
        val (P (key e₁)) * entry val (S a.1) (key e₂) * val (W a.1) else 0) := by
    intro a ha
    have hlta := hv _ (hS _ (hlt e₁) a ha)
    generalize S a.1 = l
    induction l with
    | nil => simp [entry]
    | cons b l ih =>
      rw [List.filter_cons]
      by_cases hc : u b.1 = u (key e₁)
      · rw [if_pos (Nat.beq_eq ▸ hc), List.map_cons, entry_cons, ih, entry_cons]
        by_cases hq : v a.1 = d
        · by_cases hb : b.1 = key e₂
          · rw [if_pos hq, if_pos hq, if_pos hb, if_pos (by rw [hb, hq])]
            simp only [hval.map_mul]
            ring
          · rw [if_pos hq, if_pos hq, if_neg hb, if_neg fun h => hb (hdec _ _ hlta h).1]
            ring
        · rw [if_neg hq, if_neg hq, if_neg fun h => hq (hdec _ _ hlta h).2]
          ring
      · rw [if_neg (by simpa using hc), ih, entry_cons,
          if_neg fun hb : b.1 = key e₂ => hc (by rw [hb, he]), zero_add]
  simp only [List.map_congr_left hinner] at h0
  rw [show (fun a : ℕ × C => val a.2 * (if v a.1 = d then
      val (P (key e₁)) * entry val (S a.1) (key e₂) * val (W a.1) else 0)) = fun a => val a.2 *
      (fun i => if v i = d then val (P (key e₁)) * entry val (S i) (key e₂) * val (W i) else 0)
        a.1 from rfl,
    sum_entry_mul (val := val) hkey (fun a ha => (hn _).1 (hS _ (hlt e₁) a ha))
      (fun i => if v i = d then val (P (key e₁)) * entry val (S i) (key e₂) * val (W i) else 0)]
    at h0
  have hconst : entry val ((nb (v (key e₁))).map fun x => (key e₁ * N + x, negk))
      (key e₂ * N + d) = -(if e₁ = e₂ then val k * val k else 0) := by
    have hneg : val negk = -(val k * val k) := by
      rw [eq_neg_iff_add_eq_zero, add_comm, ← hval.map_mul, ← hval.map_add, hk, hval.map_zero]
    split_ifs with h12
    · subst h12
      rw [entry_map_const negk h1.2 (f := fun x => key e₁ * N + x)
        (fun x y hxy => Nat.add_left_cancel hxy) d, if_pos hd₁, hneg]
    · rw [neg_zero, entry_eq_zero]
      intro p hp h
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hp
      exact h12 (hkey (hdec _ _ (h1.1.2 x hx) h).1)
  rw [hconst, add_neg_eq_zero] at h0
  rw [← h0, Finset.sum_mul]
  refine Finset.sum_congr rfl fun e' _ => ?_
  split_ifs <;> ring

/-- The rows of the cells times the scales. -/
noncomputable def scaleRow (S : ℕ → List (ℕ × C)) (D : ℕ → C) (i : ℕ) : List (ℕ × C) :=
  mapEval (fun p => (p.1, p.2 * D p.1)) (S i)

/-- The rows of the transposed cells times the scales, for cells Hermitian under `cj`. -/
noncomputable def dualRow (cj : C → C) (S : ℕ → List (ℕ × C)) (D : ℕ → C) (i : ℕ) : List (ℕ × C) :=
  mapEval (fun p => (p.1, cj p.2 * D p.1)) (S i)

/-- **The presentation of scaled data.** -/
theorem presents_scaling (hval : IsValuation val) {K L : StringGraph}
    (A : ComplexScaledData (RingHom.id ℂ) K L) {iK : K.V → ℕ} {iL : L.V → ℕ} {key : A.E → ℕ}
    (hkey : Function.Injective key) {ends : ℕ → ℕ × ℕ}
    (hends : ∀ e, ends (key e) = (iK (A.s e), iL (A.t e))) {S : ℕ → List (ℕ × C)} {D : ℕ → C}
    {k : C} (hmem : ∀ e, ∀ p ∈ S (key e), ∃ e', key e' = p.1)
    (hS : ∀ e e', A.S e e' = entry val (S (key e)) (key e'))
    (hD : ∀ e, val (D (key e)) = A.Δ e * A.νL (A.t e)) (hk : val k = A.k) :
    Presents val A.scaling iK iL key ends (scaleRow S D) k := by
  refine ⟨hkey, hends, fun e p hp => ?_, fun e e' => ?_, hk⟩
  · rw [scaleRow, mapEval_eq] at hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    exact hmem e q hq
  · rw [scaleRow, mapEval_eq, entry_map_mul_fun hval, ← hS, hD]
    rfl

/-- **The presentation of the conjugate of scaled data.** -/
theorem presents_dualScaling (hval : IsValuation val) {K L : StringGraph}
    (A : ComplexScaledData (RingHom.id ℂ) K L) {iK : K.V → ℕ} {iL : L.V → ℕ} {key : A.E → ℕ}
    (hkey : Function.Injective key) {ends : ℕ → ℕ × ℕ}
    (hends : ∀ e, ends (key e) = (iK (A.s e), iL (A.t e))) {S : ℕ → List (ℕ × C)} {D : ℕ → C}
    {k : C} {cj : C → C} (hcj : ∀ x, conj (val x) = val (cj x))
    (hmem : ∀ e, ∀ p ∈ S (key e), ∃ e', key e' = p.1)
    (hS : ∀ e e', A.S e e' = entry val (S (key e)) (key e'))
    (hD : ∀ e, val (D (key e)) = A.Δ e * A.νK (A.s e)) (hk : val k = A.k) :
    Presents val A.dualScaling iL iK key (fun q => ((ends q).2, (ends q).1)) (dualRow cj S D)
      k := by
  refine ⟨hkey, fun e => ?_, fun e p hp => ?_, fun e e' => ?_, hk⟩
  · rw [hends]
  · rw [dualRow, mapEval_eq] at hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    exact hmem e q hq
  · have hconj : ∀ l : List (ℕ × C),
        entry val (l.map fun p => (p.1, cj p.2 * D p.1)) (key e') =
          conj (entry val l (key e')) * val (D (key e')) := by
      intro l
      induction l with
      | nil => simp [entry]
      | cons p l ih =>
        rw [List.map_cons, entry_cons, entry_cons, ih, hval.map_mul, ← hcj, map_add]
        split_ifs with h
        · rw [h]; ring
        · rw [map_zero]; ring
    rw [dualRow, mapEval_eq, hconj, ← hS, hD, show conj (A.S e e') = A.S e' e from A.herm e e']
    rfl

end Unitary

end SparseRow

end SmallIndexSubfactors
