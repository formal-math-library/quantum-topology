import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Module.Defs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Ring

/-!
# Deleting vertices of a finite ordered set

The vertices of a finite subset `s` of a linearly ordered type are listed in increasing order by
Mathlib's `Finset.orderEmbOfFin`.  This file records what happens to the list when vertices are
deleted, and the cancellation of signs behind `∂ ∘ ∂ = 0` for ordered simplices.

* `Finset.orderEmbOfFin_erase`: after the `j`-th vertex is deleted, the `i`-th vertex is the
  `j.succAbove i`-th of the original ones.
* `Finset.erase_erase_orderEmbOfFin`: deleting the `j`-th vertex and then the `i`-th of the
  remaining ones, for `j ≤ i`, gives the same set as deleting the `(i + 1)`-st vertex and then
  the `j`-th of the remaining ones.
* `Fin.sum_sum_neg_one_pow_smul_eq_zero`: a double alternating sum vanishes when its terms
  satisfy this symmetry.
-/

namespace Finset

variable {α : Type*} [LinearOrder α]

/-- After the `j`-th vertex of `s` is deleted, the `i`-th vertex in increasing order is the
`j.succAbove i`-th vertex of `s`. -/
theorem orderEmbOfFin_erase (s : Finset α) {k : ℕ} (h : s.card = k + 1) (j : Fin (k + 1))
    (h' : (s.erase (s.orderEmbOfFin h j)).card = k) (i : Fin k) :
    (s.erase (s.orderEmbOfFin h j)).orderEmbOfFin h' i = s.orderEmbOfFin h (j.succAbove i) := by
  have key := orderEmbOfFin_unique h' (f := fun i => s.orderEmbOfFin h (j.succAbove i))
    (fun x => mem_erase.2 ⟨fun hx => Fin.succAbove_ne j x ((s.orderEmbOfFin h).injective hx),
      orderEmbOfFin_mem s h _⟩)
    ((s.orderEmbOfFin h).strictMono.comp (Fin.strictMono_succAbove j))
  exact (congrFun key i).symm

/-- Deleting the `j`-th vertex of `s` and then the `i`-th of the remaining vertices, for
`j ≤ i`, gives the same set as deleting the `(i + 1)`-st vertex and then the `j`-th of the
remaining ones. -/
theorem erase_erase_orderEmbOfFin (s : Finset α) {k : ℕ} (h : s.card = k + 2)
    (j : Fin (k + 2)) (i : Fin (k + 1)) (hji : (j : ℕ) ≤ i)
    (h₁ : (s.erase (s.orderEmbOfFin h j)).card = k + 1)
    (h₂ : (s.erase (s.orderEmbOfFin h i.succ)).card = k + 1) :
    (s.erase (s.orderEmbOfFin h j)).erase ((s.erase (s.orderEmbOfFin h j)).orderEmbOfFin h₁ i) =
      (s.erase (s.orderEmbOfFin h i.succ)).erase
        ((s.erase (s.orderEmbOfFin h i.succ)).orderEmbOfFin h₂
          (j.castLT (lt_of_le_of_lt hji i.is_lt))) := by
  rw [orderEmbOfFin_erase s h j h₁ i, orderEmbOfFin_erase s h i.succ h₂ _,
    Fin.succAbove_of_le_castSucc j i (Fin.le_def.2 (by simpa using hji)),
    Fin.succAbove_of_castSucc_lt i.succ _ (Fin.lt_def.2 (by simp; omega)), Fin.castSucc_castLT,
    erase_right_comm]

/-- The increasing list of the vertices of a finite set is any strictly increasing list of
elements of the set of the right length. -/
theorem orderEmbOfFin_eq_of_strictMono {s : Finset α} {k : ℕ} (h : s.card = k) {f : Fin k → α}
    (hfs : ∀ x, f x ∈ s) (hf : StrictMono f) (i : Fin k) : s.orderEmbOfFin h i = f i :=
  (congrFun (orderEmbOfFin_unique h hfs hf) i).symm

/-- Deleting the first vertex of the pair `{a, b}`, for `a < b`, leaves `{b}`. -/
theorem erase_orderEmbOfFin_pair_zero {s : Finset α} {a b : α} (hs : s = {a, b}) (hab : a < b)
    (h : s.card = 2) : s.erase (s.orderEmbOfFin h 0) = {b} := by
  subst hs
  rw [orderEmbOfFin_eq_of_strictMono h (f := ![a, b]) (by simp [Fin.forall_fin_two])
    (by simp [Fin.strictMono_iff_lt_succ, Fin.forall_fin_one, hab])]
  simp [hab.ne]

/-- Deleting the second vertex of the pair `{a, b}`, for `a < b`, leaves `{a}`. -/
theorem erase_orderEmbOfFin_pair_one {s : Finset α} {a b : α} (hs : s = {a, b}) (hab : a < b)
    (h : s.card = 2) : s.erase (s.orderEmbOfFin h 1) = {a} := by
  subst hs
  rw [orderEmbOfFin_eq_of_strictMono h (f := ![a, b]) (by simp [Fin.forall_fin_two])
    (by simp [Fin.strictMono_iff_lt_succ, Fin.forall_fin_one, hab])]
  simp [hab.ne', Finset.pair_comm a b]

/-- The increasing list of the vertices of the triple `{a, b, c}`, for `a < b < c`, is
`a, b, c`. -/
theorem orderEmbOfFin_triple {a b c : α} (hab : a < b) (hbc : b < c)
    (h : ({a, b, c} : Finset α).card = 3) (i : Fin 3) :
    ({a, b, c} : Finset α).orderEmbOfFin h i = ![a, b, c] i :=
  orderEmbOfFin_eq_of_strictMono h (by simp [Fin.forall_fin_succ])
    (by simp [Fin.strictMono_iff_lt_succ, Fin.forall_fin_succ, hab, hbc]) i

/-- Deleting the first vertex of the triple `{a, b, c}`, for `a < b < c`, leaves `{b, c}`. -/
theorem erase_orderEmbOfFin_triple_zero {s : Finset α} {a b c : α} (hs : s = {a, b, c})
    (hab : a < b) (hbc : b < c) (h : s.card = 3) : s.erase (s.orderEmbOfFin h 0) = {b, c} := by
  subst hs
  rw [orderEmbOfFin_triple hab hbc h]
  simp [hab.ne, (hab.trans hbc).ne]

/-- Deleting the second vertex of the triple `{a, b, c}`, for `a < b < c`, leaves `{a, c}`. -/
theorem erase_orderEmbOfFin_triple_one {s : Finset α} {a b c : α} (hs : s = {a, b, c})
    (hab : a < b) (hbc : b < c) (h : s.card = 3) : s.erase (s.orderEmbOfFin h 1) = {a, c} := by
  subst hs
  rw [orderEmbOfFin_triple hab hbc h]
  ext x
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero, mem_erase, mem_insert, mem_singleton]
  constructor
  · rintro ⟨hx, rfl | rfl | rfl⟩ <;> simp_all
  · rintro (rfl | rfl)
    · exact ⟨hab.ne, Or.inl rfl⟩
    · exact ⟨hbc.ne', Or.inr (Or.inr rfl)⟩

/-- Deleting the third vertex of the triple `{a, b, c}`, for `a < b < c`, leaves `{a, b}`. -/
theorem erase_orderEmbOfFin_triple_two {s : Finset α} {a b c : α} (hs : s = {a, b, c})
    (hab : a < b) (hbc : b < c) (h : s.card = 3) : s.erase (s.orderEmbOfFin h 2) = {a, b} := by
  subst hs
  rw [orderEmbOfFin_triple hab hbc h]
  ext x
  simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, mem_erase, mem_insert,
    mem_singleton]
  constructor
  · rintro ⟨hx, rfl | rfl | rfl⟩ <;> simp_all
  · rintro (rfl | rfl)
    · exact ⟨(hab.trans hbc).ne, Or.inl rfl⟩
    · exact ⟨hbc.ne, Or.inr (Or.inl rfl)⟩

end Finset

namespace Fin

/-- A double alternating sum `∑ j, ∑ i, (-1) ^ (j + i) • F j i` vanishes when its terms satisfy
`F j i = F (i + 1) j` for `j ≤ i`: the terms cancel in pairs.  This is the cancellation behind
`∂ ∘ ∂ = 0` for an alternating sum of faces. -/
theorem sum_sum_neg_one_pow_smul_eq_zero {A : Type*} [AddCommGroup A] {n : ℕ}
    (F : Fin (n + 2) → Fin (n + 1) → A)
    (hF : ∀ (j : Fin (n + 2)) (i : Fin (n + 1)) (h : (j : ℕ) ≤ i),
      F j i = F i.succ (j.castLT (lt_of_le_of_lt h i.is_lt))) :
    ∑ j : Fin (n + 2), ∑ i : Fin (n + 1), ((-1) ^ ((j : ℕ) + i) : ℤ) • F j i = 0 := by
  simp only [← Finset.sum_product']
  let P := Fin (n + 2) × Fin (n + 1)
  let T : Finset P := Finset.univ.filter fun p : P => (p.1 : ℕ) ≤ (p.2 : ℕ)
  rw [Finset.univ_product_univ, ← Finset.sum_add_sum_compl T, ← eq_neg_iff_add_eq_zero,
    ← Finset.sum_neg_distrib]
  let ψ : ∀ p : P, p ∈ T → P := fun p hp =>
    (p.2.succ, Fin.castLT p.1 (lt_of_le_of_lt (Finset.mem_filter.mp hp).right (Fin.is_lt p.2)))
  apply Finset.sum_bij ψ
  · intro p hp
    simp_rw [T, ψ, Finset.compl_filter, Finset.mem_filter_univ, Fin.val_succ,
      Fin.val_castLT] at hp ⊢
    omega
  · rintro ⟨j, i⟩ hp ⟨j', i'⟩ hp' h
    rw [Prod.mk_inj]
    exact ⟨by simpa [ψ, Fin.castSucc_castLT] using congr_arg Fin.castSucc (congr_arg Prod.snd h),
      by simpa [ψ] using congr_arg Prod.fst h⟩
  · rintro ⟨j', i'⟩ hp'
    simp_rw [T, Finset.compl_filter, Finset.mem_filter_univ, not_le] at hp'
    refine ⟨(Fin.castSucc i', j'.pred <| ?_), ?_, ?_⟩
    · rintro rfl
      exact absurd hp' (Nat.not_lt_zero _)
    · simpa [T] using Nat.le_sub_one_of_lt hp'
    · simp only [ψ, Fin.castLT_castSucc, Fin.succ_pred]
  · rintro ⟨j, i⟩ hp
    have hji : (j : ℕ) ≤ (i : ℕ) := by simpa [T] using hp
    dsimp only [ψ]
    rw [← neg_zsmul, hF j i hji]
    congr 1
    simp only [Fin.val_succ, Fin.val_castLT, pow_add, pow_one, mul_neg, mul_one]
    ring

end Fin
