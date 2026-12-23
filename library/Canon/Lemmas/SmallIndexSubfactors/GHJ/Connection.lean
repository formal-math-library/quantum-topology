import Canon.Lemmas.SmallIndexSubfactors.GHJ.Weights
import Canon.Lemmas.Subfactor.Connection.Basic
import Mathlib.Algebra.BigOperators.Field

/-!
# The connection of Goodman, de la Harpe and Jones from `A₁₁` to `E₆`

Its vertical edges are the sixteen edges of the intertwiner of the adjacency matrices of `A₁₁`
and `E₆` that sends the first vertex of the path to the end of a long arm of the tree. Its cells
are real: the square of each is one twelfth of an element of `ℤ[√3]`, and one is negative in
each of the five blocks with two edges. The axioms are checked in `ℤ[√3]`.

## Main definition

* `SmallIndexSubfactors.GHJ.connection`
-/

open Subfactor
open scoped ComplexConjugate

namespace SmallIndexSubfactors

namespace GHJ

/-- The upper ends of the vertical edges. -/
def upper : Fin 16 → Fin 11 :=
  ![0, 1, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 9, 10]

/-- The lower ends of the vertical edges. -/
def lower : Fin 16 → Fin 6 :=
  ![0, 1, 2, 3, 5, 2, 4, 1, 3, 0, 2, 1, 5, 2, 3, 4]

/-- Twelve times the squares of the cells that do not vanish. -/
def cellSqTable : List ((ℕ × ℕ) × (ℤ × ℤ)) :=
  [((0, 1), (12, 0)), ((1, 0), (12, 0)), ((1, 2), (12, 0)), ((2, 1), (12, 0)), ((2, 3), (12, 0)),
    ((2, 4), (12, 0)), ((3, 2), (0, 4)), ((3, 5), (12, -4)), ((3, 6), (12, 0)), ((4, 2), (12, -4)),
    ((4, 5), (0, 4)), ((5, 3), (48, -24)), ((5, 4), (12, 0)), ((5, 7), (12, 0)),
    ((5, 8), (-36, 24)), ((6, 3), (-36, 24)), ((6, 8), (48, -24)), ((7, 5), (3, 3)),
    ((7, 9), (12, 0)), ((7, 10), (9, -3)), ((8, 5), (9, -3)), ((8, 6), (12, 0)), ((8, 10), (3, 3)),
    ((9, 7), (48, -24)), ((9, 11), (-36, 24)), ((10, 7), (-36, 24)), ((10, 8), (12, 0)),
    ((10, 11), (48, -24)), ((10, 12), (12, 0)), ((11, 9), (12, 0)), ((11, 10), (12, -4)),
    ((11, 13), (0, 4)), ((12, 10), (0, 4)), ((12, 13), (12, -4)), ((13, 11), (12, 0)),
    ((13, 12), (12, 0)), ((13, 14), (12, 0)), ((14, 13), (12, 0)), ((14, 15), (12, 0)),
    ((15, 14), (12, 0))]

/-- Twelve times the square of a cell. -/
def cellSq (e e' : Fin 16) : ℤ × ℤ :=
  (cellSqTable.lookup (e.val, e'.val)).getD 0

/-- The signs of the cells. -/
def cellSign (e e' : Fin 16) : ℤ :=
  if (e.val, e'.val) ∈ [(2, 4), (3, 6), (4, 2), (5, 7), (6, 3), (7, 5), (9, 11), (11, 9), (11, 13),
    (13, 11)] then -1 else 1

/-- The cells. -/
noncomputable def cell (e e' : Fin 16) : ℝ :=
  (cellSign e e' : ℝ) * √(value (cellSq e e') / 12)

/-- The squares of the cells are not negative. -/
theorem value_cellSq_nonneg (e e' : Fin 16) : 0 ≤ value (cellSq e e') := by
  rcases (by decide +kernel : ∀ e e', cellSq e e' = 0 ∨ IsPosPair (cellSq e e')) e e' with h | h
  · rw [h, map_zero]
  · exact (value_pos h).le

/-- The square of a cell. -/
theorem cell_mul_self (e e' : Fin 16) : cell e e' * cell e e' = value (cellSq e e') / 12 := by
  have hs : (cellSign e e' : ℝ) * (cellSign e e' : ℝ) = 1 := by
    unfold cellSign
    split_ifs <;> norm_num
  rw [cell, mul_mul_mul_comm, hs, one_mul,
    Real.mul_self_sqrt (div_nonneg (value_cellSq_nonneg e e') (by norm_num))]

/-- A product of two cells. -/
theorem cell_mul_cell (e e' g g' : Fin 16) : cell e e' * cell g g' =
    ((cellSign e e' * cellSign g g' : ℤ) : ℝ) *
      √(value (mulPair (cellSq e e') (cellSq g g')) / 144) := by
  rw [cell, cell, mul_mul_mul_comm, ← Real.sqrt_mul (div_nonneg (value_cellSq_nonneg _ _)
    (by norm_num)), value_mulPair]
  push_cast
  congr 2
  ring

/-- A signed sum of square roots vanishes when the signs cancel over each non-zero radicand. -/
theorem sum_sign_mul_eq_zero {ι : Type*} [Fintype ι] (P : ι → ℤ × ℤ) (s : ι → ℤ)
    (F : ℤ × ℤ → ℝ) (hF : F 0 = 0)
    (h : ∀ i, P i = 0 ∨ ∑ j, (if P j = P i then s j else 0) = 0) :
    ∑ i, (s i : ℝ) * F (P i) = 0 := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (g := P) (t := Finset.univ.image P)
    fun i hi => Finset.mem_image_of_mem P hi]
  refine Finset.sum_eq_zero fun v hv => ?_
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hv
  rw [Finset.sum_congr rfl fun j hj => by rw [(Finset.mem_filter.1 hj).2], ← Finset.sum_mul]
  rcases h i with h | h
  · rw [h, hF, mul_zero]
  · rw [Finset.sum_filter]
    have := congrArg (fun z : ℤ => (z : ℝ)) h
    push_cast at this
    rw [this, zero_mul]

/-- Orthonormality of vectors of cells from the check in `ℤ[√3]`. -/
theorem sum_cell_mul_cell (p : Fin 16 → Bool) (f g : Fin 16 → Fin 16 × Fin 16) (diag : Bool)
    (hdiag : diag = true → f = g ∧ ∑ i, (if p i then cellSq (f i).1 (f i).2 else 0) = (12, 0))
    (hoff : diag = false → ∀ i, (if p i then mulPair (cellSq (f i).1 (f i).2)
        (cellSq (g i).1 (g i).2) else 0) = 0 ∨
      ∑ j, (if (if p j then mulPair (cellSq (f j).1 (f j).2) (cellSq (g j).1 (g j).2) else 0) =
        (if p i then mulPair (cellSq (f i).1 (f i).2) (cellSq (g i).1 (g i).2) else 0)
        then cellSign (f j).1 (f j).2 * cellSign (g j).1 (g j).2 else 0) = 0) :
    ∑ i, (if p i then cell (f i).1 (f i).2 * cell (g i).1 (g i).2 else 0) =
      if diag then 1 else 0 := by
  cases diag
  · rw [if_neg Bool.false_ne_true]
    refine Eq.trans ?_ (sum_sign_mul_eq_zero _ _ (fun v => √(value v / 144)) (by simp) (hoff rfl))
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hp : p i = true
    · simp only [if_pos hp, cell_mul_cell]
    · simp [if_neg hp]
  · obtain ⟨rfl, hsum⟩ := hdiag rfl
    have h := congrArg value hsum
    rw [map_sum, value_apply (12, 0)] at h
    push_cast at h
    rw [if_pos rfl, Finset.sum_congr rfl fun i _ => show
      (if p i then cell (f i).1 (f i).2 * cell (f i).1 (f i).2 else 0) =
        value (if p i then cellSq (f i).1 (f i).2 else 0) / 12 by
      by_cases hp : p i = true <;> simp [hp, cell_mul_self], ← Finset.sum_div, h]
    norm_num

/-- The check of the rows in `ℤ[√3]`. -/
theorem rows_check : ∀ e₁ e₂ : Fin 16, ∀ d : Fin 6, upper e₁ = upper e₂ →
    targetAdj (lower e₁) d = true → targetAdj (lower e₂) d = true →
    (e₁ = e₂ → ∑ i, (if lower i = d then cellSq e₁ i else 0) = (12, 0)) ∧
    (e₁ ≠ e₂ → ∀ i, (if lower i = d then mulPair (cellSq e₁ i) (cellSq e₂ i) else 0) = 0 ∨
      ∑ j, (if (if lower j = d then mulPair (cellSq e₁ j) (cellSq e₂ j) else 0) =
        (if lower i = d then mulPair (cellSq e₁ i) (cellSq e₂ i) else 0)
        then cellSign e₁ j * cellSign e₂ j else 0) = 0) := by
  decide +kernel

/-- The check of the columns in `ℤ[√3]`. -/
theorem cols_check : ∀ e₁ e₂ : Fin 16, ∀ a : Fin 11, lower e₁ = lower e₂ →
    sourceAdj a (upper e₁) = true → sourceAdj a (upper e₂) = true →
    (e₁ = e₂ → ∑ i, (if upper i = a then cellSq i e₁ else 0) = (12, 0)) ∧
    (e₁ ≠ e₂ → ∀ i, (if upper i = a then mulPair (cellSq i e₁) (cellSq i e₂) else 0) = 0 ∨
      ∑ j, (if (if upper j = a then mulPair (cellSq j e₁) (cellSq j e₂) else 0) =
        (if upper i = a then mulPair (cellSq i e₁) (cellSq i e₂) else 0)
        then cellSign j e₁ * cellSign j e₂ else 0) = 0) := by
  decide +kernel

/-- The cells read from the right, in `ℤ[√3]`. -/
theorem flip_check : ∀ e e' : Fin 16,
    cellSign e' e = cellSign e e' ∧ sourceStart (upper e) = targetStart (lower e) ∧
    mulPair (cellSq e' e) (mulPair (sourceWeight (upper e')) (targetWeight (lower e))) =
      mulPair (cellSq e e') (mulPair (sourceWeight (upper e)) (targetWeight (lower e'))) := by
  decide +kernel

/-- The cell read from the right. -/
theorem cell_flip (e e' : Fin 16) :
    cell e' e = √(source.μ (upper e) * target.μ (lower e') /
      (source.μ (upper e') * target.μ (lower e))) * cell e e' := by
  obtain ⟨hsgn, -, hsq⟩ := flip_check e e'
  have hs := fun x => (flip_check x x).2.1
  have hc := eigenvalue_pos.ne'
  have hD := dimension_pos.ne'
  have hpos : ∀ x : Fin 16,
      0 < value (sourceWeight (upper x)) ∧ 0 < value (targetWeight (lower x)) := fun x =>
    ⟨value_pos ((by decide : ∀ a, IsPosPair (sourceWeight a)) _),
      value_pos ((by decide : ∀ a, IsPosPair (targetWeight a)) _)⟩
  have hr : source.μ (upper e) * target.μ (lower e') / (source.μ (upper e') * target.μ (lower e)) =
      value (sourceWeight (upper e)) * value (targetWeight (lower e')) /
        (value (sourceWeight (upper e')) * value (targetWeight (lower e))) := by
    change weight sourceWeight sourceStart (upper e) *
        (dimension * weight targetWeight targetStart (lower e')) /
      (weight sourceWeight sourceStart (upper e') *
        (dimension * weight targetWeight targetStart (lower e))) = _
    simp only [weight, ← hs]
    have := (hpos e).1.ne'
    have := (hpos e).2.ne'
    have := (hpos e').1.ne'
    have := (hpos e').2.ne'
    cases sourceStart (upper e) <;> cases sourceStart (upper e') <;> simp <;> field_simp
  have h := congrArg value hsq
  simp only [value_mulPair] at h
  rw [hr, cell, cell, hsgn, mul_left_comm, ← Real.sqrt_mul (div_nonneg
    (mul_nonneg (hpos e).1.le (hpos e').2.le) (mul_nonneg (hpos e').1.le (hpos e).2.le))]
  congr 2
  have := (hpos e).1.ne'
  have := (hpos e).2.ne'
  have := (hpos e').1.ne'
  have := (hpos e').2.ne'
  field_simp
  linear_combination h

/-- The upper and lower ends lie in the classes of one kind, and cells vanish off the squares. -/
theorem ends_check : ∀ e e' : Fin 16,
    ¬ (sourceAdj (upper e) (upper e') = true ∧ targetAdj (lower e) (lower e') = true) →
      cellSq e e' = 0 := by
  decide +kernel

/-- The rows of the intertwiner. -/
theorem sum_targetWeight : ∀ a : Fin 11,
    ∑ e, (if upper e = a then targetWeight (lower e) else 0) = sourceWeight a := by
  decide +kernel

/-- The columns of the intertwiner. -/
theorem sum_sourceWeight : ∀ b : Fin 6,
    ∑ e, (if lower e = b then sourceWeight (upper e) else 0) =
      mulPair (3, 1) (targetWeight b) := by
  decide +kernel

/-- **The connection of Goodman, de la Harpe and Jones** from `A₁₁` to `E₆`. -/
@[reducible] noncomputable def connection : Connection source target where
  E := Fin 16
  s := upper
  t := lower
  start_iff e := by
    change sourceStart (upper e) = true ↔ targetStart (lower e) = true
    rw [(flip_check e e).2.1]
  W e e' := (cell e e' : ℂ)
  W_eq_zero e e' h := by
    rw [cell, ends_check e e' h, map_zero, zero_div, Real.sqrt_zero, mul_zero, Complex.ofReal_zero]
  unitary_left e₁ e₂ d hs h₁ h₂ := by
    have hc := rows_check e₁ e₂ d hs h₁ h₂
    have key := sum_cell_mul_cell (fun i => decide (lower i = d)) (fun i => (e₁, i))
      (fun i => (e₂, i)) (decide (e₁ = e₂))
      (fun hd => by
        obtain rfl := of_decide_eq_true hd
        exact ⟨rfl, by simpa using hc.1 rfl⟩)
      (fun hd => by simpa using hc.2 (of_decide_eq_false hd))
    simp only [decide_eq_true_eq] at key
    simp only [Complex.conj_ofReal, ← Complex.ofReal_mul]
    have := congrArg (fun x : ℝ => (x : ℂ)) key
    push_cast [apply_ite (fun x : ℝ => (x : ℂ))] at this ⊢
    exact this
  unitary_right e₁ e₂ a ht h₁ h₂ := by
    have hc := cols_check e₁ e₂ a ht h₁ h₂
    have key := sum_cell_mul_cell (fun i => decide (upper i = a)) (fun i => (i, e₁))
      (fun i => (i, e₂)) (decide (e₁ = e₂))
      (fun hd => by
        obtain rfl := of_decide_eq_true hd
        exact ⟨rfl, by simpa using hc.1 rfl⟩)
      (fun hd => by simpa using hc.2 (of_decide_eq_false hd))
    simp only [decide_eq_true_eq] at key
    simp only [Complex.conj_ofReal, ← Complex.ofReal_mul]
    have := congrArg (fun x : ℝ => (x : ℂ)) key
    push_cast [apply_ite (fun x : ℝ => (x : ℂ))] at this ⊢
    exact this
  flip e e' := by
    rw [Complex.conj_ofReal, ← Complex.ofReal_mul, cell_flip e e']
  dim := dimension
  dim_pos := dimension_pos
  sum_μ_t a := by
    change ∑ e, (if upper e = a then dimension * weight targetWeight targetStart (lower e) else 0) =
      dimension * weight sourceWeight sourceStart a
    have h1 : ∀ e, (if upper e = a then dimension * weight targetWeight targetStart (lower e)
        else 0) = dimension * (value (if upper e = a then targetWeight (lower e) else 0) *
          if sourceStart a then 1 else eigenvalue) := by
      intro e
      by_cases h : upper e = a
      · rw [if_pos h, if_pos h, weight, ← (flip_check e e).2.1, h]
      · rw [if_neg h, if_neg h, map_zero, zero_mul, mul_zero]
    rw [Finset.sum_congr rfl fun e _ => h1 e, ← Finset.mul_sum, ← Finset.sum_mul, ← map_sum,
      sum_targetWeight a, weight]
  sum_μ_s b := by
    change ∑ e, (if lower e = b then weight sourceWeight sourceStart (upper e) else 0) =
      dimension * (dimension * weight targetWeight targetStart b)
    have h1 : ∀ e, (if lower e = b then weight sourceWeight sourceStart (upper e) else 0) =
        value (if lower e = b then sourceWeight (upper e) else 0) *
          if targetStart b then 1 else eigenvalue := by
      intro e
      by_cases h : lower e = b
      · rw [if_pos h, if_pos h, weight, (flip_check e e).2.1, h]
      · rw [if_neg h, if_neg h, map_zero, zero_mul]
    rw [Finset.sum_congr rfl fun e _ => h1 e, ← Finset.sum_mul, ← map_sum, sum_sourceWeight b,
      value_mulPair, weight, ← mul_assoc dimension dimension, dimension,
      Real.mul_self_sqrt (value_pos (by decide)).le]
    ring
  β_eq := rfl

end GHJ

end SmallIndexSubfactors
