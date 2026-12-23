import Canon.Lemmas.Subfactor.StringAlgebra.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The graphs `A₁₁` and `E₆` with their weights in `ℤ[√3]`

The common eigenvalue of `A₁₁` and `E₆` is `c = √(2 + √3)`. Both eigenvectors are an element of
`ℤ[√3]` at a vertex of one class and `c` times such an element at one of the other. A pair
`(a, b)` of integers stands for `a + b √3`; the weights of `E₆` are multiplied by the dimension
`√(3 + √3)` of the connection of Goodman, de la Harpe and Jones from `A₁₁` to `E₆`.

## Main definitions

* `SmallIndexSubfactors.GHJ.value`: the real number of a pair.
* `SmallIndexSubfactors.GHJ.source`, `SmallIndexSubfactors.GHJ.target`: the two string graphs.
-/

open Subfactor

namespace SmallIndexSubfactors

namespace GHJ

/-- The product in `ℤ[√3]` on pairs. -/
def mulPair (p q : ℤ × ℤ) : ℤ × ℤ :=
  (p.1 * q.1 + 3 * (p.2 * q.2), p.1 * q.2 + p.2 * q.1)

/-- The number `a + b √3` of a pair `(a, b)`. -/
noncomputable def value : ℤ × ℤ →+ ℝ where
  toFun p := (p.1 : ℝ) + (p.2 : ℝ) * √3
  map_zero' := by simp
  map_add' p q := by
    simp only [Prod.fst_add, Prod.snd_add, Int.cast_add]
    ring

/-- The value of a pair. -/
theorem value_apply (p : ℤ × ℤ) : value p = (p.1 : ℝ) + (p.2 : ℝ) * √3 :=
  rfl

/-- The value of a product. -/
theorem value_mulPair (p q : ℤ × ℤ) : value (mulPair p q) = value p * value q := by
  simp only [value_apply, mulPair]
  push_cast
  linear_combination (-(p.2 : ℝ) * (q.2 : ℝ)) * Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)

/-- The decidable test of positivity of `a + b √3`. -/
def IsPosPair (p : ℤ × ℤ) : Prop :=
  (0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p ≠ 0) ∨ (0 ≤ p.1 ∧ 3 * p.2 ^ 2 < p.1 ^ 2) ∨
    (0 ≤ p.2 ∧ p.1 ^ 2 < 3 * p.2 ^ 2)

instance (p : ℤ × ℤ) : Decidable (IsPosPair p) :=
  inferInstanceAs (Decidable (_ ∨ _ ∨ _))

/-- A pair passing the test has a positive value. -/
theorem value_pos {p : ℤ × ℤ} (h : IsPosPair p) : 0 < value p := by
  have h3 : 0 < √3 := Real.sqrt_pos.2 (by norm_num)
  have hs : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [value_apply]
  rcases h with ⟨ha, hb, hne⟩ | ⟨ha, hlt⟩ | ⟨hb, hlt⟩
  · have ha' : (0 : ℝ) ≤ p.1 := by exact_mod_cast ha
    have hb' : (0 : ℝ) ≤ p.2 := by exact_mod_cast hb
    rcases ha.lt_or_eq with ha₀ | ha₀
    · have : (0 : ℝ) < p.1 := by exact_mod_cast ha₀
      positivity
    · have : p.2 ≠ 0 := fun hb₀ => hne (Prod.ext ha₀.symm hb₀)
      have : (0 : ℝ) < p.2 := by exact_mod_cast lt_of_le_of_ne hb this.symm
      positivity
  · have ha' : (0 : ℝ) ≤ p.1 := by exact_mod_cast ha
    have hlt' : 3 * (p.2 : ℝ) ^ 2 < (p.1 : ℝ) ^ 2 := by exact_mod_cast hlt
    nlinarith
  · have hb' : (0 : ℝ) ≤ p.2 := by exact_mod_cast hb
    have hlt' : (p.1 : ℝ) ^ 2 < 3 * (p.2 : ℝ) ^ 2 := by exact_mod_cast hlt
    have habs : |(p.1 : ℝ)| < (p.2 : ℝ) * √3 :=
      abs_lt_of_sq_lt_sq (by rw [mul_pow, hs]; linarith) (mul_nonneg hb' h3.le)
    linarith [neg_abs_le (p.1 : ℝ)]

/-- The common eigenvalue `√(2 + √3)`. -/
noncomputable def eigenvalue : ℝ :=
  √(value (2, 1))

/-- The eigenvalue is positive. -/
theorem eigenvalue_pos : 0 < eigenvalue :=
  Real.sqrt_pos.2 (value_pos (by decide))

/-- The square of the eigenvalue. -/
theorem sq_eigenvalue : eigenvalue ^ 2 = value (2, 1) :=
  Real.sq_sqrt (value_pos (by decide)).le

/-- The eigenvalue is greater than one and smaller than two. -/
theorem eigenvalue_bounds : 1 < eigenvalue ∧ eigenvalue < 2 := by
  have h := sq_eigenvalue
  have h0 := eigenvalue_pos
  have hs : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3 : 0 ≤ √3 := Real.sqrt_nonneg 3
  rw [value_apply] at h
  push_cast at h
  have h3' : √3 < 2 := by nlinarith
  constructor <;> nlinarith

/-- A weight given by a pair, times the eigenvalue off the initial class. -/
noncomputable def weight {n : ℕ} (w : Fin n → ℤ × ℤ) (start : Fin n → Bool) (i : Fin n) : ℝ :=
  value (w i) * if start i then 1 else eigenvalue

/-- Such weights are positive when the pairs pass the test. -/
theorem weight_pos {n : ℕ} {w : Fin n → ℤ × ℤ} (start : Fin n → Bool)
    (hw : ∀ i, IsPosPair (w i)) (i : Fin n) : 0 < weight w start i :=
  mul_pos (value_pos (hw i)) (by split_ifs <;> first | exact one_pos | exact eigenvalue_pos)

/-- The eigenvector equation from the equations in `ℤ[√3]`. -/
theorem sum_weight {n : ℕ} {adj : Fin n → Fin n → Bool} {w : Fin n → ℤ × ℤ} {start : Fin n → Bool}
    (hstart : ∀ a b, adj a b = true → start a = !start b)
    (hw : ∀ a, ∑ b, (if adj a b then w b else 0) = if start a then w a else mulPair (2, 1) (w a))
    (a : Fin n) :
    ∑ b, (if adj a b = true then weight w start b else 0) = eigenvalue * weight w start a := by
  have h1 : ∀ b, (if adj a b = true then weight w start b else 0) =
      value (if adj a b then w b else 0) * if start a then eigenvalue else 1 := by
    intro b
    by_cases h : adj a b = true
    · rw [if_pos h, if_pos h, weight, hstart a b h]
      cases start b <;> simp
    · rw [if_neg h, if_neg h, map_zero, zero_mul]
  rw [Finset.sum_congr rfl fun b _ => h1 b, ← Finset.sum_mul, ← map_sum, hw a, weight]
  cases start a
  · simp [value_mulPair, ← sq_eigenvalue]
    ring
  · simp [mul_comm]

/-- The bipartition of the path. -/
def sourceStart (i : Fin 11) : Bool :=
  i.val % 2 == 0

/-- Adjacency on the path with eleven vertices. -/
def sourceAdj (a b : Fin 11) : Bool :=
  a.val + 1 == b.val || b.val + 1 == a.val

/-- The eigenvector of the path: the quantum numbers, divided by `√(2 + √3)` at odd vertices. -/
def sourceWeight : Fin 11 → ℤ × ℤ :=
  ![(1, 0), (1, 0), (1, 1), (0, 1), (2, 1), (2, 0), (2, 1), (0, 1), (1, 1), (1, 0), (1, 0)]

/-- The bipartition of `E₆`. -/
def targetStart : Fin 6 → Bool :=
  ![true, false, true, false, true, false]

/-- Adjacency in `E₆`: the path `0 - 1 - 2 - 3 - 4` and the vertex `5` joined to `2`. -/
def targetAdj (a b : Fin 6) : Bool :=
  decide ((a.val, b.val) ∈ [(0, 1), (1, 0), (1, 2), (2, 1), (2, 3), (3, 2), (3, 4), (4, 3), (2, 5),
    (5, 2)])

/-- The eigenvector of `E₆`, before scaling. -/
def targetWeight : Fin 6 → ℤ × ℤ :=
  ![(1, 0), (1, 0), (1, 1), (1, 0), (1, 0), (-1, 1)]

/-- The dimension `√(3 + √3)` of the connection from `A₁₁` to `E₆`. -/
noncomputable def dimension : ℝ :=
  √(value (3, 1))

/-- The dimension is positive. -/
theorem dimension_pos : 0 < dimension :=
  Real.sqrt_pos.2 (value_pos (by decide))

/-- The path `A₁₁` as a string graph. -/
@[reducible] noncomputable def source : StringGraph where
  V := Fin 11
  adj a b := sourceAdj a b = true
  adj_symm {a b} h := by revert a b; decide
  start a := sourceStart a = true
  start_iff_not {a b} h := by revert a b; decide
  μ := weight sourceWeight sourceStart
  μ_pos := weight_pos sourceStart (by decide)
  β := eigenvalue
  β_pos := eigenvalue_pos
  sum_μ := sum_weight (by decide) (by decide)

/-- The tree `E₆` as a string graph, its weights scaled by the dimension. -/
@[reducible] noncomputable def target : StringGraph where
  V := Fin 6
  adj a b := targetAdj a b = true
  adj_symm {a b} h := by revert a b; decide
  start a := targetStart a = true
  start_iff_not {a b} h := by revert a b; decide
  μ a := dimension * weight targetWeight targetStart a
  μ_pos a := mul_pos dimension_pos (weight_pos targetStart (by decide) a)
  β := eigenvalue
  β_pos := eigenvalue_pos
  sum_μ a := by
    rw [← mul_left_comm dimension,
      ← sum_weight (adj := targetAdj) (w := targetWeight) (start := targetStart) (by decide)
      (by decide) a, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by split_ifs <;> simp

/-- The path is connected. -/
theorem isConnected_source : source.IsConnected := by
  have h0 : ∀ n, ∀ hn : n < 11, Relation.ReflTransGen source.adj (0 : Fin 11) ⟨n, hn⟩ := by
    intro n
    induction n with
    | zero => exact fun _ => Relation.ReflTransGen.refl
    | succ n ih =>
      intro hn
      refine (ih (by omega)).tail (show sourceAdj ⟨n, by omega⟩ ⟨n + 1, hn⟩ = true from ?_)
      simp [sourceAdj]
  have hsymm : ∀ {a b}, Relation.ReflTransGen source.adj a b →
      Relation.ReflTransGen source.adj b a := fun h => by
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih => exact ih.head (source.adj_symm hbc)
  exact fun a b => (hsymm (h0 a.val a.isLt)).trans (h0 b.val b.isLt)

instance : Nonempty {v // source.start v} :=
  ⟨⟨(0 : Fin 11), by decide⟩⟩

end GHJ

end SmallIndexSubfactors
