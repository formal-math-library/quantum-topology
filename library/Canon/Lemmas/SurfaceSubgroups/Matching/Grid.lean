import Canon.Lemmas.SurfaceSubgroups.Matching.Coupling
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Matching two equidistributed weights on a grid

Two weights on an `n × m` grid with equal totals, each cell carrying a weight within a factor
`1 ± η` of one value, are joined by a nonnegative flow that moves weight by less than `1 + 12ηn`
rows and `1 + 12ηm` columns. It is the product of monotone couplings of the rows and, in each
row, of the columns. This is the combinatorial step in matching the feet of good pants on the two
sides of a closed geodesic.

## Main results

* `SurfaceSubgroups.Matching.exists_flow_near`: the flow on the grid.
-/

open Finset

namespace SurfaceSubgroups.Matching

/-- An entry of a row lies between fixed multiples of the row total. -/
theorem div_row_bounds {c η m a A : ℝ} (hc : 0 < c) (hη : 0 ≤ η) (hη' : η < 1) (hm : 0 < m)
    (ha : c * (1 - η) ≤ a ∧ a ≤ c * (1 + η))
    (hA : c * m * (1 - η) ≤ A ∧ A ≤ c * m * (1 + η)) :
    (1 - η) / ((1 + η) * m) ≤ a / A ∧ a / A ≤ (1 + η) / ((1 - η) * m) := by
  have hη₁ : 0 < 1 - η := by linarith
  have hA0 : 0 < A := lt_of_lt_of_le (by positivity) hA.1
  constructor
  · rw [div_le_div_iff₀ (by positivity) hA0]
    calc (1 - η) * A ≤ (1 - η) * (c * m * (1 + η)) := mul_le_mul_of_nonneg_left hA.2 hη₁.le
      _ = c * (1 - η) * ((1 + η) * m) := by ring
      _ ≤ a * ((1 + η) * m) := mul_le_mul_of_nonneg_right ha.1 (by positivity)
  · rw [div_le_div_iff₀ hA0 (by positivity)]
    calc a * ((1 - η) * m) ≤ c * (1 + η) * ((1 - η) * m) :=
          mul_le_mul_of_nonneg_right ha.2 (by positivity)
      _ = (1 + η) * (c * m * (1 - η)) := by ring
      _ ≤ (1 + η) * A := mul_le_mul_of_nonneg_left hA.1 (by positivity)

/-- A row total times those multiples is within a factor `1 ± 6η` of one cell. -/
theorem row_mul_bounds {c η m B : ℝ} (hc : 0 < c) (hη : 0 ≤ η) (hη' : η ≤ 1 / 3) (hm : 0 < m)
    (hB : c * m * (1 - η) ≤ B ∧ B ≤ c * m * (1 + η)) :
    c * (1 - 6 * η) ≤ B * ((1 - η) / ((1 + η) * m)) ∧
      B * ((1 + η) / ((1 - η) * m)) ≤ c * (1 + 6 * η) := by
  have hη₁ : 0 < 1 - η := by linarith
  have h₁ : (1 - 6 * η) * (1 + η) ≤ (1 - η) * (1 - η) := by nlinarith
  have h₂ : (1 + η) * (1 + η) ≤ (1 + 6 * η) * (1 - η) := by nlinarith
  constructor
  · rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
    calc c * (1 - 6 * η) * ((1 + η) * m) = c * m * ((1 - 6 * η) * (1 + η)) := by ring
      _ ≤ c * m * ((1 - η) * (1 - η)) := mul_le_mul_of_nonneg_left h₁ (by positivity)
      _ = c * m * (1 - η) * (1 - η) := by ring
      _ ≤ B * (1 - η) := mul_le_mul_of_nonneg_right hB.1 hη₁.le
  · rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    calc B * (1 + η) ≤ c * m * (1 + η) * (1 + η) :=
          mul_le_mul_of_nonneg_right hB.2 (by positivity)
      _ = c * m * ((1 + η) * (1 + η)) := by ring
      _ ≤ c * m * ((1 + 6 * η) * (1 - η)) := mul_le_mul_of_nonneg_left h₂ (by positivity)
      _ = c * (1 + 6 * η) * ((1 - η) * m) := by ring

/-- Two weights on a grid, equidistributed within a factor `1 ± η` and with equal totals, are
joined by a flow that moves weight by less than `1 + 12ηn` rows and `1 + 12ηm` columns. -/
theorem exists_flow_near {n m : ℕ} (a b : Fin n → Fin m → ℝ) {c η : ℝ} (hc : 0 < c) (hη : 0 ≤ η)
    (hη' : η ≤ 1 / 3) (htot : ∑ i, ∑ j, a i j = ∑ i, ∑ j, b i j)
    (hf : ∀ i j, c * (1 - η) ≤ a i j ∧ a i j ≤ c * (1 + η))
    (hg : ∀ i j, c * (1 - η) ≤ b i j ∧ b i j ≤ c * (1 + η)) :
    ∃ w : Fin n × Fin m → Fin n × Fin m → ℝ, (∀ x y, 0 ≤ w x y) ∧
      (∀ x, ∑ y, w x y = a x.1 x.2) ∧ (∀ y, ∑ x, w x y = b y.1 y.2) ∧
      ∀ x y, w x y ≠ 0 →
        |(x.1 : ℝ) - y.1| < 1 + 12 * η * n ∧ |(x.2 : ℝ) - y.2| < 1 + 12 * η * m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact ⟨fun _ _ => 0, fun _ _ => le_rfl, fun x => x.2.elim0, fun y => y.2.elim0,
      fun x => x.2.elim0⟩
  have ha0 : ∀ i j, 0 ≤ a i j := fun i j => le_trans (by nlinarith) (hf i j).1
  have hb0 : ∀ i j, 0 ≤ b i j := fun i j => le_trans (by nlinarith) (hg i j).1
  let A : Fin n → ℝ := fun i => ∑ j, a i j
  let B : Fin n → ℝ := fun i => ∑ j, b i j
  have hsum : ∀ {v : Fin m → ℝ}, (∀ j, c * (1 - η) ≤ v j ∧ v j ≤ c * (1 + η)) →
      c * m * (1 - η) ≤ ∑ j, v j ∧ ∑ j, v j ≤ c * m * (1 + η) := fun {v} hv => by
    have h₁ := card_nsmul_le_sum univ v _ fun j _ => (hv j).1
    have h₂ := sum_le_card_nsmul univ v _ fun j _ => (hv j).2
    simp only [card_univ, Fintype.card_fin, nsmul_eq_mul] at h₁ h₂
    constructor <;> linarith
  have hA : ∀ i, c * m * (1 - η) ≤ A i ∧ A i ≤ c * m * (1 + η) := fun i => hsum fun j => hf i j
  have hB : ∀ i, c * m * (1 - η) ≤ B i ∧ B i ≤ c * m * (1 + η) := fun i => hsum fun j => hg i j
  have hcm : 0 < c * m := by positivity
  have hApos : ∀ i, 0 < A i := fun i => lt_of_lt_of_le (by nlinarith) (hA i).1
  have hBpos : ∀ i, 0 < B i := fun i => lt_of_lt_of_le (by nlinarith) (hB i).1
  let q := coupling A B
  have hqA : ∀ i, ∑ k, q i k = A i :=
    sum_coupling (fun i => (hApos i).le) (fun i => (hBpos i).le) htot
  have hqB : ∀ k, ∑ i, q i k = B k := fun k => by
    simp only [q, coupling_comm A B]
    exact sum_coupling (fun i => (hBpos i).le) (fun i => (hApos i).le) htot.symm k
  -- the columns reaching row `k` after moving rows
  let p : Fin n → Fin m → ℝ := fun k j => ∑ i, q i k * a i j / A i
  have hp : ∀ k j, c * (1 - 6 * η) ≤ p k j ∧ p k j ≤ c * (1 + 6 * η) := by
    intro k j
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    have hterm := fun i => div_row_bounds hc hη (by linarith : η < 1) hm' (hf i j) (hA i)
    have hlo : B k * ((1 - η) / ((1 + η) * m)) ≤ p k j := by
      rw [← hqB k, sum_mul]
      exact sum_le_sum fun i _ => by
        rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left (hterm i).1 (coupling_nonneg _ _ _ _)
    have hhi : p k j ≤ B k * ((1 + η) / ((1 - η) * m)) := by
      rw [← hqB k, sum_mul]
      exact sum_le_sum fun i _ => by
        rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left (hterm i).2 (coupling_nonneg _ _ _ _)
    exact ⟨(row_mul_bounds hc hη hη' hm' (hB k)).1.trans hlo,
      hhi.trans (row_mul_bounds hc hη hη' hm' (hB k)).2⟩
  have hptot : ∀ k, ∑ j, p k j = ∑ j, b k j := fun k => by
    show ∑ j, ∑ i, q i k * a i j / A i = B k
    rw [sum_comm, ← hqB k]
    refine sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_div, ← mul_sum, mul_div_assoc, div_self (hApos i).ne', mul_one]
  have hp0 : ∀ k j, 0 ≤ p k j := fun k j => sum_nonneg fun i _ =>
    div_nonneg (mul_nonneg (coupling_nonneg _ _ _ _) (ha0 _ _)) (hApos i).le
  let s : Fin n → Fin m → Fin m → ℝ := fun k => coupling (p k) (b k)
  have hs₁ : ∀ k j, ∑ l, s k j l = p k j := fun k =>
    sum_coupling (hp0 k) (fun _ => hb0 _ _) (hptot k)
  have hs₂ : ∀ k l, ∑ j, s k j l = b k l := fun k l => by
    simp only [s, coupling_comm (p k) (b k)]
    exact sum_coupling (fun _ => hb0 _ _) (hp0 k) (hptot k).symm l
  let w : Fin n × Fin m → Fin n × Fin m → ℝ := fun x y =>
    q x.1 y.1 * a x.1 x.2 / A x.1 * (s y.1 x.2 y.2 / p y.1 x.2)
  have hw : ∀ x y, 0 ≤ w x y := fun x y =>
    mul_nonneg (div_nonneg (mul_nonneg (coupling_nonneg _ _ _ _) (ha0 _ _))
      (hApos _).le) (div_nonneg (coupling_nonneg _ _ _ _) (hp0 _ _))
  refine ⟨w, hw, fun x => ?_, fun y => ?_, fun x y h => ?_⟩
  · show ∑ y, w x y = a x.1 x.2
    rw [Fintype.sum_prod_type]
    have : ∀ k, ∑ l, w x (k, l) = q x.1 k * a x.1 x.2 / A x.1 := fun k => by
      simp only [w, ← mul_sum, ← Finset.sum_div, hs₁]
      rcases eq_or_ne (p k x.2) 0 with h0 | h0
      · have hle : q x.1 k * a x.1 x.2 / A x.1 ≤ p k x.2 :=
          single_le_sum (f := fun i => q i k * a i x.2 / A i) (fun i _ =>
            div_nonneg (mul_nonneg (coupling_nonneg _ _ _ _) (ha0 _ _)) (hApos i).le)
            (mem_univ x.1)
        rw [h0] at hle ⊢
        rw [le_antisymm hle (div_nonneg (mul_nonneg (coupling_nonneg _ _ _ _)
          (ha0 _ _)) (hApos _).le), zero_mul]
      · rw [div_self h0, mul_one]
    rw [sum_congr rfl fun k _ => this k, ← Finset.sum_div, ← sum_mul, hqA, mul_comm,
      mul_div_assoc, div_self (hApos _).ne', mul_one]
  · show ∑ x, w x y = b y.1 y.2
    rw [Fintype.sum_prod_type, sum_comm, ← hs₂ y.1 y.2]
    refine sum_congr rfl fun j _ => ?_
    show ∑ i, q i y.1 * a i j / A i * (s y.1 j y.2 / p y.1 j) = s y.1 j y.2
    rw [← sum_mul]
    rcases eq_or_ne (p y.1 j) 0 with h0 | h0
    · have hle : s y.1 j y.2 ≤ p y.1 j := hs₁ y.1 j ▸
        single_le_sum (f := fun l => s y.1 j l) (fun l _ => coupling_nonneg _ _ _ _) (mem_univ y.2)
      rw [h0] at hle ⊢
      simp [le_antisymm hle (coupling_nonneg _ _ _ _)]
    · exact mul_div_cancel₀ _ h0
  · simp only [w, ne_eq, mul_eq_zero, div_eq_zero_iff, not_or] at h
    obtain ⟨⟨⟨hq, -⟩, -⟩, hs, -⟩ := h
    refine ⟨?_, ?_⟩
    · have := abs_sub_lt_of_coupling_ne_zero hcm hη hA hB hq
      nlinarith [mul_nonneg hη (Nat.cast_nonneg (α := ℝ) n)]
    · have := abs_sub_lt_of_coupling_ne_zero hc (by positivity : (0 : ℝ) ≤ 6 * η) (hp _)
        (fun l => ?_) hs
      · linarith
      have hb : c * (1 - η) ≤ b y.1 l ∧ b y.1 l ≤ c * (1 + η) := hg _ l
      constructor <;> nlinarith [mul_nonneg hη hc.le]

end SurfaceSubgroups.Matching
