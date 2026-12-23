/-
Density of the products of the powers of two independent real numbers.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Algebra.Order.Archimedean

/-!
# Density of products of powers

When `ρ < 1 < β` are positive and no `β ^ p ρ ^ q`, `p, q ≥ 1`, is `1`, the numbers
`a β ^ (i + 1) ρ ^ n` with natural exponents are dense in `[0, ∞)`.

## Main results

* `WRT.SO3Star.Ici_zero_subset_closure`
-/

noncomputable section

open Set

namespace WRT.SO3Star

/-- Sums `(i + 1) L + n ℓ` with natural coefficients come near every real number when `ℓ < 0 < L`
are independent. -/
theorem exists_abs_sub_lt {L ℓ : ℝ} (hL : 0 < L) (hℓ : ℓ < 0)
    (h : ∀ p q : ℕ, 0 < p → 0 < q → (p : ℝ) * L + q * ℓ ≠ 0) (x : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ i n : ℕ, |((i + 1 : ℕ) : ℝ) * L + n * ℓ - x| < ε := by
  set S := AddSubgroup.closure ({L, ℓ} : Set ℝ)
  rcases AddSubgroup.dense_or_cyclic S with hd | ⟨a, ha⟩
  · obtain ⟨δ, hδS, hδ0, hδ⟩ :=
      hd.exists_between (show (0 : ℝ) < min ε (min L (-ℓ)) from lt_min hε (lt_min hL (by linarith)))
    obtain ⟨hδε, hδ'⟩ := lt_min_iff.1 hδ
    obtain ⟨hδL, hδℓ⟩ := lt_min_iff.1 hδ'
    obtain ⟨p, q, rfl⟩ := AddSubgroup.mem_closure_pair.1 (show δ ∈ S from hδS)
    simp only [zsmul_eq_mul] at hδ0 hδε hδL hδℓ
    -- the two coefficients have one sign
    have hsign : (0 < p ∧ 0 < q) ∨ (p < 0 ∧ q < 0) := by
      by_contra hne
      have hc : (p ≤ 0 ∧ 0 ≤ q) ∨ (0 ≤ p ∧ q ≤ 0) := by omega
      rcases hc with ⟨hp, hq⟩ | ⟨hp, hq⟩
      · have hp' : (p : ℝ) ≤ 0 := Int.cast_nonpos.2 hp
        have hq' : (0 : ℝ) ≤ q := Int.cast_nonneg hq
        nlinarith
      · have hp' : (0 : ℝ) ≤ p := Int.cast_nonneg hp
        have hq' : (q : ℝ) ≤ 0 := Int.cast_nonpos.2 hq
        rcases hp.eq_or_lt with h0 | h0
        · rcases hq.eq_or_lt with h1 | h1
          · simp [← h0, h1] at hδ0
          · have h1' : (q : ℝ) ≤ -1 := by exact_mod_cast (by omega : q ≤ -1)
            nlinarith
        · have h0' : (1 : ℝ) ≤ p := by exact_mod_cast (by omega : 1 ≤ p)
          nlinarith
    rcases hsign with ⟨hp, hq⟩ | ⟨hp, hq⟩
    · lift p to ℕ using hp.le
      lift q to ℕ using hq.le
      push_cast at hδ0 hδε
      obtain ⟨n, hn⟩ := exists_nat_ge ((L - x) / -ℓ)
      rw [div_le_iff₀ (by linarith)] at hn
      set δ := (p : ℝ) * L + q * ℓ
      set j := ⌊(x - (L + n * ℓ)) / δ⌋₊
      have h0 : 0 ≤ (x - (L + n * ℓ)) / δ := div_nonneg (by linarith) hδ0.le
      have hj := Nat.floor_le h0
      have hj' := Nat.lt_floor_add_one ((x - (L + n * ℓ)) / δ)
      rw [le_div_iff₀ hδ0] at hj
      rw [div_lt_iff₀ hδ0] at hj'
      refine ⟨j * p, n + j * q, abs_lt.2 ?_⟩
      push_cast
      constructor <;> nlinarith
    · obtain ⟨P, rfl⟩ : ∃ P : ℕ, p = -(P : ℤ) := ⟨p.natAbs, by omega⟩
      obtain ⟨Q, rfl⟩ : ∃ Q : ℕ, q = -(Q : ℤ) := ⟨q.natAbs, by omega⟩
      push_cast at hδ0 hδε
      obtain ⟨i, hi⟩ := exists_nat_ge (x / L)
      rw [div_le_iff₀ hL] at hi
      set δ := -((P : ℝ) * L + Q * ℓ) with hδdef
      have hδp : 0 < δ := by linarith
      set j := ⌊(((i + 1 : ℕ) : ℝ) * L - x) / δ⌋₊
      have h0 : 0 ≤ (((i + 1 : ℕ) : ℝ) * L - x) / δ := div_nonneg (by push_cast; linarith) hδp.le
      have hj : (j : ℝ) * δ ≤ ((i + 1 : ℕ) : ℝ) * L - x := (le_div_iff₀ hδp).1 (Nat.floor_le h0)
      have hj' : ((i + 1 : ℕ) : ℝ) * L - x < ((j : ℝ) + 1) * δ :=
        (div_lt_iff₀ hδp).1 (Nat.lt_floor_add_one _)
      refine ⟨i + j * P, j * Q, abs_lt.2 ?_⟩
      have e : (j : ℝ) * δ = -(j * P * L + j * Q * ℓ) := by rw [hδdef]; ring
      have e' : ((j : ℝ) + 1) * δ = (j : ℝ) * δ + δ := by ring
      push_cast at hj hj' ⊢
      constructor <;> linarith
  · exfalso
    obtain ⟨z₁, hz₁⟩ := AddSubgroup.mem_closure_singleton.1
      (ha ▸ AddSubgroup.subset_closure (mem_insert L {ℓ}) : L ∈ AddSubgroup.closure {a})
    obtain ⟨z₂, hz₂⟩ := AddSubgroup.mem_closure_singleton.1
      (ha ▸ AddSubgroup.subset_closure (mem_insert_of_mem L rfl) : ℓ ∈ AddSubgroup.closure {a})
    rw [zsmul_eq_mul] at hz₁ hz₂
    have hneg : (z₁ : ℝ) * z₂ < 0 := by
      have : (z₁ : ℝ) * z₂ * a ^ 2 < 0 := by
        calc (z₁ : ℝ) * z₂ * a ^ 2 = L * ℓ := by rw [← hz₁, ← hz₂]; ring
          _ < 0 := mul_neg_of_pos_of_neg hL hℓ
      nlinarith [sq_nonneg a]
    have hne : z₁ ≠ 0 ∧ z₂ ≠ 0 := ⟨fun e => by simp [e] at hneg, fun e => by simp [e] at hneg⟩
    refine h z₂.natAbs z₁.natAbs (Int.natAbs_pos.2 hne.2) (Int.natAbs_pos.2 hne.1) ?_
    rw [← hz₁, ← hz₂, Nat.cast_natAbs, Nat.cast_natAbs, Int.cast_abs, Int.cast_abs]
    rcases mul_neg_iff.1 hneg with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [abs_of_neg h2, abs_of_pos h1]; ring
    · rw [abs_of_pos h2, abs_of_neg h1]; ring

/-- **Density.** -/
theorem Ici_zero_subset_closure {a β ρ : ℝ} (ha : 0 < a) (hβ : 1 < β) (hρ0 : 0 < ρ)
    (hρ : ρ < 1) (h : ∀ p q : ℕ, 0 < p → 0 < q → β ^ p * ρ ^ q ≠ 1) :
    Ici 0 ⊆ closure {x : ℝ | ∃ i n : ℕ, x = a * β ^ (i + 1) * ρ ^ n} := by
  have hβ0 : 0 < β := one_pos.trans hβ
  rw [← closure_Ioi]
  refine closure_minimal (fun y (hy : 0 < y) => ?_) isClosed_closure
  have hd : DenseRange fun m : ℕ × ℕ =>
      ((m.1 + 1 : ℕ) : ℝ) * Real.log β + m.2 * Real.log ρ := by
    refine Metric.denseRange_iff.2 fun x ε hε => ?_
    have hind : ∀ p q : ℕ, 0 < p → 0 < q → (p : ℝ) * Real.log β + q * Real.log ρ ≠ 0 :=
      fun p q hp hq e => h p q hp hq <| Real.eq_one_of_pos_of_log_eq_zero (by positivity) <| by
        rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, e]
    obtain ⟨i, n, hin⟩ := exists_abs_sub_lt (Real.log_pos hβ) (Real.log_neg hρ0 hρ) hind x hε
    exact ⟨(i, n), by rwa [Real.dist_eq, abs_sub_comm]⟩
  have hy' := map_mem_closure (f := fun t => a * Real.exp t) (by fun_prop)
    (hd (Real.log (y / a))) (t := {x : ℝ | ∃ i n : ℕ, x = a * β ^ (i + 1) * ρ ^ n}) (by
      rintro _ ⟨⟨i, n⟩, rfl⟩
      exact ⟨i, n, by dsimp only; rw [Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul,
        Real.exp_log hβ0, Real.exp_log hρ0, mul_assoc]⟩)
  rwa [Real.exp_log (by positivity), mul_div_cancel₀ _ ha.ne'] at hy'

end WRT.SO3Star
