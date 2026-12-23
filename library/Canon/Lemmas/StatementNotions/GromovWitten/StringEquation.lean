/-
The string equation at a vertex of torus localisation.
-/
import Canon.Lemmas.AlgebraicGeometry.GromovWitten.Localization.LowGenus
import Canon.Lemmas.FurtherTheory.TorusKnotBrane.VertexInsertions

/-!
# The string equation at a vertex

A marked point without a cotangent line class on a vertex of a localisation graph multiplies the
vertex by the sum of the inverses of its flag parameters, and adds the terms where the exponent at
another marked point is lowered by one.  The vertices that are points are no exception.

## Main results

* `StatementNotions.GromovWitten.markedVertexContribution_zero_cons`: the string equation.
-/

noncomputable section

open Finset GromovWitten FurtherTheory.TorusKnotBrane

namespace StatementNotions.GromovWitten

variable {K : Type*} [Field K] [Algebra ℚ K] {h m : ℕ} {w : Fin 3 → K} {z : Fin m → K}
  {c : Multiset ℕ}

/-- A cotangent class above the dimension. -/
theorem stableSum_cons_eq_zero {k N : ℕ} (hk : 3 * h + m + c.card ≤ k + 1) :
    stableSum h w z (k ::ₘ c) N = 0 := by
  refine sum_eq_zero fun j _ => mul_eq_zero_of_right _
    (hodgeIntegral_prod_dualHodgePolynomial_eq_zero h _ w ?_)
  simp only [Multiset.card_add, Multiset.card_map, card_val, card_univ, Fintype.card_fin,
    Multiset.sum_add, Multiset.card_cons, Multiset.sum_cons]
  omega

/-- The string equation of the sum of a vertex. -/
theorem stableSum_zero_cons (hs : 2 < 2 * h + (m + c.card)) {N : ℕ}
    (hN : 3 * h + m + c.card ≤ N) :
    stableSum h w z (0 ::ₘ c) N = (∑ j, (z j)⁻¹) * stableSum h w z c N +
      (c.map fun a => if a = 0 then 0 else stableSum h w z ((a - 1) ::ₘ c.erase a) N).sum := by
  induction m generalizing c with
  | zero =>
    have h0 (c : Multiset ℕ) : stableSum h w z c N =
        hodgeIntegral h c (∏ i, dualHodgePolynomial h (w i)) := by simp [stableSum]
    simp only [h0]
    rw [hodgeIntegral_zero_cons _ _ (by simpa using hs)]
    simp
  | succ m ih =>
    obtain ⟨N, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
    obtain ⟨y, x, rfl⟩ : ∃ y x, z = Fin.cons y x := ⟨z 0, Fin.tail z, (Fin.cons_self_tail z).symm⟩
    have h1 k : stableSum h w x (k ::ₘ 0 ::ₘ c) (N + 1) =
        (∑ j, (x j)⁻¹) * stableSum h w x (k ::ₘ c) (N + 1) +
          ((if k = 0 then 0 else stableSum h w x ((k - 1) ::ₘ c) (N + 1)) +
            (c.map fun a => if a = 0 then 0 else
              stableSum h w x (k ::ₘ (a - 1) ::ₘ c.erase a) (N + 1)).sum) := by
      rw [Multiset.cons_swap, ih (by rw [Multiset.card_cons]; omega)
        (by rw [Multiset.card_cons]; omega), Multiset.map_cons, Multiset.sum_cons,
        Multiset.erase_cons_head]
      congr 3
      refine Multiset.map_congr rfl fun a ha => ?_
      rw [Multiset.erase_cons_tail_of_mem ha, Multiset.cons_swap]
    have h2 : ∑ k ∈ range (N + 1), y⁻¹ ^ (k + 1) *
        (if k = 0 then 0 else stableSum h w x ((k - 1) ::ₘ c) (N + 1)) =
          y⁻¹ * ∑ k ∈ range (N + 1), y⁻¹ ^ (k + 1) * stableSum h w x (k ::ₘ c) (N + 1) := by
      rw [sum_range_succ', sum_range_succ _ N, if_pos rfl, mul_zero, add_zero,
        stableSum_cons_eq_zero (k := N) (by omega), mul_zero, add_zero, mul_sum]
      refine sum_congr rfl fun k _ => ?_
      rw [if_neg k.succ_ne_zero, Nat.add_sub_cancel, pow_succ' _ (k + 1), mul_assoc]
    have h3 : ∑ k ∈ range (N + 1), y⁻¹ ^ (k + 1) * (c.map fun a => if a = 0 then 0 else
        stableSum h w x (k ::ₘ (a - 1) ::ₘ c.erase a) (N + 1)).sum =
          (c.map fun a => if a = 0 then 0 else ∑ k ∈ range (N + 1), y⁻¹ ^ (k + 1) *
            stableSum h w x (k ::ₘ (a - 1) ::ₘ c.erase a) (N + 1)).sum := by
      simp only [← Multiset.sum_map_mul_left]
      rw [← Multiset.sum_map_sum]
      exact congrArg _ (Multiset.map_congr rfl fun a _ => by split_ifs <;> simp)
    simp only [stableSum_cons, h1, mul_add, sum_add_distrib, h2, h3, Fin.sum_univ_succ,
      Fin.cons_zero, Fin.cons_succ]
    simp only [mul_left_comm _ (∑ j, (x j)⁻¹), ← mul_sum]
    ring

/-- **The string equation at a vertex.** -/
theorem markedVertexContribution_zero_cons (hm : 0 < m) (hz : ∀ j, z j ≠ 0)
    (h2 : h = 0 → m = 2 → ∑ j, z j ≠ 0) :
    markedVertexContribution h w z (0 ::ₘ c) =
      (∑ j, (z j)⁻¹) * markedVertexContribution h w z c +
        (c.map fun a => if a = 0 then 0 else
          markedVertexContribution h w z ((a - 1) ::ₘ c.erase a)).sum := by
  by_cases hs : 2 < 2 * h + (m + c.card)
  · have key {c' : Multiset ℕ} (hc : c.card ≤ c'.card) (hc' : c'.card ≤ c.card + 1) :
        markedVertexContribution h w z c' =
          (∏ i, w i) ^ ((m : ℤ) - 1) * stableSum h w z c' (3 * h + m + c.card + 2) :=
      markedVertexContribution_eq_stableSum (by omega)
        (fun h => by rw [← Multiset.card_eq_zero] at h; omega) (by omega)
    rw [key (by simp) (by simp), key le_rfl (by simp), stableSum_zero_cons hs (by omega), mul_add,
      mul_left_comm, ← Multiset.sum_map_mul_left]
    refine congrArg _ (congrArg _ (Multiset.map_congr rfl fun a ha => ?_))
    have := Multiset.card_erase_add_one ha
    rw [mul_ite, mul_zero, key (by simp; omega) (by simp; omega)]
  obtain ⟨rfl, hml⟩ : h = 0 ∧ m + c.card ≤ 2 := by omega
  have h3 (d : Multiset ℕ) (hd : d.card = 3) :
      hodgeIntegral 0 d (∏ i, dualHodgePolynomial 0 (w i)) = if d.sum = 0 then 1 else 0 := by
    split_ifs with h0
    · rw [hodgeIntegral_zero_prod_dual, psiNumber_zero_three d hd h0, map_one]
    · exact hodgeIntegral_prod_dualHodgePolynomial_eq_zero _ _ _ (by omega)
  have hS {m : ℕ} {z : Fin m → K} {c : Multiset ℕ} (hc : m + c.card = 3) (hm : m ≤ 2) :
      markedVertexContribution 0 w z c =
        (∏ i, w i) ^ ((m : ℤ) - 1) * if c.sum = 0 then ∏ j, (z j)⁻¹ else 0 := by
    rw [markedVertexContribution_eq_stableSum (by omega)
      (fun h => by rw [← Multiset.card_eq_zero] at h; omega) (Nat.lt_succ_self _),
      stableSum_eq_of_le (N := 1) (by omega) (by omega), stableSum]
    simp [h3, hc]
  obtain ⟨rfl, hc⟩ | ⟨rfl, hc⟩ | ⟨rfl, hc⟩ :
      (m = 1 ∧ c.card = 0) ∨ (m = 1 ∧ c.card = 1) ∨ (m = 2 ∧ c.card = 0) := by omega
  · obtain rfl := Multiset.card_eq_zero.1 hc
    rw [vertex_zero_one]
    simp [markedVertexContribution, hz 0]
  · obtain ⟨a, rfl⟩ := Multiset.card_eq_one.1 hc
    rw [hS (by simp) (by simp)]
    have hv (a : ℕ) : markedVertexContribution 0 w z {a} = (-z 0) ^ a := by
      simp [markedVertexContribution]
    have := hz 0
    rcases a with - | a
    · simp [hv]
    · simp [hv]
      field_simp
      ring
  · obtain rfl := Multiset.card_eq_zero.1 hc
    have h0 := h2 rfl rfl
    have := hz 0
    have := hz 1
    rw [Fin.sum_univ_two] at h0
    rw [hS (by simp) (by simp), vertex_zero_two w hz, ← Fin.prod_univ_three w]
    simp
    field_simp
    ring

end StatementNotions.GromovWitten
