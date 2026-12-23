/-
Expansion of the evaluations at q^(ν+ρ) in powers of t.
-/
import Canon.SymmetricFunction.TopologicalVertex
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Data.Set.Card
import Mathlib.FieldTheory.RatFunc.AsPolynomial

/-!
# Expansion in powers of `t`

Sending the variable `q^(1/2)` to `t⁻¹` embeds `ℚ(q^(1/2))` in `ℚ((t))`. The closed forms of the
power sums at `q^(ν+ρ)` go to the series of powers, so the two evaluations and the two vertices
correspond.

## Main results

* `TopologicalVertex.expansion`: the embedding.
* `TopologicalVertex.expansion_shiftedEval`: it carries one evaluation to the other.
* `TopologicalVertex.expansion_vertex`: it carries `vertex` to `vertexSeries`.
-/

noncomputable section

namespace SymmetricFunction

variable {K L : Type*} [CommRing K] [Algebra ℚ K] [CommRing L] [Algebra ℚ L]

/-- Newton's recursion commutes with homomorphisms of algebras. -/
theorem map_completeOfPowerSum (f : K →ₐ[ℚ] L) (p : ℕ → K) (k : ℕ) :
    f (completeOfPowerSum p k) = completeOfPowerSum (fun j => f (p j)) k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    cases k with
    | zero => simp [completeOfPowerSum]
    | succ k =>
      rw [completeOfPowerSum, completeOfPowerSum, map_smul, map_sum]
      exact congrArg _ (Finset.sum_congr rfl fun i _ => by rw [map_mul, ih _ (by omega)])

/-- Only the values at positive indices enter Newton's recursion. -/
theorem completeOfPowerSum_congr {p p' : ℕ → K} (h : ∀ j, 0 < j → p j = p' j) (k : ℕ) :
    completeOfPowerSum p k = completeOfPowerSum p' k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    cases k with
    | zero => simp [completeOfPowerSum]
    | succ k =>
      rw [completeOfPowerSum, completeOfPowerSum]
      exact congrArg _ (Finset.sum_congr rfl fun i _ => by rw [h _ (Nat.succ_pos _), ih _ (by omega)])

end SymmetricFunction

namespace TopologicalVertex

open SymmetricFunction Polynomial

/-- The ring homomorphism `ℚ[X] → ℚ((t))` with `X ↦ t⁻¹`. -/
def polyExpansion : ℚ[X] →+* LaurentSeries ℚ :=
  eval₂RingHom HahnSeries.C (HahnSeries.single (-1 : ℤ) (1 : ℚ))

/-- A polynomial in `t⁻¹` has the coefficients of the polynomial in reverse. -/
theorem coeff_polyExpansion (p : ℚ[X]) (n : ℕ) :
    (polyExpansion p).coeff (-(n : ℤ)) = p.coeff n := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [map_add, hp, hq]
  | monomial m a =>
    rw [polyExpansion, coe_eval₂RingHom, eval₂_monomial, HahnSeries.single_pow, one_pow,
      HahnSeries.C_apply, HahnSeries.single_mul_single, mul_one, HahnSeries.coeff_single,
      coeff_monomial]
    by_cases h : m = n
    · subst h; simp
    · rw [if_neg (by simp; omega), if_neg h]

/-- The embedding of `ℚ(q^(1/2))` in `ℚ((t))` with `q^(1/2) ↦ t⁻¹`. -/
def expansion : RatFunc ℚ →+* LaurentSeries ℚ :=
  RatFunc.liftRingHom polyExpansion fun p hp => by
    refine mem_nonZeroDivisors_iff_ne_zero.2 fun h0 => nonZeroDivisors.ne_zero hp ?_
    ext n
    rw [← coeff_polyExpansion, h0, coeff_zero, HahnSeries.coeff_zero]

/-- The variable goes to `t⁻¹`. -/
theorem expansion_X : expansion RatFunc.X = HahnSeries.single (-1 : ℤ) (1 : ℚ) := by
  have h := RatFunc.liftRingHom_apply_div (L := LaurentSeries ℚ) polyExpansion
    (fun p hp => by
      refine mem_nonZeroDivisors_iff_ne_zero.2 fun h0 => nonZeroDivisors.ne_zero hp ?_
      ext n
      rw [← coeff_polyExpansion, h0, coeff_zero, HahnSeries.coeff_zero]) Polynomial.X 1
  rw [map_one, div_one, RatFunc.algebraMap_X, map_one, div_one] at h
  exact h.trans (by simp [polyExpansion])

/-- A power of the variable goes to the opposite power of `t`. -/
theorem expansion_X_zpow (z : ℤ) :
    expansion (RatFunc.X ^ z) = HahnSeries.single (-z) (1 : ℚ) := by
  rw [map_zpow₀, expansion_X]
  cases z with
  | ofNat n => simp [HahnSeries.single_pow]
  | negSucc n =>
    rw [zpow_negSucc, HahnSeries.single_pow, HahnSeries.inv_single]
    simp [Int.negSucc_eq]

/-- The exponents of `t` in `q^(ν+ρ)` increase strictly. -/
theorem strictMono_shiftedExponent (ν : YoungDiagram) : StrictMono (shiftedExponent ν) :=
  fun i j hij => by
    have := ν.rowLen_anti i j hij.le
    simp only [shiftedExponent]
    omega

/-- Beyond the rows of `ν` the exponents are those of `q^ρ`. -/
theorem shiftedExponent_of_le {ν : YoungDiagram} {i : ℕ} (h : ν.colLen 0 ≤ i) :
    shiftedExponent ν i = 2 * i + 1 := by
  have : ν.rowLen i = 0 := by
    by_contra hc
    exact (not_lt.2 h) (YoungDiagram.mem_iff_lt_colLen.1
      (YoungDiagram.mem_iff_lt_rowLen.2 (Nat.pos_of_ne_zero hc) : (i, 0) ∈ ν))
  simp [shiftedExponent, this]

/-- The exponents of `q^ρ`. -/
theorem shiftedExponent_bot (i : ℕ) : shiftedExponent ⊥ i = 2 * i + 1 := by
  have h0 : (⊥ : YoungDiagram).rowLen i = 0 := by
    by_contra hc
    exact YoungDiagram.notMem_bot _
      (YoungDiagram.mem_iff_lt_rowLen.2 (Nat.pos_of_ne_zero hc) : (i, 0) ∈ (⊥ : YoungDiagram))
  simp [shiftedExponent, h0]

/-- For `k ≥ 1` a coefficient of a power sum series is `1` at the multiples by `k` of the
exponents and `0` elsewhere. -/
theorem coeff_shiftedPowerSumSeries (ν : YoungDiagram) {k : ℕ} (hk : 0 < k) (n : ℤ)
    [Decidable (∃ i, (k : ℤ) * shiftedExponent ν i = n)] :
    (shiftedPowerSumSeries ν k).coeff n =
      if ∃ i, (k : ℤ) * shiftedExponent ν i = n then 1 else 0 := by
  change ((Nat.card {i : ℕ // (k : ℤ) * shiftedExponent ν i = n} : ℕ) : ℚ) = _
  have hs : Subsingleton {i : ℕ // (k : ℤ) * shiftedExponent ν i = n} :=
    ⟨fun a b => Subtype.ext ((strictMono_shiftedExponent ν).injective
      (mul_left_cancel₀ (Int.natCast_ne_zero.2 hk.ne') (a.2.trans b.2.symm)))⟩
  split_ifs with h
  · obtain ⟨i, hi⟩ := h
    have : Nonempty {i : ℕ // (k : ℤ) * shiftedExponent ν i = n} := ⟨⟨i, hi⟩⟩
    rw [Nat.card_unique, Nat.cast_one]
  · have : IsEmpty {i : ℕ // (k : ℤ) * shiftedExponent ν i = n} := ⟨fun a => h ⟨a, a.2⟩⟩
    rw [Nat.card_of_isEmpty, Nat.cast_zero]

/-- At `q^ρ` the power sum of degree `k` is the geometric series `t^k + t^(3k) + ⋯`. -/
theorem shiftedPowerSumSeries_bot_mul {k : ℕ} (hk : 0 < k) :
    shiftedPowerSumSeries ⊥ k * (1 - HahnSeries.single (2 * k : ℤ) 1) =
      HahnSeries.single (k : ℤ) 1 := by
  classical
  ext n
  rw [mul_sub, mul_one, HahnSeries.coeff_sub]
  have hshift : (shiftedPowerSumSeries ⊥ k * HahnSeries.single (2 * k : ℤ) (1 : ℚ)).coeff n =
      (shiftedPowerSumSeries ⊥ k).coeff (n - 2 * k) := by
    have := HahnSeries.coeff_mul_single_add (x := shiftedPowerSumSeries ⊥ k) (r := (1 : ℚ))
      (a := n - 2 * k) (b := (2 * k : ℤ))
    simpa using this
  rw [hshift, coeff_shiftedPowerSumSeries _ hk, coeff_shiftedPowerSumSeries _ hk,
    HahnSeries.coeff_single]
  simp only [shiftedExponent_bot]
  have hk' : (k : ℤ) ≠ 0 := by exact_mod_cast hk.ne'
  by_cases h2 : ∃ i : ℕ, (k : ℤ) * (2 * i + 1) = n - 2 * k
  · obtain ⟨i, hi⟩ := h2
    have h1 : ∃ j : ℕ, (k : ℤ) * (2 * j + 1) = n := ⟨i + 1, by push_cast; linarith⟩
    have hne : n ≠ k := by
      intro e
      have h3 : (k : ℤ) * (2 * i + 2) = 0 := by rw [e] at hi; linarith
      rcases mul_eq_zero.1 h3 with h | h <;> omega
    rw [if_pos h1, if_pos ⟨i, hi⟩, if_neg hne, sub_self]
  · rw [if_neg h2, sub_zero]
    by_cases hn : n = k
    · rw [if_pos hn, if_pos ⟨0, by rw [hn]; simp⟩]
    · rw [if_neg hn, if_neg]
      rintro ⟨i, hi⟩
      cases i with
      | zero => exact hn (by rw [← hi]; simp)
      | succ i => exact h2 ⟨i, by push_cast at hi; linarith⟩

/-- The power sum series at `q^(ν+ρ)` differs from that at `q^ρ` in the rows of `ν` only. -/
theorem shiftedPowerSumSeries_eq (ν : YoungDiagram) {k : ℕ} (hk : 0 < k) :
    shiftedPowerSumSeries ν k = shiftedPowerSumSeries ⊥ k +
      ∑ i ∈ Finset.range (ν.colLen 0), (HahnSeries.single ((k : ℤ) * shiftedExponent ν i) 1 -
        HahnSeries.single ((k : ℤ) * (2 * i + 1)) 1) := by
  classical
  ext n
  rw [HahnSeries.coeff_add, HahnSeries.coeff_sum, coeff_shiftedPowerSumSeries _ hk,
    coeff_shiftedPowerSumSeries _ hk]
  simp only [HahnSeries.coeff_sub, HahnSeries.coeff_single, Finset.sum_sub_distrib,
    shiftedExponent_bot]
  have key : ∀ e : ℕ → ℤ, Function.Injective e →
      (if ∃ i, (k : ℤ) * e i = n then (1 : ℚ) else 0) =
        (∑ i ∈ Finset.range (ν.colLen 0), if n = (k : ℤ) * e i then (1 : ℚ) else 0) +
          if ∃ i, ν.colLen 0 ≤ i ∧ (k : ℤ) * e i = n then 1 else 0 := by
    intro e he
    by_cases h : ∃ i, (k : ℤ) * e i = n
    · obtain ⟨i, hi⟩ := h
      have huniq : ∀ j, (k : ℤ) * e j = n → j = i := fun j hj =>
        he (mul_left_cancel₀ (Int.natCast_ne_zero.2 hk.ne') (hj.trans hi.symm))
      rw [if_pos ⟨i, hi⟩]
      by_cases hiL : i < ν.colLen 0
      · rw [Finset.sum_eq_single_of_mem i (Finset.mem_range.2 hiL)
          (fun j _ hj => if_neg fun e' => hj (huniq j e'.symm)), if_pos hi.symm, if_neg, add_zero]
        rintro ⟨j, hj, hj'⟩
        rw [huniq j hj'] at hj
        omega
      · rw [Finset.sum_eq_zero fun j hj => if_neg fun (e' : n = _) => hiL (huniq j e'.symm ▸ Finset.mem_range.1 hj),
          if_pos ⟨i, not_lt.1 hiL, hi⟩, zero_add]
    · rw [if_neg h, Finset.sum_eq_zero fun j _ => if_neg fun e' => h ⟨j, e'.symm⟩,
        if_neg fun ⟨j, _, hj⟩ => h ⟨j, hj⟩, add_zero]
  rw [key _ (strictMono_shiftedExponent ν).injective,
    key (fun i => 2 * (i : ℤ) + 1) (fun a b h => by simp at h; omega)]
  have htail : (∃ i, ν.colLen 0 ≤ i ∧ (k : ℤ) * shiftedExponent ν i = n) ↔
      ∃ i, ν.colLen 0 ≤ i ∧ (k : ℤ) * (2 * (i : ℤ) + 1) = n :=
    exists_congr fun i => and_congr_right fun h => by rw [shiftedExponent_of_le h]
  simp only [htail]
  ring_nf

/-- **The closed forms of the power sums expand into the series of powers.** -/
theorem expansion_shiftedPowerSum (ν : YoungDiagram) {k : ℕ} (hk : 0 < k) :
    expansion (shiftedPowerSum ν k) = shiftedPowerSumSeries ν k := by
  rw [shiftedPowerSum, map_add, map_sum, shiftedPowerSumSeries_eq ν hk]
  congr 1
  · rw [map_div₀, map_sub, map_one, ← zpow_natCast, ← zpow_natCast, expansion_X_zpow,
      expansion_X_zpow]
    have hne : (HahnSeries.single (-((2 * k : ℕ) : ℤ)) (1 : ℚ) : LaurentSeries ℚ) - 1 ≠ 0 := by
      intro h
      have := congrArg (fun s : LaurentSeries ℚ => s.coeff 0) h
      simp [hk.ne'] at this
    rw [div_eq_iff hne]
    have h1 := shiftedPowerSumSeries_bot_mul hk
    have h2 : (HahnSeries.single (-((2 * k : ℕ) : ℤ)) (1 : ℚ) : LaurentSeries ℚ) - 1 =
        (1 - HahnSeries.single (2 * k : ℤ) 1) * HahnSeries.single (-((2 * k : ℕ) : ℤ)) 1 := by
      rw [sub_mul, one_mul, HahnSeries.single_mul_single]
      simp
    rw [h2, ← mul_assoc, h1, HahnSeries.single_mul_single, mul_one]
    congr 1
    push_cast
    ring_nf
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_sub, expansion_X_zpow, expansion_X_zpow]
    simp only [shiftedExponent]
    congr 3 <;> ring

/-- **The embedding carries the evaluation in `ℚ(q^(1/2))` to the evaluation in `ℚ((t))`.** -/
theorem expansion_shiftedEval (ν : YoungDiagram) (f : MvPolynomial ℕ ℚ) :
    expansion (shiftedEval ν f) = shiftedEvalSeries ν f := by
  have : expansion.toRatAlgHom.comp (shiftedEval ν) = shiftedEvalSeries ν :=
    MvPolynomial.algHom_ext fun m => by
    simp only [AlgHom.comp_apply, shiftedEval, shiftedEvalSeries, specializePowerSum,
      MvPolynomial.aeval_X, map_completeOfPowerSum]
    exact completeOfPowerSum_congr (fun j hj => expansion_shiftedPowerSum ν hj) _
  exact DFunLike.congr_fun this f

/-- **The embedding carries the vertex to the series vertex.** -/
theorem expansion_vertex (lam μ ν : YoungDiagram) :
    expansion (vertex lam μ ν) = vertexSeries lam μ ν := by
  rw [vertex, vertexSeries, map_mul, map_mul, expansion_X_zpow, expansion_shiftedEval]
  refine congrArg _ ?_
  exact (expansion.toAddMonoidHom.map_finsum_of_injective expansion.injective _).trans
    (finsum_congr fun η => by simp [expansion_shiftedEval])

end TopologicalVertex
