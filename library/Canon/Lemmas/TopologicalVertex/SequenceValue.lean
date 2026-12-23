/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.SymmetricFunctionRing.Values
import Canon.Lemmas.SkeinStructure.EllipticHall.RayMap
import Canon.Lemmas.SymmetricFunction.PowerSumSpecialization
import Canon.Lemmas.TopologicalVertex.Expansion

/-!
# Symmetric functions at the terms of a sequence

The evaluations of symmetric functions at the sequence `q^(ν+ρ)` are given by closed formulas for
the power sums. Here they are compared with the values of the symmetric polynomials at the first
terms of the sequence.

## Main statements

* `TopologicalVertex.tendsto_aeval_shiftedEval`: the values at the first `N` terms tend to the
  value at the sequence.
* `TopologicalVertex.tendsto_aeval_shiftedEvalSeries`: the same in `ℚ((t))`.
-/

open Filter Topology WithZero

namespace LaurentSeries

/-- A sequence of Laurent series tends to a series if, for every `D`, almost all of its terms have
the same coefficients as the series below `D`. -/
theorem tendsto_of_forall_eventually_coeff_eq {K : Type*} [Field K] {f : ℕ → LaurentSeries K}
    {g : LaurentSeries K} (h : ∀ D : ℤ, ∀ᶠ N in atTop, ∀ n < D, (f N).coeff n = g.coeff n) :
    Tendsto f atTop (𝓝 g) := by
  refine Filter.tendsto_def.2 fun s hs => ?_
  obtain ⟨γ, hγ⟩ := Valued.mem_nhds.1 hs
  set c := MonoidWithZeroHom.ValueGroup₀.embedding γ.1 with hc
  have h0 : c ≠ 0 := by simp [hc]
  refine (h (1 - log c)).mono fun N hN => hγ ((Valuation.restrict_lt_iff_lt_embedding _).2 ?_)
  have hle : Valued.v (f N - g) ≤ exp (-(1 - log c)) :=
    (valuation_le_iff_coeff_lt_eq_zero K).2 fun n hn => by
      rw [HahnSeries.coeff_sub, hN n hn, sub_self]
  refine hle.trans_lt ?_
  rw [← hc, ← lt_log_iff_exp_lt h0]
  omega

end LaurentSeries

namespace TopologicalVertex

open MvPolynomial SymmetricFunction

/-- `TopologicalVertex.shiftedEval`: the value of a symmetric function at the sequence `q^(ν+ρ)` is
the limit of the values of its polynomials in `N` variables at the first `N` terms
`q^(ν_i - i + 1/2)`, `i ≥ 1`. The variable of `ℚ(q^(1/2))` is `q^(1/2)`, the limit is one of Laurent
series in `q^(-1/2)`, and in the statement the index `i` begins with `0`. -/
theorem tendsto_aeval_shiftedEval (ν : YoungDiagram) (f : MvPolynomial ℕ ℚ) :
    Tendsto (fun N : ℕ => expansion (aeval
        (fun i : Fin N => (RatFunc.X : RatFunc ℚ) ^ (2 * (ν.rowLen i : ℤ) - 2 * (i : ℕ) - 1))
        (SymmetricFunctionRing.proj N (SymmetricFunctionRing.ofComplete ℚ f))))
      atTop (𝓝 (expansion (shiftedEval ν f))) := by
  have hf : f ∈ Algebra.adjoin ℚ (Set.range fun k : ℕ => powerSum ℚ (k + 1)) := by
    rw [SkeinStructure.adjoin_powerSum_eq_top]
    exact Algebra.mem_top
  induction hf using Algebra.adjoin_induction with
  | mem f hf =>
    obtain ⟨k, rfl⟩ := hf
    have hk : 0 < k + 1 := k.succ_pos
    refine LaurentSeries.tendsto_of_forall_eventually_coeff_eq fun D => ?_
    filter_upwards [eventually_ge_atTop (D.natAbs + ν.rowLen 0)] with N hN n hn
    have hterm (i : Fin N) : expansion (aeval
        (fun i : Fin N => (RatFunc.X : RatFunc ℚ) ^ (2 * (ν.rowLen i : ℤ) - 2 * (i : ℕ) - 1))
        ((X i : MvPolynomial (Fin N) ℚ) ^ (k + 1))) =
          HahnSeries.single (((k + 1 : ℕ) : ℤ) * shiftedExponent ν i) 1 := by
      rw [map_pow, aeval_X, map_pow, expansion_X_zpow, HahnSeries.single_pow, one_pow,
        nsmul_eq_mul, shiftedExponent]
      ring_nf
    classical
    rw [expansion_shiftedEval, shiftedEvalSeries, specializePowerSum_apply_powerSum,
      coeff_shiftedPowerSumSeries ν hk, FurtherTheory.SymmetricLimit.proj_ofComplete_powerSum, psum,
      map_sum, map_sum, HahnSeries.coeff_sum, Finset.sum_congr rfl fun i _ => by rw [hterm i]]
    split_ifs with h
    · obtain ⟨i, rfl⟩ := h
      have hiN : i < N := by
        by_contra! hNi
        have hi : D.natAbs ≤ shiftedExponent ν i := by
          have := ν.rowLen_anti 0 i i.zero_le
          rw [shiftedExponent]
          omega
        have := le_mul_of_one_le_left ((Int.natCast_nonneg _).trans hi)
          (Int.toNat_le.1 hk : 1 ≤ ((k + 1 : ℕ) : ℤ))
        omega
      rw [Finset.sum_eq_single ⟨i, hiN⟩ (fun j _ hj => HahnSeries.coeff_single_of_ne fun h =>
        hj (Fin.ext ((strictMono_shiftedExponent ν).injective (mul_left_cancel₀
          (Int.natCast_ne_zero.2 hk.ne') h)).symm)) (by simp), HahnSeries.coeff_single_same]
    · exact Finset.sum_eq_zero fun i _ => HahnSeries.coeff_single_of_ne fun hi => h ⟨i, hi.symm⟩
  | algebraMap r =>
    simp
  | add f g _ _ hf hg =>
    simp only [map_add]
    exact hf.add hg
  | mul f g _ _ hf hg =>
    simp only [map_mul]
    exact hf.mul hg

/-- `TopologicalVertex.shiftedEvalSeries`: the value of a symmetric function at the sequence
`q^(ν+ρ)` in `ℚ((t))`, `q = t⁻²`, is the limit of the values of its polynomials in `N` variables at
the first `N` terms `t^(2i - 1 - 2ν_i)`, `i ≥ 1`. In the statement the index `i` begins with `0`. -/
theorem tendsto_aeval_shiftedEvalSeries (ν : YoungDiagram) (f : MvPolynomial ℕ ℚ) :
    Tendsto (fun N : ℕ => aeval
        (fun i : Fin N => (HahnSeries.single (shiftedExponent ν i) 1 : LaurentSeries ℚ))
        (SymmetricFunctionRing.proj N (SymmetricFunctionRing.ofComplete ℚ f)))
      atTop (𝓝 (shiftedEvalSeries ν f)) := by
  rw [← expansion_shiftedEval]
  refine (tendsto_aeval_shiftedEval ν f).congr fun N => ?_
  rw [map_aeval, aeval_eq_eval₂Hom]
  exact congrArg₂ (fun φ x => eval₂Hom φ x _) (Subsingleton.elim _ _) (funext fun i =>
    (expansion_X_zpow _).trans (congrArg (HahnSeries.single · 1) (by rw [shiftedExponent]; ring)))

end TopologicalVertex
