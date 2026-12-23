/-
The Melvin–Morton expansion of the Verma-type state sum of a braid word.
-/
import Canon.Lemmas.MelvinMorton.Classical
import Canon.Lemmas.MelvinMorton.SymbolRing

/-!
# The expansion of the state sum

For a word of crossings whose permutation is a full cycle, the normalised state sum at `t = Q ^ N`,
`Q = e^h` has coefficients of `h ^ n` that are polynomials of degree at most `n` in `N`, and the
series of the top coefficients is the inverse of the Burau determinant at `t = e^h`.

## Main results

* `MelvinMorton.exists_expansion_normalisedStateSum`: the expansion.
-/

namespace MelvinMorton

universe u

open PowerSeries

variable {ι : Type u} [DecidableEq ι] [Fintype ι]

/-- The unit `e^{ν h}` of the degree-filtered series: the formal value of `t`. -/
noncomputable def tFormal : degreeFilteredˣ := expLin Polynomial.X Polynomial.natDegree_X_le

/-- The unit `e^h` of the degree-filtered series: the formal value of `Q`. -/
noncomputable def qFormal : degreeFilteredˣ :=
  expLin 1 (Polynomial.natDegree_one.le.trans zero_le_one)

/-- Evaluating `ν = N` in `e^{ν h}` gives `(e^h) ^ N`. -/
theorem map_evalNu_tFormal (N : ℕ) :
    Units.map (evalNu (N : ℚ) : degreeFiltered →* PowerSeries ℚ) tFormal
      = PowerSeries.expUnitB 1 ^ N := by
  rw [tFormal, map_evalNu_expLin, Polynomial.eval_X, expUnit_natCast]

/-- Evaluating `ν = c` in `e^h` gives `e^h`. -/
theorem map_evalNu_qFormal (c : ℚ) :
    Units.map (evalNu c : degreeFiltered →* PowerSeries ℚ) qFormal = PowerSeries.expUnitB 1 := by
  rw [qFormal, map_evalNu_expLin, Polynomial.eval_one]

/-- The symbol of `e^{ν h}` is `e^x`. -/
theorem map_symbolHom_tFormal :
    Units.map (symbolHom : degreeFiltered →* PowerSeries ℚ) tFormal = PowerSeries.expUnitB 1 := by
  rw [tFormal, map_symbolHom_expLin, Polynomial.coeff_X_one]

/-- The symbol of `e^h` is `1`. -/
theorem map_symbolHom_qFormal :
    Units.map (symbolHom : degreeFiltered →* PowerSeries ℚ) qFormal = 1 := by
  rw [qFormal, map_symbolHom_expLin, Polynomial.coeff_one, if_neg one_ne_zero, expUnit_zero]

/-- In `ℚ⟦x⟧` the powers of the ideal `(e^x - 1)` consist of multiples of powers of `x`. -/
theorem X_pow_dvd_of_mem_augIdeal_expUnit_pow {f : PowerSeries ℚ} {D : ℕ}
    (h : f ∈ augIdeal (PowerSeries.expUnitB 1) 1 ^ D) : (X : PowerSeries ℚ) ^ D ∣ f := by
  have hle : augIdeal (PowerSeries.expUnitB 1) 1 ≤ Ideal.span {(X : PowerSeries ℚ)} := by
    rw [augIdeal, Ideal.span_le]
    intro g hg
    rw [SetLike.mem_coe, Ideal.mem_span_singleton, X_dvd_iff]
    rcases hg with rfl | hg
    · change constantCoeff (rescale (1 : ℚ) (exp ℚ) - 1) = 0
      simp
    · rw [Set.mem_singleton_iff] at hg
      rw [hg]
      simp
  have h1 := Ideal.pow_right_mono hle D h
  rwa [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at h1

/-- **The Melvin–Morton expansion of the state sum.**  For a word of crossings whose
permutation is a single cycle through all positions, there are rational numbers `b n j` such
that, for every `N ≥ 1`, the coefficient of `h ^ n` in the normalised state sum at
`t = Q ^ N`, `Q = e^h` is `∑ j ≤ n, b n j * N ^ j`, and such that the series `∑ b n n x ^ n`
is the inverse of `e^{k x} * det (1 - cutMatrix)` at `t = e^x`, where
`k = (card ι - 1 - exponentSum w) / 2`. -/
theorem exists_expansion_normalisedStateSum (w : List (Crossing ι))
    (hw : (wordPerm w).IsCycleOn (Set.univ : Set ι)) (o : ι) :
    ∃ b : ℕ → ℕ → ℚ,
      (∀ N : ℕ, 1 ≤ N → ∀ n, coeff n
          (normalisedStateSum (PowerSeries.expUnitB 1 ^ N) (PowerSeries.expUnitB 1) w o (N - 1))
        = ∑ j ∈ Finset.range (n + 1), b n j * (N : ℚ) ^ j) ∧
      PowerSeries.mk (fun n => b n n) *
        ((((PowerSeries.expUnitB 1) ^ (((Fintype.card ι : ℤ) - 1 - exponentSum w) / 2) :
            (PowerSeries ℚ)ˣ) : PowerSeries ℚ) *
          Matrix.det (1 - cutMatrix (PowerSeries.expUnitB 1) w o)) = 1 := by
  set k : ℤ := ((Fintype.card ι : ℤ) - 1 - exponentSum w) / 2 with hk
  refine exists_coeff_eq_sum_and_mk_mul_eq_one
    (fun M => normalisedStateSum tFormal qFormal w o M)
    (fun n => (n + 1) * Fintype.card ι + 1) ?_ ?_
    (fun N => normalisedStateSum (PowerSeries.expUnitB 1 ^ N) (PowerSeries.expUnitB 1) w o (N - 1))
    ?_ _ ?_
  · intro a b hab
    exact Nat.succ_le_succ (Nat.mul_le_mul_right _ (Nat.succ_le_succ hab))
  · intro n M hM
    have h := normalisedStateSum_sub_mem_pow tFormal qFormal w hw o (n + 1)
      ((n + 1) * Fintype.card ι + 1) M (by omega) hM
    have h2 := X_pow_dvd_of_mem_span_expLin_pow _ _ _ _ h
    rwa [AddSubgroupClass.coe_sub] at h2
  · intro N M hN hM
    rw [map_normalisedStateSum, map_evalNu_tFormal, map_evalNu_qFormal,
      normalisedStateSum_eq_of_le _ N hN w hw o M (by omega)]
  · intro n
    rw [map_normalisedStateSum, map_symbolHom_tFormal, map_symbolHom_qFormal]
    have h := stateSum_one_mul_det_sub_one_mem (PowerSeries.expUnitB 1) w hw o (n + 1)
      ((n + 1) * Fintype.card ι + 1) le_rfl
    have h2 := X_pow_dvd_of_mem_augIdeal_expUnit_pow h
    have h3 : normalisedStateSum (PowerSeries.expUnitB 1) 1 w o ((n + 1) * Fintype.card ι + 1) *
        ((((PowerSeries.expUnitB 1) ^ k : (PowerSeries ℚ)ˣ) : PowerSeries ℚ) *
          Matrix.det (1 - cutMatrix (PowerSeries.expUnitB 1) w o))
        = stateSum (PowerSeries.expUnitB 1) 1 w o ((n + 1) * Fintype.card ι + 1) *
          Matrix.det (1 - cutMatrix (PowerSeries.expUnitB 1) w o) := by
      rw [normalisedStateSum, ← hk, one_mul, inv_zpow]
      have hu : ((((PowerSeries.expUnitB 1) ^ k)⁻¹ : (PowerSeries ℚ)ˣ) : PowerSeries ℚ) *
          (((PowerSeries.expUnitB 1) ^ k : (PowerSeries ℚ)ˣ) : PowerSeries ℚ) = 1 :=
        Units.inv_mul _
      calc _ = (((((PowerSeries.expUnitB 1) ^ k)⁻¹ : (PowerSeries ℚ)ˣ) : PowerSeries ℚ) *
            (((PowerSeries.expUnitB 1) ^ k : (PowerSeries ℚ)ˣ) : PowerSeries ℚ)) *
            (stateSum (PowerSeries.expUnitB 1) 1 w o ((n + 1) * Fintype.card ι + 1) *
              Matrix.det (1 - cutMatrix (PowerSeries.expUnitB 1) w o)) := by ring
        _ = _ := by rw [hu, one_mul]
    rw [h3]
    exact h2

end MelvinMorton
