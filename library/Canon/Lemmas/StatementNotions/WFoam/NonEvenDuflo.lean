import Canon.Lemmas.KashiwaraVergne.DufloDegreeThree
import Canon.Lemmas.KashiwaraVergne.EvenSolution

/-!
# A solution with a Duflo function that is not even

The coefficient of `s ^ 3` of a Duflo function is free, so the generalized Kashiwara–Vergne
problem has solutions whose Duflo functions are not even.
-/

namespace KV

/-- Over every field of characteristic zero some solution of the generalized Kashiwara–Vergne
problem has a Duflo function, without terms of degree `0` and `1`, that is not even. -/
theorem exists_isDufloFunction_not_even (K : Type*) [Field K] [CharZero K] :
    ∃ p : tder K 2 × PowerSeries K, IsSolution p.1 ∧ IsDufloFunction p.1 p.2 ∧
      PowerSeries.coeff 0 p.2 = 0 ∧ PowerSeries.coeff 1 p.2 = 0 ∧
        PowerSeries.evalNegHom p.2 ≠ p.2 := by
  obtain ⟨u, a, hu, ha, -, he⟩ := exists_isSolution_even K
  obtain ⟨v, hv, hva⟩ := exists_isSolution_add_monomial_three hu ha 1
  refine ⟨(v, a + PowerSeries.monomial 3 1), hv, hva, PowerSeries.X_pow_dvd_iff.1 hva.1 0
    (by norm_num), PowerSeries.X_pow_dvd_iff.1 hva.1 1 (by norm_num), fun h => ?_⟩
  have h3 := congrArg (PowerSeries.coeff 3) h
  have h0 := congrArg (PowerSeries.coeff 3) he
  simp only [PowerSeries.evalNegHom, PowerSeries.coeff_rescale, map_add,
    PowerSeries.coeff_monomial_same] at h3 h0
  exact two_ne_zero (α := K) (by linear_combination h0 - h3)

end KV
