import Canon.Lemmas.QuantumGroup.ClusterRealisation.QuasiRImage
import Canon.StatementNotions.ClusterRealisation.LogExtension

/-!
# Quantum dilogarithms of Laurent series

The quantum dilogarithm of a Laurent series is that of a power series where the series has positive
degree, and algebra maps on the coefficients carry it to that of the image.

## Main results

* `StatementNotions.ClusterRealisation.quantumDilog_ofPowerSeries`: for power series.
* `StatementNotions.ClusterRealisation.hahnSeriesMap_quantumDilog`: under maps of coefficients.
-/

namespace StatementNotions.ClusterRealisation

open QuantumGroup.ClusterRealisation QuasiRFactorisation NoncommutativeDilog

variable {k : Type*} [Field k] {q : kˣ} {A B : Type*} [Ring A] [Algebra k A] [Ring B] [Algebra k B]

/-- The quantum dilogarithm of a power series without constant term. -/
theorem quantumDilog_ofPowerSeries (hq : IsGeneric (q : k)) {x : PowerSeries A}
    (hx : PowerSeries.constantCoeff x = 0) :
    quantumDilog q (HahnSeries.ofPowerSeries ℤ A x) =
      HahnSeries.ofPowerSeries ℤ A (NoncommutativeDilog.dilog (q : k) x) := by
  refine HahnSeries.ext (funext fun d => ?_)
  show (if (0 : ℤ) ≤ d then _ else 0) = _
  split_ifs with h
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le h
    rw [coeff_ofPowerSeries_dilog _ hx (lt_add_one m), HahnSeries.coeff_sum]
    simp [dilogCoeff_eq _ hq.pow_ne_one]
  · rw [HahnSeries.ofPowerSeries_apply, HahnSeries.embDomain_of_notMem_range]
    rintro ⟨m, hm⟩
    exact h (hm ▸ Int.natCast_nonneg m)

/-- A map of coefficients carries the quantum dilogarithm to that of the image. -/
theorem hahnSeriesMap_quantumDilog (f : A →ₐ[k] B) (u : HahnSeries ℤ A) :
    hahnSeriesMap f (quantumDilog q u) = quantumDilog q (hahnSeriesMap f u) := by
  refine HahnSeries.ext (funext fun d => ?_)
  show f (if (0 : ℤ) ≤ d then _ else 0) = if (0 : ℤ) ≤ d then _ else 0
  split_ifs
  · rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, ← map_pow]
    rfl
  · exact map_zero f

end StatementNotions.ClusterRealisation
