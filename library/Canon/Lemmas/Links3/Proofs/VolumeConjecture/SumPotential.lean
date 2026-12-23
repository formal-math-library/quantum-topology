import Canon.Published3.VolumeConjecture.SumPotential
import Canon.VolumeConjecture.KashaevExpansion.Proofs.Dilogarithm.Classical
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.DilogSum.Exponent

/-!
# The potential function of a q-Pochhammer sum

The potential of the data of a sum, which is built from the classical limit of Faddeev's quantum
dilogarithm, is the potential function of the sum up to an added constant.

## Main results

* `Published3.Links.SumPotential.potential_eq`
-/

namespace Published3.Links.SumPotential

open Complex VolumeConjecture.Expansion
open scoped Real

/-- **The two potential functions of a q-Pochhammer sum differ by a constant.**  On its domain,
where all the arguments have real part between `0` and `1`, the potential of the data is the
potential function for the same exponents, affine forms and quadratic term, plus `πi / 8` times the
sum of the exponents: it is normalised by the value of the dilogarithm at `-1` instead of `1`. -/
theorem potential_eq {n : ℕ} (D : DilogData n) {z : Fin n → ℂ} (hz : z ∈ D.domain) :
    D.potential z = sumPotential (fun j => (D.term j).sign) (fun j => (D.term j).arg)
      (fun z => ∑ i, ∑ j, (D.quad i j : ℂ) * z i * z j + ∑ i, (D.linN i : ℂ) * z i) z +
        (∑ j, ((D.term j).sign : ℂ)) * (π * I / 8) := by
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have key : ∀ j, ((D.term j).sign : ℂ) *
      (Canon.QuantumDilog.dilog ((D.term j).arg z) - Canon.QuantumDilog.dilog (1 / 2)) =
        -(((D.term j).sign : ℂ) * (π ^ 2 / 6 - dilog (exp (2 * π * I * (D.term j).arg z))) /
          (2 * π * I)) - ((D.term j).sign : ℂ) * (π * I / 8) := fun j => by
    rw [← two_pi_I_mul_dilog (hz j).1 (hz j).2, dilog_half]
    field_simp
    linear_combination 192 * ((D.term j).sign : ℂ) * π * I_sq
  simp only [DilogData.potential, sumPotential, key, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
    ← Finset.sum_mul]
  ring

end Published3.Links.SumPotential
