import Canon.GPPV.Conjecture.Proofs.ConjectureProofs.RadialInterpolation
import Canon.NumberTheory.HabiroRing.Basic

/-!
# The product of the `1 - X ^ j`

The interpolation of radial limits uses the product `ConjectureProofs.GPPV.killer k` of the
polynomials `1 - X ^ j` for `1 ≤ j < k`. It is the q-Pochhammer symbol `(q; q)_{k - 1}`, the
official `Polynomial.qPochhammer ℤ (k - 1)`.
-/

namespace Published3.Links.QSeries

/-- The product of the `1 - X ^ j` for `1 ≤ j < k` is the **q-Pochhammer symbol** with `k - 1`
factors; for `k = 0` both are `1`. -/
theorem killer_eq_qPochhammer (k : ℕ) :
    ConjectureProofs.GPPV.killer k = Polynomial.qPochhammer ℤ (k - 1) := by
  rw [ConjectureProofs.GPPV.killer, Polynomial.qPochhammer, Finset.prod_Ico_eq_prod_range]
  exact Finset.prod_congr rfl fun i _ => by rw [add_comm]

end Published3.Links.QSeries
