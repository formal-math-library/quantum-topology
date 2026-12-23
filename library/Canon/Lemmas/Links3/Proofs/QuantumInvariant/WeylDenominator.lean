import Canon.Other.Proofs.Lemmas.QuantumInvariant.SeifertLatticeSum.Basic
import Canon.Published3.LieGroup.WeylDenominator

/-!
# The Weyl denominator in the lattice sum of a Seifert fibred space

The summands of the lattice sum for `SU(n)` are divided by powers of `Canon.weylSine`.  This is the
Weyl denominator as a complex number.
-/

namespace Published3.Links.WeylDenominator

/-- **The Weyl denominators agree**, the one a complex number and the other a real number. -/
theorem weylSine_eq {n : ℕ} (t : Fin n → ℝ) : Canon.weylSine t = (weylDenominator t : ℂ) := by
  rw [Canon.weylSine, weylDenominator, ← Complex.ofReal_prod]
  exact congrArg _ (Finset.prod_finset_product _ _ _ fun p => by simp)

end Published3.Links.WeylDenominator
