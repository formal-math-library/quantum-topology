import Canon.Other.Proofs.Lemmas.DiagramAlgebra.KLR.Universal.Relations
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TwoKacMoody.UniversalCoefficients

/-!
# The relations of `_A f` in `K₀(R)` for all parameters

The universal homogeneous coefficients form a domain whose finitely generated projective modules
are stably free, and every choice of parameters is a specialisation of the universal one. So the
relations of `_A f` among words of divided powers hold in `K₀(R)` over any coefficients.

## Main statements

* `Canon.KLR.wordsToK0_eq_zero`
-/

noncomputable section

namespace Canon.KLR

universe u v

variable {I : Type u} {D : CartanDatum I} {k : Type v} [CommRing k] (P : KLRParameters D k)

open UniversalParameters in
/-- A combination of words of divided powers that vanishes in `_A f` vanishes in `K₀(R)`, over any
coefficients and for any parameters. -/
theorem wordsToK0_eq_zero {c : List (I × ℕ) →₀ LaurentPolynomial ℤ} (hc : wordsToForm D c = 0) :
    wordsToK0 P c = 0 := by
  classical
  let _ : LinearOrder I := linearOrderOfSTO WellOrderingRel
  obtain ⟨φ, hφ⟩ := (graded_existsUnique D P).exists
  exact wordsToK0_eq_zero_of_specialisation hφ (fun M => isStablyFree _ _ M) hc

end Canon.KLR

end
