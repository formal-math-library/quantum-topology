/-
A polynomial that vanishes at zero to the order `k`.
-/
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.EmbeddedContact.Ends.HasDecay
import Canon.Lemmas.SeibergWitten.VortexSurface.FlatPolynomial

/-!
# A polynomial that vanishes at zero to the order `k`

## Main results

* `SeibergWitten.VortexSurface.flatPolynomial`: the polynomials in these coordinates.
* `SeibergWitten.VortexSurface.differentiableAt_of_defect_eq_zero`: sections with complex linear
  derivatives are holomorphic in flat coordinates.
* `SeibergWitten.VortexSurface.IsPolynomialEnd.exists_eq_prod`: the polynomials are holomorphic, and
  their roots outside the core are simple.
-/
