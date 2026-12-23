import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.UniversalRing

/-!
# Degrees in the ring of a web

The variables of the ring of a web have degree `2`.

## Main definitions

* `WebsterWilliamson.Web.ringPiece`: the part of one degree.
-/

open MvPolynomial

noncomputable section

namespace WebsterWilliamson.Web

variable {N : ℕ} (W : Web N) (R : Type) [CommRing R]

/-- The part of one degree of the ring of a web. -/
def ringPiece (p : ℤ) : Submodule R (W.ring R) :=
  ((weightedHomogeneousSubmodule R (fun _ : W.Edge × Fin N ↦ (2 : ℤ)) p).comap
    (W.symmetricPolynomials R).val.toLinearMap).map (Ideal.Quotient.mkₐ R _).toLinearMap

end WebsterWilliamson.Web
