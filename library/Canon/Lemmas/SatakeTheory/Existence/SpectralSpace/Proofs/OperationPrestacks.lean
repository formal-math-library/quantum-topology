import Canon.Lemmas.SatakeTheory.Existence.Middle.Proofs.UniversalValues
import Canon.Lemmas.SatakeTheory.Existence.SpectralSpace.KeptPoints

/-!
# The tuples over one operation, with and without points at their labels

## Main definitions

* `SatakeTheory.tuplePrestack X ρ`, `SatakeTheory.spectralPrestack X W ρ`: the prestacks of points.
* `SatakeTheory.spectralTuple X W ρ`: the tuple of a point.
-/

universe u

open CategoryTheory AlgebraicGeometry CartesianMonoidalCategory DerivedGeometry LanglandsStatement
  LanglandsSpectral

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k))) (W : Prestack k)
  (ρ : FactorisationOperation.{u + 1})

/-- The prestack of tuples over an operation. -/
@[reducible] def tuplePrestack : Prestack k :=
  operationPrestack ((operationTuples X).hom ≫ fst _ _) (operationTuples.toAlgebras X)
    (leftFibrations_lift_operationTuples X) ρ

/-- The prestack of points of the spectral space over an operation. -/
@[reducible] def spectralPrestack : Prestack k :=
  operationPrestack (spectralSpace.toOperation X W) (spectralSpace.toAlgebras X W)
    (leftFibrations_lift_spectralSpace X W) ρ

/-- The tuple of a point. -/
def spectralTuple : spectralPrestack X W ρ ⟶ tuplePrestack X ρ :=
  operationPrestackMap (g := (spectralSpace X W).hom) rfl rfl
    (leftFibrations_lift_operationTuples X) (leftFibrations_lift_spectralSpace X W) ρ

end SatakeTheory

end
