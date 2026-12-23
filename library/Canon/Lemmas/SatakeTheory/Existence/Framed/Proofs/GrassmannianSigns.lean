import Canon.Lemmas.SatakeTheory.Existence.Framed.Proofs.FramedFibre
import Canon.Lemmas.SatakeTheory.Existence.PointCharts.Proofs.PointSigns

/-!
# Signs of the points of the Grassmannian as framed chains

The change of the sign of the root of a point of the Grassmannian is that of the framed chain.

## Main results

* `SatakeTheory.grassmannianToFramed_map_grassmannianSign`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry LanglandsStatement SSet
  LanglandsStatement.FactorisationOperation

namespace SatakeTheory

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X))) {m : ℕ}

/-- **The change of the sign of the root** goes to that of framed chains. -/
theorem grassmannianToFramed_map_grassmannianSign (A : (grassmannianGerbe k H X m).obj) :
    (grassmannianToFramed hL).map ((grassmannianSign k H X m).1.app A) =
      (framedCentre hL (ρ := identity (FactorisationColour.whole m true)) (a := (0 : Fin 1))
        rfl).1.app ((grassmannianToFramed hL).obj A) :=
  Subtype.ext rfl

end SatakeTheory

end
