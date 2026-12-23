import Canon.DerivedGeometry.QuasiSmooth.DerivedFibre
import Canon.Lemmas.DerivedGeometry.EtaleLift.KoszulRegular
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Differentials.HomotopyInverse
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Invariance.LinearComplex
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Localisation.Acyclic

/-!
# A quasi-smooth algebra is locally a derived fibre

Near every prime of `H₀` of a quasi-smooth semifree algebra, with `H₀` of finite type over a
Noetherian ring, the localisation at some cycle is the derived fibre over `0` of a polynomial map
of affine spaces.
-/

universe u

open CategoryTheory CommDGAlgCat

namespace SatakeTheory.RankOne.DerivedGeometry.Localisation

open _root_.DerivedGeometry _root_.DerivedGeometry.Localisation

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- A localisation of a semifree algebra is semifree. -/
theorem isSemifree_algebra {A : CommDGAlgCat.{u} k} (a : A.zeroCycles) (hA : IsSemifree A) :
    IsSemifree (algebra a) :=
  CellExtension.isSemifree_total _ (CellExtension.isSemifree_total _ hA)

end SatakeTheory.RankOne.DerivedGeometry.Localisation
