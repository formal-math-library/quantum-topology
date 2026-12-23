import Canon.LanglandsStatement.RanEvaluation
import Canon.Lemmas.LanglandsSpectral.SL.IncidenceCuts

/-!
# The entries of a tuple of points of a curve

Each entry of a tuple of points of a curve over animated algebras, with infinitesimally near points
identified, is such a point of the curve.

## Main definitions

* `SatakeTheory.Tori.entryPoint X j`: the entry with index `j`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry LanglandsStatement LanglandsSpectral

namespace SatakeTheory.Tori

variable {k : Type u} [CommRing k] (X : Over (Spec (CommRingCat.of k))) {J : Type u}

/-- The entry of a tuple, as a point of the curve. -/
def entryPoint (j : J) : tuplesDeRham X J ⟶ schemeDeRham X :=
  ObjectProperty.homMk (Over.homMk (entrySection X j ≫ (incidencePoint X J).left)
    ((Category.assoc _ _ _).trans ((congrArg (entrySection X j ≫ ·)
      (Over.w (incidencePoint X J))).trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ (tuplesDeRham X J).proj) (entrySection_hom X j)).trans
          (Category.id_comp _))))))

end SatakeTheory.Tori

end
