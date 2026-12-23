import Canon.Lemmas.CommAlgebra.PolynomialTheory
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.EtaleLift.SplitPair

/-!
# The algebras of the pair of a split square-zero extension

Let `q : E ⟶ B` be a map of commutative dg algebras with a section `i` whose kernel squares to
zero.  The pair of the extension restricts along the zero modules to the points of `B` and along
the differentials to the points of `E`, naturally on polynomial algebras; the two natural maps
between these restrictions become `q` and `i`.

## Main definitions

* `DerivedGeometry.cyclePointsMap f`: the map of functors of points of a map of algebras.
-/

universe u

open CategoryTheory Opposite Simplicial MvPolynomial

namespace SatakeTheory.RankOne.DerivedGeometry

open _root_.DerivedGeometry

variable {k : Type u} [CommRing k]

/-- The map of functors of points given by a map of dg algebras. -/
noncomputable def cyclePointsMap {R S : CommDGAlgCat.{u} k} (f : R ⟶ S) :
    cyclePoints R ⟶ cyclePoints S where
  app a := ObjectProperty.homMk
    { app := fun l => ↾fun (g : a.unop.Ring →ₐ[k] (cycleAlgebra R).obj l) =>
        (((cycleAlgebraMap f).app l).hom.comp g : a.unop.Ring →ₐ[k] (cycleAlgebra S).obj l)
      naturality := fun l l' θ => by
        apply ConcreteCategory.hom_ext
        intro (g : a.unop.Ring →ₐ[k] (cycleAlgebra R).obj l)
        exact AlgHom.ext fun p => cycleAlgebraMap_naturality f θ (g p) }
  naturality _ _ _ := rfl

open PolynomialModuleCat

end SatakeTheory.RankOne.DerivedGeometry
