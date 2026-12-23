import Canon.DerivedGeometry.AnimatedModule
import Canon.Lemmas.DerivedGeometry.AnimatedDG.StrictPoints

/-!
# The pair of a split extension of commutative dg algebras

For a map `q : E ⟶ B` of commutative dg algebras with a section `i`, the kernel of `q` on the
degree-zero cycles of `E ⊗ Ω(Δⁿ)` is a module over those of `B ⊗ Ω(Δⁿ)`.  The points of these
pairs on pairs of a polynomial algebra and a free module are Kan complexes, take coproducts to
products, and so form an animated algebra with a connective module.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial

namespace SatakeTheory.RankOne.DerivedGeometry

open _root_.DerivedGeometry

variable {k : Type u} [CommRing k]

open _root_.DerivedGeometry.PolynomialModuleCat

/-- Maps of cycles commute with the simplicial structure. -/
theorem cycleAlgebraMap_naturality {R S : CommDGAlgCat.{u} k} (f : R ⟶ S)
    {l l' : SimplexCategoryᵒᵖ} (θ : l ⟶ l') (x : (cycleAlgebra R).obj l) :
    ((cycleAlgebraMap f).app l').hom (((cycleAlgebra R).map θ).hom x) =
      ((cycleAlgebra S).map θ).hom (((cycleAlgebraMap f).app l).hom x) :=
  congrArg (fun g : (cycleAlgebra R).obj l ⟶ (cycleAlgebra S).obj l' => g.hom x)
    ((cycleAlgebraMap f).naturality θ)

end SatakeTheory.RankOne.DerivedGeometry
