import Canon.DerivedGeometry.Derivation
import Canon.DerivedGeometry.DiscreteAlgebras
import Canon.Lemmas.InfinityCat.FunctorNerve
import Canon.Lemmas.InfinityCat.SpacesComponents

/-!
# Derivations given by strict diagrams of functors to Kan complexes

Let `G` be a functor to Kan complexes on pairs of a polynomial algebra and a free module, with
values a pair `(B, M)`, and let `A₀` be a functor to Kan complexes on polynomial algebras.  A map
`s : A₀ ⟶ B` and a section `D : B ⟶ B ⊕ M` of the projection that agrees with the zero section on
`A₀` form a strict diagram of the shape of a derivation, hence a derivation of animated algebras.

## Main definitions

* `DerivedGeometry.kanPresheaves C`: strict functors to Kan complexes as functors to spaces.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite
  InfinityCat.FunctorNerve

noncomputable section

namespace SatakeTheory.RankOne.DerivedGeometry

open _root_.DerivedGeometry

section kanPresheaves

variable (C : Type) [Category.{u} C]

/-- Kan complexes, as spaces. -/
def kanToSpaces :
    (nerve InfinityCat.Kan.{u} : SSet.{u + 1}) ⟶ SSet.infinityCategoryOfSpaces.{u} :=
  CoherentNerve.ofNerve InfinityCat.Kan.{u}

/-- Functors to Kan complexes, as functors to spaces. -/
def kanPresheaves :
    (nerve (Cᵒᵖ ⥤ InfinityCat.Kan.{u}) : SSet.{u + 1}) ⟶
      (ihom (opIndex C)).obj SSet.infinityCategoryOfSpaces.{u} :=
  ofFunctorNerve Cᵒᵖ InfinityCat.Kan.{u} ≫
    (ihom (opIndex C)).map kanToSpaces

end kanPresheaves

open PolynomialModuleCat

end SatakeTheory.RankOne.DerivedGeometry

end
