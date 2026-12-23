import Canon.StatementNotions.WebsterWilliamson.WeightsSystem.DerivedHom

/-!
# The sheaves `Ext^j(K, L)` are the cohomology sheaves of `RHom(K, L)`

## Main results

* `WebsterWilliamson.exists_derivedHom_homology_iso`: the sheaves `Ext^j(K, L)` are the cohomology
  sheaves of the complex `RHom(K, L)`, naturally in `K` and `L`.
-/

open CategoryTheory DerivedCategory Functor

namespace WebsterWilliamson

variable {C : Type 1} [Category.{0} C] [EssentiallySmall.{0} C] (J : GrothendieckTopology C)
  (R : Type) [CommRing R] [HasDerivedCategory.{1} (Sheaf J (ModuleCat.{0} R))]

/-- The sheaves `Ext^j(K, L)` are the cohomology sheaves of the complex `RHom(K, L)`, naturally in
`K` and `L`. The isomorphism sends the class of a cocycle of the complex `Hom(K, L)` to the map from
`K` to `L⟦j⟧` that it defines in the derived category. -/
theorem exists_derivedHom_homology_iso (j : ℤ) :
    ∃ e : derivedHom J R ⋙ DerivedCategory.homologyFunctor _ j ≅ uncurry.obj (extSheaf J R j),
      whiskerRight (derivedBifunctorUnit (homFunctor J R)) _ ≫ whiskerLeft (derivedPairs _) e.hom =
        extHomology J R j :=
  exists_homology_extSheaf_iso (derivedBifunctorUnit (homFunctor J R)) j

end WebsterWilliamson
