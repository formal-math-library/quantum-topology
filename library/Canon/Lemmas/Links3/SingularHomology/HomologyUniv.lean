import Canon.AlgebraicTopology.SingularChainComplex

/-!
# The homology of a space and that of the subspace of all its points

Relative singular homology in this library is that of two subsets `B ⊆ A` of a space `X`.  For
`A = X` the chains are those of the subspace `Set.univ`, with coefficients in the module `R` lifted
to the universe of `X`.  This file identifies their homology with Mathlib's singular homology of
`X` with coefficients in `R`, naturally in `X`.

## Main definitions

* `Published3.SingularHomology.homologyIsoUniv R X k`: the isomorphism.

## Main results

* `Published3.SingularHomology.homologyIsoUniv_naturality`: it is natural in the space.
-/

open CategoryTheory AlgebraicTopology

namespace Published3.SingularHomology

variable (R : Type) [CommRing R] {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- The isomorphism of the ring `R`, as a module, with its lift to the same universe. -/
noncomputable def coefficientIso : ModuleCat.of R R ≅ ModuleCat.of R (ULift.{0} R) :=
  (ULift.moduleEquiv (R := R) (M := R)).symm.toModuleIso

variable (X) in
/-- The isomorphism from the singular homology of a space `X` with coefficients in the ring `R` to
the homology of the singular chains of the subspace of all points of `X`. -/
noncomputable def homologyIsoUniv (k : ℕ) :
    ((singularHomologyFunctor (ModuleCat R) k).obj (ModuleCat.of R R)).obj (TopCat.of X) ≅
      (singularChainComplexB R (Set.univ : Set X)).homology k :=
  ((singularHomologyFunctor (ModuleCat R) k).mapIso (coefficientIso R)).app (TopCat.of X) ≪≫
    ((singularHomologyFunctor (ModuleCat R) k).obj (ModuleCat.of R (ULift.{0} R))).mapIso
      (TopCat.isoOfHomeo (Homeomorph.Set.univ X).symm)

/-- The isomorphism `homologyIsoUniv` is natural: a continuous map `f : X → Y` induces the same map
on both sides. -/
theorem homologyIsoUniv_naturality (f : C(X, Y)) (k : ℕ) :
    ((singularHomologyFunctor (ModuleCat R) k).obj (ModuleCat.of R R)).map (TopCat.ofHom f) ≫
        (homologyIsoUniv R Y k).hom =
      (homologyIsoUniv R X k).hom ≫ HomologicalComplex.homologyMap (singularChainMap R
        (restrictPair f (Set.mapsTo_univ f Set.univ))) k := by
  have h1 := ((singularHomologyFunctor (ModuleCat R) k).map (coefficientIso R).hom).naturality
    (TopCat.ofHom f)
  have h2 : ((singularHomologyFunctor (ModuleCat R) k).obj (ModuleCat.of R (ULift.{0} R))).map
        (TopCat.ofHom f) ≫
      ((singularHomologyFunctor (ModuleCat R) k).obj (ModuleCat.of R (ULift.{0} R))).map
        (TopCat.isoOfHomeo (Homeomorph.Set.univ Y).symm).hom =
      ((singularHomologyFunctor (ModuleCat R) k).obj (ModuleCat.of R (ULift.{0} R))).map
        (TopCat.isoOfHomeo (Homeomorph.Set.univ X).symm).hom ≫
      ((singularHomologyFunctor (ModuleCat R) k).obj (ModuleCat.of R (ULift.{0} R))).map
        (TopCat.ofHom (restrictPair f (Set.mapsTo_univ f Set.univ))) := by
    rw [← Functor.map_comp, ← Functor.map_comp]
    rfl
  exact ((Category.assoc _ _ _).symm.trans (congrArg (fun g => g ≫ _) h1)).trans
    ((Category.assoc _ _ _).trans ((congrArg (fun g => _ ≫ g) h2).trans
      (Category.assoc _ _ _).symm))

end Published3.SingularHomology
