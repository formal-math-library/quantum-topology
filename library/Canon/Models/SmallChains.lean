import Canon.AlgebraicTopology.SingularHomology.Excision
import Canon.Lemmas.SingularHomology.MayerVietoris

/-!
# Chains of small simplices compute singular homology

For a family `U` of subsets of a space `X` whose interiors cover it, the chains on the singular
simplices lying in one member of `U` (`TopCat.smallChainComplexι`) include into all singular
chains by a quasi-isomorphism.

The analytic work, iterated barycentric subdivision, is done once in
`Canon.Lemmas.SingularHomology.Subdivision` for a set of subsets. Here the indexed family is
replaced by the set of its members, and the homotopy equivalence
`SingularHomology.smallSimplicesHomotopyEquiv` is read as a quasi-isomorphism.
-/

universe u

open CategoryTheory Limits

namespace SmallChains

variable (X : TopCat.{u}) {ι : Type*} (U : ι → Set X)

/-- The simplices small for an indexed family are those small for the set of its members. -/
theorem smallSimplices_eq_smallSubcomplex :
    TopCat.smallSimplices X U = SingularHomology.smallSubcomplex X (Set.range U) := by
  ext n σ
  simp [TopCat.smallSimplices, SingularHomology.smallSubcomplex]

/-- The theorem on small simplices with coefficients in an object `M` of any preadditive category
with coproducts and homology. -/
theorem quasiIso_chainComplexMap_smallSimplices_ι {C : Type*} [Category C] [Preadditive C]
    [HasCoproducts.{u} C] [CategoryWithHomology C] (M : C)
    (hU : ⋃ j, interior (U j) = Set.univ) :
    QuasiIso (SSet.chainComplexMap (TopCat.smallSimplices X U).ι M) := by
  have hcov : ⋃ V ∈ Set.range U, interior V = Set.univ := by rwa [Set.biUnion_range]
  rw [smallSimplices_eq_smallSubcomplex X U]
  exact (SingularHomology.smallSimplicesHomotopyEquiv X (Set.range U) hcov M).quasiIso_hom

/-- The inclusion of the `U`-small singular chains with coefficients in a ring into all singular
chains is a quasi-isomorphism. -/
theorem quasiIso_smallChainComplexι (R : Type u) [CommRing R]
    (X : TopCat.{u}) {ι : Type*} (U : ι → Set X) (hU : ⋃ j, interior (U j) = Set.univ) :
    QuasiIso (TopCat.smallChainComplexι R X U) :=
  quasiIso_chainComplexMap_smallSimplices_ι X U (ModuleCat.of R R) hU

end SmallChains
