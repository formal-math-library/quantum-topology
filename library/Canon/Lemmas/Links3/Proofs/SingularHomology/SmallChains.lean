import Canon.AlgebraicTopology.SingularHomology.Excision
import Canon.Published3.SingularHomology.MayerVietorisChains

/-!
# Small singular chains of a family and of a collection of subsets

`TopCat.smallSimplices X U` and the chain complexes made of it take a family `U` of subsets of `X`;
the official small simplices take the collection of its members. Both have the same small simplices,
so the complexes are equal, and the chain maps of the Mayer–Vietoris sequence agree.

## Main results

* `Published3.Links.SmallChains.smallSimplices_eq`, `smallChainComplex_eq`,
  `smallChainComplexPair_eq`, `smallSingularHomology_eq`
* `Published3.Links.SmallChains.smallChainComplexι_eq`: the inclusions in all chains.
* `Published3.Links.SmallChains.smallChainComplexPairInl_comp`, `smallChainComplexPairInr_comp`,
  `smallChainComplexPairψ_comp`: the maps to the chains of `A + B`.
-/

noncomputable section

open CategoryTheory Limits

universe u

namespace Published3.Links.SmallChains

variable (R : Type u) [CommRing R] (X : TopCat.{u}) {ι : Type*} (U : ι → Set X) (A B : Set X)

/-- The small simplices of a family are those of the collection of its members. -/
theorem smallSimplices_eq : TopCat.smallSimplices X U = smallSimplices (Set.range U) := by
  ext n σ
  exact Set.exists_range_iff.symm

/-- The small simplices of the family `A, B` are those of the collection `{A, B}`. -/
theorem smallSimplices_pair_eq : TopCat.smallSimplices X ![A, B] = smallSimplices {A, B} := by
  rw [smallSimplices_eq, Matrix.range_cons_cons_empty]

/-- The complexes of small chains are equal. -/
theorem smallChainComplex_eq :
    TopCat.smallChainComplex R X U = smallChains R (Set.range U) :=
  congrArg (fun S : (TopCat.toSSet.obj X).Subcomplex ↦ S.toSSet.chainComplex (ModuleCat.of R R))
    (smallSimplices_eq X U)

/-- The homology modules of the small chains are equal. -/
theorem smallSingularHomology_eq (n : ℕ) :
    TopCat.smallSingularHomology R X U n = (smallChains R (Set.range U)).homology n :=
  congrArg (fun K : ChainComplex (ModuleCat.{u} R) ℕ ↦ K.homology n) (smallChainComplex_eq R X U)

/-- The complexes of sums of a chain of `A` and a chain of `B` are equal. -/
theorem smallChainComplexPair_eq :
    TopCat.smallChainComplexPair R X A B = smallChains R {A, B} :=
  congrArg (fun S : (TopCat.toSSet.obj X).Subcomplex ↦ S.toSSet.chainComplex (ModuleCat.of R R))
    (smallSimplices_pair_eq X A B)

section Maps

variable {R} {S T : SSet.{u}} {K L : S.Subcomplex} (h : K = L)
  (hc : K.toSSet.chainComplex (ModuleCat.of R R) = L.toSSet.chainComplex (ModuleCat.of R R))

include h

/-- Equal simplicial subsets have the same inclusion of chains. -/
private theorem chainComplexMap_ι :
    SSet.chainComplexMap K.ι (ModuleCat.of R R) =
      eqToHom hc ≫ SSet.chainComplexMap L.ι (ModuleCat.of R R) := by
  subst h
  exact (Category.id_comp _).symm

/-- A map into two equal simplicial subsets induces the same map of chains. -/
private theorem chainComplexMap_lift (f : T ⟶ S) (hK : SSet.Subcomplex.range f ≤ K)
    (hL : SSet.Subcomplex.range f ≤ L) :
    SSet.chainComplexMap (SSet.Subcomplex.lift f hK) (ModuleCat.of R R) ≫ eqToHom hc =
      SSet.chainComplexMap (SSet.Subcomplex.lift f hL) (ModuleCat.of R R) := by
  subst h
  exact Category.comp_id _

end Maps

/-- The inclusions of the small chains in all singular chains agree. -/
theorem smallChainComplexι_eq :
    TopCat.smallChainComplexι R X U =
      eqToHom (smallChainComplex_eq R X U) ≫ smallChainsInclusion R (Set.range U) :=
  chainComplexMap_ι (smallSimplices_eq X U) _

/-- The inclusions of the chains of `A` in the sums agree. -/
theorem smallChainComplexPairInl_comp :
    TopCat.smallChainComplexPairInl R X A B ≫ eqToHom (smallChainComplexPair_eq R X A B) =
      memberChainsInclusion R (Set.mem_insert A {B}) :=
  chainComplexMap_lift (smallSimplices_pair_eq X A B) _ _ _ _

/-- The inclusions of the chains of `B` in the sums agree. -/
theorem smallChainComplexPairInr_comp :
    TopCat.smallChainComplexPairInr R X A B ≫ eqToHom (smallChainComplexPair_eq R X A B) =
      memberChainsInclusion R (Set.mem_insert_of_mem A (Set.mem_singleton B)) :=
  chainComplexMap_lift (smallSimplices_pair_eq X A B) _ _ _ _

/-- The sum maps of the Mayer–Vietoris sequence agree. -/
theorem smallChainComplexPairψ_comp :
    TopCat.smallChainComplexPairψ R X A B ≫ eqToHom (smallChainComplexPair_eq R X A B) =
      mayerVietorisSum R A B := by
  refine biprod.hom_ext' _ _ ?_ ?_
  · rw [TopCat.smallChainComplexPairψ, biprod.inl_desc_assoc]
    exact (smallChainComplexPairInl_comp R X A B).trans (biprod.inl_desc _ _).symm
  · rw [TopCat.smallChainComplexPairψ, biprod.inr_desc_assoc]
    exact (smallChainComplexPairInr_comp R X A B).trans (biprod.inr_desc _ _).symm

/-- The maps of the chains of `A ∩ B` in the Mayer–Vietoris sequence are equal. -/
theorem smallChainComplexPairφ_eq :
    TopCat.smallChainComplexPairφ R X A B = mayerVietorisDiagonal R A B :=
  rfl

end Published3.Links.SmallChains
