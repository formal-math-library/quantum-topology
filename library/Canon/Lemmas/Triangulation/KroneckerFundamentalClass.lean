/-
The Kronecker pairing with the fundamental class of an oriented triangulation.
-/
import Canon.AlgebraicTopology.SingularCohomology.Kronecker
import Canon.Lemmas.SingularCohomology.Kronecker
import Canon.Triangulation.FundamentalClass

/-!
# The Kronecker pairing with the fundamental class of an oriented triangulation

* `TriangulationB.Orientation.chain_hom_apply`: the fundamental chain of an oriented
  triangulation is the sum of the chains of the simplices with their signs.
* `TriangulationB.kronecker_mk_fundamentalClass`: the Kronecker pairing of the class of a
  singular cocycle with the fundamental class of an oriented triangulation is the signed sum of
  the values of the cocycle on the simplices.
-/

universe u w

open CategoryTheory Simplicial Opposite AlgebraicTopology

namespace TriangulationB

variable {X : Type u} [TopologicalSpace X] {T : TriangulationB X} {d : ℕ}

/-- The fundamental chain of an oriented triangulation, as an element of the module of singular
chains: the sum of the chains of the simplices with their signs. -/
theorem Orientation.chain_hom_apply (o : T.Orientation d) :
    o.chain.hom (ULift.up 1) =
      ∑ s : T.Simplex d, ((o.sign s : ℤˣ) : ℤ) • singularSimplexChain ℤ s.toSSet := by
  rw [Orientation.chain, finsum_eq_sum_of_fintype, ModuleCat.hom_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [ModuleCat.hom_zsmul]
  rfl

/-- The Kronecker pairing of a cohomology class with the fundamental class of an oriented
triangulation: the sum over the simplices of the values of a representing cocycle, with their
signs. -/
theorem kronecker_mk_fundamentalClass {A : Type w} [AddCommGroup A] (o : T.Orientation d)
    (φ : singularCocyclesB ℤ X A d) :
    singularCohomologyB.kronecker ℤ X A d (Submodule.Quotient.mk φ) (T.fundamentalClass o) =
      ∑ s : T.Simplex d, ((o.sign s : ℤˣ) : ℤ) • (φ : singularCochain X A d) s.toSSet := by
  have h1 : T.fundamentalClass o =
      ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).homologyπ d).hom
        (((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
          (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).liftCycles o.chain _ rfl
            (o.chain_comp_d _)).hom (ULift.up 1)) := rfl
  have h2 : ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).iCycles d).hom
      (((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).liftCycles o.chain _ rfl
          (o.chain_comp_d _)).hom (ULift.up 1)) = o.chain.hom (ULift.up 1) :=
    congrArg (fun f => f.hom (ULift.up 1))
      ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).liftCycles_i o.chain _ rfl
          (o.chain_comp_d _))
  rw [h1, singularCohomologyB.kronecker_mk_homologyπ, h2, o.chain_hom_apply, map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [map_zsmul, singularChainEval_singularSimplexChain]

end TriangulationB
