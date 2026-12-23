import Canon.ChainFactorization.ChainAlgebra
import Canon.Lemmas.StatementNotions.SimplicialMonoid.SingularSimplices
import Canon.StatementNotions.SimplicialMonoidChains

/-!
# Singular chains on a topological monoid

The singular simplices of a topological monoid `G` are multiplied point by point, so they form a
simplicial monoid. Its chain algebra is the algebra of the singular chains on `G`.

## Main definitions and results

* `StatementNotions.SimplicialMonoid.singularSimplicesIso G`: the simplicial set beneath it.
* `StatementNotions.SimplicialMonoid.exists_iso_singularChains`: its chains are the singular chains
  of `G` with the Pontryagin product.
-/

open CategoryTheory MonoidalCategory Opposite Simplicial
open ChainFactorization ChainFactorization.EilenbergZilber

universe u

noncomputable section

namespace StatementNotions.SimplicialMonoid

open ChainPairing

variable (R : Type u) [CommRing R] (G : Type u) [TopologicalSpace G] [Monoid G] [ContinuousMul G]

/-- The simplicial set beneath the singular simplices is Mathlib's singular simplicial set. -/
def singularSimplicesIso :
    simplices.{u, u}.obj (singularSimplices G) ≅ TopCat.toSSet.obj (TopCat.of G) :=
  NatIso.ofComponents fun n =>
    (Equiv.ulift.{u, u} : ULift.{u} ((TopCat.toSSet.obj (.of G)).obj n) ≃ _).toIso

/-- The Pontryagin product of singular chains comes from the products of simplices. -/
theorem shuffleProduct_eq : shuffleProduct R G =
    ezHom R (K := TopCat.toSSet.obj (.of G)) (L := TopCat.toSSet.obj (.of G))
      (M := TopCat.toSSet.obj (.of G)) (fun _ σ τ => simplexMul σ τ) fun _ _ _ => rfl := by
  let S := TopCat.toSSet.obj (TopCat.of G)
  refine (ezHom_natural R (K := S) (L := S) (fun _ σ τ => TopCat.prodSimplex σ τ)
    (fun _ _ _ => rfl) (K' := S) (L' := S) (fun _ σ τ => simplexMul σ τ) (fun _ _ _ => rfl) (𝟙 S)
    (𝟙 S) (TopCat.toSSet.map (monoidMulHom G)) fun _ _ _ => rfl).trans ?_
  rw [show SSet.chainComplexMap (𝟙 S) (ModuleCat.of R R) = 𝟙 _ from
    CategoryTheory.Functor.map_id _ _, id_tensorHom_id, Category.id_comp]

/-- **The chain algebra of the singular simplices of a topological monoid is its algebra of singular
chains** with the Pontryagin product, by the map of chains that renames the simplices. -/
theorem exists_iso_singularChains :
    ∃ e : (chainAlgebra.{u, u} R).obj (singularSimplices G) ≅ ChainFactorization.chainAlgebra R G,
      e.hom.hom = SSet.chainComplexMap (singularSimplicesIso G).hom (ModuleCat.of R R) := by
  refine ⟨Mon.mkIso (((SSet.chainComplexFunctor _).obj (ModuleCat.of R R)).mapIso
    (singularSimplicesIso G)) ?_ ?_, rfl⟩
  · exact (unitHom_comp _ _).trans (congrArg unitHom (chainComplexMap_simplexChain R _ _))
  · refine (congrArg (· ≫ _) (pontryaginProduct_eq R (singularSimplices G))).trans ?_
    refine (ezHom_natural R _ _ (fun _ => simplexMul) simplexMul_map
      (singularSimplicesIso G).hom (singularSimplicesIso G).hom _ fun _ _ _ => ?_).trans
        (congrArg (_ ≫ ·) (shuffleProduct_eq R G).symm)
    rfl

end StatementNotions.SimplicialMonoid

end
