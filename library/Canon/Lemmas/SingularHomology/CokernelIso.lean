import Canon.Lemmas.SingularHomology.Basic
import Mathlib.Algebra.Homology.HomologicalComplexAbelian

/-!
# Quotients of singular chains: change of the pair and of the coefficients

The quotient of the singular chains of a space `X` by the chains of a space `Y` mapped to it
depends on the map `Y ⟶ X` and on the coefficient object only up to isomorphism: a commutative
square of spaces whose vertical maps are isomorphisms, together with an isomorphism of coefficient
objects, gives an isomorphism between the homology objects of the two quotients.  Nothing here
mentions a definition of relative homology.

## Main definitions

* `AlgebraicTopology.homologyCokernelIsoOfIso`: the isomorphism on the homology of the quotients.
-/

universe w v u

open CategoryTheory Limits

namespace AlgebraicTopology

variable {C : Type u} [Category.{v} C] [Abelian C] [HasCoproducts.{w} C]

/-- Let `f : Y ⟶ X` and `f' : Y' ⟶ X'` be continuous maps, `eY : Y ≅ Y'` and `eX : X ≅ X'`
isomorphisms of spaces which form a commutative square with them, and `φ : M ≅ N` an isomorphism
of coefficient objects.  Then the quotient of the singular chains of `X` by those of `Y`, with
coefficients in `M`, and the quotient of the singular chains of `X'` by those of `Y'`, with
coefficients in `N`, have isomorphic homology in every degree. -/
noncomputable def homologyCokernelIsoOfIso {M N : C} (φ : M ≅ N) {Y X Y' X' : TopCat.{w}}
    (f : Y ⟶ X) (f' : Y' ⟶ X') (eY : Y ≅ Y') (eX : X ≅ X') (comm : f ≫ eX.hom = eY.hom ≫ f')
    (n : ℕ) :
    (cokernel (((singularChainComplexFunctor C).obj M).map f)).homology n ≅
      (cokernel (((singularChainComplexFunctor C).obj N).map f')).homology n :=
  (HomologicalComplex.homologyFunctor _ _ n).mapIso
    (cokernel.mapIso _ _
      (((singularChainComplexFunctor C).obj M).mapIso eY ≪≫
        ((singularChainComplexFunctor C).mapIso φ).app Y')
      (((singularChainComplexFunctor C).obj M).mapIso eX ≪≫
        ((singularChainComplexFunctor C).mapIso φ).app X')
      (by
        simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom, Category.assoc]
        rw [← NatTrans.naturality, ← Functor.map_comp_assoc, ← Functor.map_comp_assoc, comm]))

end AlgebraicTopology
