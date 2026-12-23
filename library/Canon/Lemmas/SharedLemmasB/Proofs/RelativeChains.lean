import Canon.AlgebraicTopology.SingularHomology.Basic
import Canon.Bridge.Proofs.Manifold.SingularChain
import Canon.Lemmas.SingularHomology.PairTools

/-!
# Singular chains of a space and of a pair

`Canon.singularChainComplex X` is the singular chain complex of a space with integer coefficients,
`TopPair.singularChainComplex` that of a pair with coefficients in any ring.  The first is the
second for the pair `(X, ∅)` and the integers: `singularChainComplexIso`, natural in the space.
-/

open CategoryTheory Limits AlgebraicTopology

namespace SharedLemmasB

noncomputable section

/-- The chains of a space are those of the space relative to its empty subspace: the projection to
the relative chains is an isomorphism. -/
theorem isIso_relativeChains (X : TopCat.{0}) :
    IsIso (cokernel.π ((TopCat.singularChainComplex ℤ).map (TopPair.incl.obj X).map)) := by
  have h : (TopCat.singularChainComplex ℤ).map (TopPair.incl.obj X).map = 0 :=
    HomologicalComplex.hom_ext _ _ fun n =>
      (isZero_singularChainComplexFunctor_X_of_isEmpty (ModuleCat.of ℤ ℤ)
        (TopCat.of PEmpty) n).eq_of_src _ _
  rw [h]
  infer_instance

/-- The singular chain complex of a space is the relative one of the pair `(X, ∅)` with integer
coefficients. -/
def singularChainComplexIso (X : Type) [TopologicalSpace X] :
    Canon.singularChainComplex X ≅
      TopPair.singularChainComplex ℤ (TopPair.incl.obj (TopCat.of X)) :=
  @asIso _ _ _ _ (cokernel.π ((TopCat.singularChainComplex ℤ).map
    (TopPair.incl.obj (TopCat.of X)).map)) (isIso_relativeChains (TopCat.of X))

/-- The isomorphism is natural: a continuous map induces the same on both sides. -/
theorem map_comp_singularChainComplexIso {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) :
    (TopCat.singularChainComplex ℤ).map (TopCat.ofHom f) ≫ (singularChainComplexIso Y).hom =
      (singularChainComplexIso X).hom ≫ cokernel.map _ _
        ((TopCat.singularChainComplex ℤ).map (TopPair.Hom.snd (TopPair.incl.map (TopCat.ofHom f))))
        ((TopCat.singularChainComplex ℤ).map (TopCat.ofHom f))
        (((TopCat.singularChainComplex ℤ).map_comp _ _).symm.trans
          ((congrArg (TopCat.singularChainComplex ℤ).map
            (TopPair.Hom.w (TopPair.incl.map (TopCat.ofHom f))).symm).trans
              ((TopCat.singularChainComplex ℤ).map_comp _ _))) :=
  (cokernel.π_desc _ _ _).symm

end

end SharedLemmasB
