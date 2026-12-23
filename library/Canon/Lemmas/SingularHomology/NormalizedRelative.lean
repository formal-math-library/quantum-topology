/-
The relative singular homology of normalized chains and of all singular chains.
-/
import Canon.AlgebraicTopology.Manifold.PoincareDuality
import Canon.AlgebraicTopology.SingularChainComplex
import Canon.Lemmas.SingularHomology.CokernelExtend
import Canon.Lemmas.SingularHomology.MayerVietoris
import Mathlib.Topology.Category.TopCat.EpiMono

/-!
# Relative singular homology: normalized chains and all chains

The relative singular homology `TopCat.relativeSingularHomologyFunctor R n` of a pair is the
homology of the normalized singular chains (one generator for each nondegenerate singular
simplex, degrees in `ℤ`) of the space modulo those of the subspace.  This file compares it with
the homology of all singular chains of the space modulo those of the subspace, in the form
`AlgebraicTopology.relativeHomology` in which excision and the values for cells and for
Euclidean spaces are proved.

The projection of all chains onto the normalized chains is a natural quasi-isomorphism
(`SSet.toNormalizedChainComplex`), the chain maps of an injective map are monomorphisms for both
kinds of chains, and so the five lemma (`SingularHomology.quasiIso_cokernel_map`) gives a
quasi-isomorphism of the quotients.  Passing from degrees `ℕ` to degrees `ℤ` does not change the
homology of the quotient (`HomologicalComplex.homologyCokernelExtendMapIso`).

## Main definitions

* `TopCat.relativeSingularHomologyIso`: for an injective continuous map `f : Y → X`, the relative
  homology of `Arrow.mk f` is the homology of the singular chain complex of `X` modulo that of
  `Y`.
* `TopCat.relativeSingularHomologyPairIso`: `H_n(X, A; R)` of
  `TopCat.relativeSingularHomologyFunctor` is `AlgebraicTopology.relativeHomology R univ A _ n`.

## Main results

* `TopCat.isZero_relativeSingularHomologyFunctor_obj_pair_of_neg`: the relative homology of a
  pair vanishes in negative degrees.
-/

universe u

open CategoryTheory Limits

namespace SSet

variable {C : Type*} [Category C] [HasCoproducts.{u} C] [Preadditive C] {X Y : SSet.{u}}
  (f : X ⟶ Y) (R : C)

/-- The inclusions of the normalized chains into all chains commute with the chain maps of a
map of simplicial sets. -/
theorem normalizedChainComplexMap_comp_fromNormalizedChainComplex :
    normalizedChainComplexMap f R ≫ Y.fromNormalizedChainComplex R =
      X.fromNormalizedChainComplex R ≫ chainComplexMap f R := by
  calc normalizedChainComplexMap f R ≫ Y.fromNormalizedChainComplex R
      = X.fromNormalizedChainComplex R ≫ chainComplexMap f R ≫
          (Y.toNormalizedChainComplex R ≫ Y.fromNormalizedChainComplex R) := by
        simp only [normalizedChainComplexMap, Category.assoc]
    _ = X.fromNormalizedChainComplex R ≫
          (X.toNormalizedChainComplex R ≫ X.fromNormalizedChainComplex R) ≫
            chainComplexMap f R := by
        rw [toNormalizedChainComplex_fromNormalizedChainComplex,
          toNormalizedChainComplex_fromNormalizedChainComplex, chainComplexMap_PInfty]
    _ = X.fromNormalizedChainComplex R ≫ chainComplexMap f R := by
        rw [Category.assoc, fromNormalizedChainComplex_toNormalizedChainComplex_assoc]

end SSet

namespace TopCat

variable (R : Type u) [CommRing R]

/-- The singular chain complex functor of Mathlib with coefficients in the ring `R`. -/
noncomputable abbrev singularChainFunctor : TopCat.{u} ⥤ ChainComplex (ModuleCat.{u} R) ℕ :=
  (AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{u} R)).obj (ModuleCat.of R R)

/-- The normalized singular chain complex functor, in degrees `n : ℕ`. -/
noncomputable abbrev normalizedSingularChainFunctorNat :
    TopCat.{u} ⥤ ChainComplex (ModuleCat.{u} R) ℕ :=
  toSSet ⋙ SSet.normalizedChainComplexFunctorObj (ModuleCat.of R R)

/-- The projection of all singular chains onto the normalized singular chains, a natural
transformation. -/
noncomputable def toNormalizedSingularChains :
    singularChainFunctor R ⟶ normalizedSingularChainFunctorNat R :=
  Functor.whiskerLeft toSSet (SSet.toNormalizedChainComplexNatTrans (ModuleCat.of R R))

/-- The projection onto the normalized singular chains is a quasi-isomorphism. -/
instance quasiIso_toNormalizedSingularChains_app (X : TopCat.{u}) :
    QuasiIso ((toNormalizedSingularChains R).app X) :=
  inferInstanceAs (QuasiIso ((toSSet.obj X).toNormalizedChainComplex (ModuleCat.of R R)))

variable {R} in
/-- The normalized singular chain map of an injective continuous map is a monomorphism. -/
instance mono_normalizedSingularChainFunctorNat_map {Y X : TopCat.{u}} (f : Y ⟶ X) [Mono f] :
    Mono ((normalizedSingularChainFunctorNat R).map f) := by
  have h : (normalizedSingularChainFunctorNat R).map f ≫
      (toSSet.obj X).fromNormalizedChainComplex (ModuleCat.of R R) =
      (toSSet.obj Y).fromNormalizedChainComplex (ModuleCat.of R R) ≫
        (singularChainFunctor R).map f :=
    SSet.normalizedChainComplexMap_comp_fromNormalizedChainComplex (toSSet.map f)
      (ModuleCat.of R R)
  have hm : Mono ((normalizedSingularChainFunctorNat R).map f ≫
      (toSSet.obj X).fromNormalizedChainComplex (ModuleCat.of R R)) := by
    rw [h]
    have h1 : Mono ((singularChainFunctor R).map f) :=
      ((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{u} R)).obj
        (ModuleCat.of R R)).map_mono f
    have h2 : IsSplitMono ((toSSet.obj Y).fromNormalizedChainComplex (ModuleCat.of R R)) :=
      inferInstance
    have h3 : Mono ((toSSet.obj Y).fromNormalizedChainComplex (ModuleCat.of R R)) :=
      IsSplitMono.mono _
    exact @mono_comp _ _ _ _ _ _ h3 _ h1
  exact mono_of_mono _ ((toSSet.obj X).fromNormalizedChainComplex (ModuleCat.of R R))

section Iso

variable {Y X : TopCat.{u}} (f : Y ⟶ X) [Mono f] (n : ℕ)

/-- The relative singular homology of normalized chains in a degree `n : ℕ` is the homology of
the quotient of the normalized chain complexes in degrees `ℕ`. -/
noncomputable def relativeSingularHomologyIsoNormalizedNat :
    (relativeSingularHomologyFunctor R (n : ℤ)).obj (Arrow.mk f) ≅
      (cokernel ((normalizedSingularChainFunctorNat R).map f)).homology n :=
  HomologicalComplex.homologyCokernelExtendMapIso ComplexShape.embeddingDownNatToInt
    ((normalizedSingularChainFunctorNat R).map f) (j := n) (j' := (n : ℤ)) rfl

/-- The projection onto the normalized chains induces an isomorphism from the homology of all
singular chains of `X` modulo those of `Y` to the homology of the normalized chains of `X`
modulo those of `Y`. -/
noncomputable def homologyCokernelSingularIsoNormalized :
    (cokernel ((singularChainFunctor R).map f)).homology n ≅
      (cokernel ((normalizedSingularChainFunctorNat R).map f)).homology n :=
  have : Mono ((singularChainFunctor R).map f) :=
    ((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{u} R)).obj
      (ModuleCat.of R R)).map_mono f
  have := SingularHomology.quasiIso_cokernel_map ((singularChainFunctor R).map f)
    ((normalizedSingularChainFunctorNat R).map f) ((toNormalizedSingularChains R).app Y)
    ((toNormalizedSingularChains R).app X) ((toNormalizedSingularChains R).naturality f)
    inferInstance inferInstance
  asIso (HomologicalComplex.homologyMap (cokernel.map ((singularChainFunctor R).map f)
    ((normalizedSingularChainFunctorNat R).map f) ((toNormalizedSingularChains R).app Y)
    ((toNormalizedSingularChains R).app X) ((toNormalizedSingularChains R).naturality f)) n)

/-- **Normalized and unnormalized relative homology agree.**  For an injective continuous map
`f : Y → X`, the relative singular homology `H_n(X, Y; R)` of normalized chains is the homology
of the singular chain complex of `X` modulo that of `Y`. -/
noncomputable def relativeSingularHomologyIso :
    (relativeSingularHomologyFunctor R (n : ℤ)).obj (Arrow.mk f) ≅
      (cokernel ((singularChainFunctor R).map f)).homology n :=
  relativeSingularHomologyIsoNormalizedNat R f n ≪≫
    (homologyCokernelSingularIsoNormalized R f n).symm

end Iso

section Pair

variable (X : TopCat.{u}) (A : Set X)

/-- The inclusion of a subspace is a monomorphism of topological spaces. -/
instance mono_pair_hom : Mono (pair X A).hom :=
  (TopCat.mono_iff_injective _).2 Subtype.val_injective

/-- The singular chain complex functors with coefficients in `ULift R` and in `R` are
isomorphic. -/
noncomputable def singularChainFunctorULiftIso :
    (AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{u} R)).obj
        (ModuleCat.of R (ULift.{u} R)) ≅ singularChainFunctor R :=
  (AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{u} R)).mapIso
    (ULift.moduleEquiv.toModuleIso : ModuleCat.of R (ULift.{u} R) ≅ ModuleCat.of R R)

/-- The singular chains of `X` modulo those of a subspace `A`, in the form of
`AlgebraicTopology.relativeChainComplex` for the subsets `A ⊆ univ` of `X` and in the form of a
cokernel for the pair `(X, A)`. -/
noncomputable def relativeChainComplexUnivIso :
    AlgebraicTopology.relativeChainComplex R (Set.univ : Set X) A (Set.subset_univ A) ≅
      cokernel ((singularChainFunctor R).map (pair X A).hom) :=
  cokernel.mapIso _ _ ((singularChainFunctorULiftIso R).app (of A))
    ((singularChainFunctorULiftIso R).app (of (Set.univ : Set X)) ≪≫
      (singularChainFunctor R).mapIso (isoOfHomeo (Homeomorph.Set.univ X)))
    (by
      rw [Iso.trans_hom, Iso.app_hom, Iso.app_hom, Functor.mapIso_hom, ← Category.assoc]
      erw [(singularChainFunctorULiftIso R).hom.naturality]
      rw [Category.assoc, ← Functor.map_comp]
      rfl)

/-- **The relative singular homology of a pair, of normalized chains and of all chains.**  The
relative singular homology `H_n(X, A; R)` of `TopCat.relativeSingularHomologyFunctor`, the
homology of the normalized chains of `X` modulo those of `A`, is the relative singular homology
`AlgebraicTopology.relativeHomology` of the subsets `A ⊆ univ` of `X`, the homology of all
singular chains of `X` modulo those of `A`. -/
noncomputable def relativeSingularHomologyPairIso (n : ℕ) :
    (relativeSingularHomologyFunctor R (n : ℤ)).obj (pair X A) ≅
      AlgebraicTopology.relativeHomology R (Set.univ : Set X) A (Set.subset_univ A) n :=
  relativeSingularHomologyIso R (pair X A).hom n ≪≫
    (HomologicalComplex.homologyFunctor _ _ n).mapIso (relativeChainComplexUnivIso R X A).symm

/-- The relative singular homology of a pair vanishes in negative degrees. -/
theorem isZero_relativeSingularHomologyFunctor_obj_pair_of_neg {n : ℤ} (hn : n < 0) :
    IsZero ((relativeSingularHomologyFunctor R n).obj (pair X A)) :=
  ShortComplex.isZero_homology_of_isZero_X₂ _
    (HomologicalComplex.isZero_cokernel_extendMap_X ComplexShape.embeddingDownNatToInt
      ((normalizedSingularChainFunctorNat R).map (pair X A).hom) n fun i hi => by
        have h : (i : ℤ) = n := hi
        omega)

end Pair

end TopCat
