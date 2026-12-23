import Canon.Lemmas.SingularHomology.NormalizedRelative
import Canon.AlgebraicTopology.RelativeHomology

/-!
# Naturality of the comparison of normalized and unnormalized relative homology of a pair

The isomorphism `TopCat.relativeSingularHomologyPairIso` between the relative singular homology
of a pair `(X, A)` computed with normalized chains in degrees `ℤ`
(`TopCat.relativeSingularHomologyFunctor`) and with all singular chains
(`AlgebraicTopology.relativeHomology`) is a composite of three isomorphisms: extension of the
degrees from `ℕ` to `ℤ`, the projection of all chains onto the normalized chains, and the
identification of the pair `(X, A)` with the pair of subsets `A ⊆ univ` of `X`.  Each of them is
induced by maps of cokernels of chain complexes and is natural for inclusions of pairs
`(X, A) → (X, B)`.

## Main results

* `HomologicalComplex.homologyCokernelExtendMapIso_hom_naturality`: the homology of the cokernel
  of the extension of a monomorphism of complexes is compared with the homology of the cokernel
  naturally in the monomorphism.
* `TopCat.relativeSingularHomologyPairIso_hom_naturality`: the comparison of the two relative
  homologies of a pair commutes with the maps induced by an inclusion of pairs.
-/

universe u

open CategoryTheory Limits

namespace CategoryTheory.Limits

/-- Two composites of maps between cokernels are equal when each map is induced by a map of the
targets and the two composites of the maps of the targets are equal. -/
theorem cokernel.comp_eq_comp_of_π_comp {C : Type*} [Category C] [HasZeroMorphisms C]
    {X₁ Y₁ X₂ Y₂ X₃ Y₃ X₄ Y₄ : C} {f₁ : X₁ ⟶ Y₁} {f₂ : X₂ ⟶ Y₂} {f₃ : X₃ ⟶ Y₃} {f₄ : X₄ ⟶ Y₄}
    [HasCokernel f₁] [HasCokernel f₂] [HasCokernel f₃] [HasCokernel f₄]
    {φ₁₂ : cokernel f₁ ⟶ cokernel f₂} {φ₂₄ : cokernel f₂ ⟶ cokernel f₄}
    {φ₁₃ : cokernel f₁ ⟶ cokernel f₃} {φ₃₄ : cokernel f₃ ⟶ cokernel f₄}
    {q₁₂ : Y₁ ⟶ Y₂} {q₂₄ : Y₂ ⟶ Y₄} {q₁₃ : Y₁ ⟶ Y₃} {q₃₄ : Y₃ ⟶ Y₄}
    (h₁₂ : cokernel.π f₁ ≫ φ₁₂ = q₁₂ ≫ cokernel.π f₂)
    (h₂₄ : cokernel.π f₂ ≫ φ₂₄ = q₂₄ ≫ cokernel.π f₄)
    (h₁₃ : cokernel.π f₁ ≫ φ₁₃ = q₁₃ ≫ cokernel.π f₃)
    (h₃₄ : cokernel.π f₃ ≫ φ₃₄ = q₃₄ ≫ cokernel.π f₄)
    (hq : q₁₂ ≫ q₂₄ = q₁₃ ≫ q₃₄) : φ₁₂ ≫ φ₂₄ = φ₁₃ ≫ φ₃₄ := by
  rw [← cancel_epi (cokernel.π f₁), reassoc_of% h₁₂, h₂₄, reassoc_of% h₁₃, h₃₄, reassoc_of% hq]

end CategoryTheory.Limits

namespace HomologicalComplex

variable {C : Type*} [Category C] [Abelian C] {ι ι' : Type*} {c : ComplexShape ι}
  {c' : ComplexShape ι'} (e : c.Embedding c') {K L K' L' : HomologicalComplex C c}
  (f : K ⟶ L) (f' : K' ⟶ L') [Mono f] [Mono f'] (a : K ⟶ K') (b : L ⟶ L')
  (w : f ≫ b = a ≫ f')

/-- The projection onto the cokernel of the extension, followed by the comparison with the
extension of the cokernel, is the extension of the projection onto the cokernel. -/
@[reassoc]
theorem cokernel_π_cokernelExtendMapIso_hom :
    cokernel.π (extendMap f e) ≫ (cokernelExtendMapIso e f).hom = extendMap (cokernel.π f) e :=
  have := (extendCokernelShortComplex_shortExact e f).epi_g
  IsColimit.comp_coconePointUniqueUpToIso_hom (cokernelIsCokernel (extendMap f e))
    (extendCokernelShortComplex_shortExact e f).exact.gIsCokernel WalkingParallelPair.one

/-- The comparison of the cokernel of the extension with the extension of the cokernel is
natural for commutative squares. -/
theorem cokernelExtendMapIso_hom_naturality :
    cokernel.map (extendMap f e) (extendMap f' e) (extendMap a e) (extendMap b e)
        (by rw [← extendMap_comp, ← extendMap_comp, w]) ≫ (cokernelExtendMapIso e f').hom =
      (cokernelExtendMapIso e f).hom ≫ extendMap (cokernel.map f f' a b w) e := by
  rw [← cancel_epi (cokernel.π (extendMap f e)), cokernel.π_desc_assoc, Category.assoc,
    cokernel_π_cokernelExtendMapIso_hom, cokernel_π_cokernelExtendMapIso_hom_assoc,
    ← extendMap_comp, ← extendMap_comp, cokernel.π_desc]

/-- The comparison of the homology of the cokernel of the extension with the homology of the
cokernel, in terms of the comparison of the cokernels. -/
theorem homologyCokernelExtendMapIso_hom {j : ι} {j' : ι'} (hj : e.f j = j') :
    (homologyCokernelExtendMapIso e f hj).hom =
      homologyMap (cokernelExtendMapIso e f).hom j' ≫ ((cokernel f).extendHomologyIso e hj).hom :=
  rfl

/-- The comparison of the homology of the cokernel of the extension with the homology of the
cokernel is natural for commutative squares. -/
theorem homologyCokernelExtendMapIso_hom_naturality {j : ι} {j' : ι'} (hj : e.f j = j') :
    homologyMap (cokernel.map (extendMap f e) (extendMap f' e) (extendMap a e) (extendMap b e)
        (by rw [← extendMap_comp, ← extendMap_comp, w])) j' ≫
        (homologyCokernelExtendMapIso e f' hj).hom =
      (homologyCokernelExtendMapIso e f hj).hom ≫ homologyMap (cokernel.map f f' a b w) j := by
  rw [homologyCokernelExtendMapIso_hom, homologyCokernelExtendMapIso_hom,
    ← homologyMap_comp_assoc, cokernelExtendMapIso_hom_naturality, homologyMap_comp_assoc,
    extendHomologyIso_hom_naturality, Category.assoc]

end HomologicalComplex

namespace TopCat

variable (R : Type u) [CommRing R]

section Square

variable {Y X Y' X' : TopCat.{u}} (f : Y ⟶ X) (f' : Y' ⟶ X') [Mono f] [Mono f'] (a : Y ⟶ Y')
  (b : X ⟶ X') (w : f ≫ b = a ≫ f') (n : ℕ)

/-- The comparison of the relative homology of normalized chains in degrees `ℤ` and in degrees
`ℕ` is natural for commutative squares of injective maps. -/
theorem relativeSingularHomologyIsoNormalizedNat_hom_naturality :
    (relativeSingularHomologyFunctor R (n : ℤ)).map
          (Arrow.homMk a b w.symm : Arrow.mk f ⟶ Arrow.mk f') ≫
        (relativeSingularHomologyIsoNormalizedNat R f' n).hom =
      (relativeSingularHomologyIsoNormalizedNat R f n).hom ≫
        HomologicalComplex.homologyMap (cokernel.map ((normalizedSingularChainFunctorNat R).map f)
          ((normalizedSingularChainFunctorNat R).map f')
          ((normalizedSingularChainFunctorNat R).map a)
          ((normalizedSingularChainFunctorNat R).map b)
          (by rw [← Functor.map_comp, ← Functor.map_comp, w])) n :=
  HomologicalComplex.homologyCokernelExtendMapIso_hom_naturality
    ComplexShape.embeddingDownNatToInt ((normalizedSingularChainFunctorNat R).map f)
    ((normalizedSingularChainFunctorNat R).map f') ((normalizedSingularChainFunctorNat R).map a)
    ((normalizedSingularChainFunctorNat R).map b)
    (by rw [← Functor.map_comp, ← Functor.map_comp, w]) (j := n) (j' := (n : ℤ)) rfl

/-- The comparison of the homology of all singular chains and of the normalized singular chains
modulo those of a subspace is natural for commutative squares of injective maps. -/
theorem homologyCokernelSingularIsoNormalized_hom_naturality :
    HomologicalComplex.homologyMap (cokernel.map ((singularChainFunctor R).map f)
          ((singularChainFunctor R).map f') ((singularChainFunctor R).map a)
          ((singularChainFunctor R).map b)
          (by rw [← Functor.map_comp, ← Functor.map_comp, w])) n ≫
        (homologyCokernelSingularIsoNormalized R f' n).hom =
      (homologyCokernelSingularIsoNormalized R f n).hom ≫
        HomologicalComplex.homologyMap (cokernel.map ((normalizedSingularChainFunctorNat R).map f)
          ((normalizedSingularChainFunctorNat R).map f')
          ((normalizedSingularChainFunctorNat R).map a)
          ((normalizedSingularChainFunctorNat R).map b)
          (by rw [← Functor.map_comp, ← Functor.map_comp, w])) n := by
  simp only [homologyCokernelSingularIsoNormalized, asIso_hom]
  rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp]
  congr 1
  apply coequalizer.hom_ext
  simp only [cokernel.map, cokernel.π_desc_assoc, cokernel.π_desc, Category.assoc]
  rw [← Category.assoc, ← Category.assoc, (toNormalizedSingularChains R).naturality b]

end Square

section Pair

variable (X : TopCat.{u}) {A B : Set X} (h : A ⊆ B)

/-- The comparison of the two forms of the singular chains of a space modulo those of a
subspace is natural for inclusions of the subspace. -/
theorem relativeChainComplexUnivIso_hom_naturality :
    AlgebraicTopology.relativeChainMap R (ContinuousMap.id X) (Set.subset_univ A)
          (Set.subset_univ B) (Set.mapsTo_univ _ _) (fun _ hx => h hx) ≫
        (relativeChainComplexUnivIso R X B).hom =
      (relativeChainComplexUnivIso R X A).hom ≫
        cokernel.map ((singularChainFunctor R).map (pair X A).hom)
          ((singularChainFunctor R).map (pair X B).hom)
          ((singularChainFunctor R).map (pairRestrict X h).left)
          ((singularChainFunctor R).map (pairRestrict X h).right)
          (by rw [← Functor.map_comp, ← Functor.map_comp]; rfl) := by
  have h1 : AlgebraicTopology.singularChainMap R
      (AlgebraicTopology.restrictPair (ContinuousMap.id X) (Set.mapsTo_univ _ (Set.univ : Set X))) =
        𝟙 _ :=
    CategoryTheory.Functor.map_id _ _
  have h2 : (singularChainFunctor R).map (pairRestrict X h).right = 𝟙 _ :=
    CategoryTheory.Functor.map_id _ _
  refine cokernel.comp_eq_comp_of_π_comp
    (f₁ := AlgebraicTopology.inclusionChainMap R Set.univ A (Set.subset_univ A))
    (f₂ := AlgebraicTopology.inclusionChainMap R Set.univ B (Set.subset_univ B))
    (f₃ := (singularChainFunctor R).map (pair X A).hom)
    (f₄ := (singularChainFunctor R).map (pair X B).hom)
    (cokernel.π_desc _ _ _) (cokernel.π_desc _ _ _) (cokernel.π_desc _ _ _)
    (cokernel.π_desc _ _ _) ?_
  rw [h1, h2, Category.id_comp]
  exact (Category.comp_id _).symm

end Pair

variable (X : TopCat.{u})

/-- The comparison `TopCat.relativeSingularHomologyPairIso` between the relative homology of
normalized chains and of all chains commutes with the maps induced by an inclusion of pairs
`(X, A) → (X, B)`, `A ⊆ B`. -/
theorem relativeSingularHomologyPairIso_hom_naturality {A B : Set X} (h : A ⊆ B) (n : ℕ) :
    (relativeSingularHomologyFunctor R (n : ℤ)).map (pairRestrict X h) ≫
        (relativeSingularHomologyPairIso R X B n).hom =
      (relativeSingularHomologyPairIso R X A n).hom ≫
        AlgebraicTopology.relativeHomology.map R (ContinuousMap.id X) (Set.subset_univ A)
          (Set.subset_univ B) (Set.mapsTo_univ _ _) (fun _ hx => h hx) n := by
  have w : (pair X A).hom ≫ (pairRestrict X h).right =
      (pairRestrict X h).left ≫ (pair X B).hom := rfl
  have e1 := relativeSingularHomologyIsoNormalizedNat_hom_naturality R (pair X A).hom
    (pair X B).hom (pairRestrict X h).left (pairRestrict X h).right w n
  have e2 := homologyCokernelSingularIsoNormalized_hom_naturality R (pair X A).hom
    (pair X B).hom (pairRestrict X h).left (pairRestrict X h).right w n
  have e3 := relativeChainComplexUnivIso_hom_naturality R X h
  have e2' := congrArg (fun t => (homologyCokernelSingularIsoNormalized R (pair X A).hom n).inv ≫
    t ≫ (homologyCokernelSingularIsoNormalized R (pair X B).hom n).inv) e2
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id, Iso.inv_hom_id_assoc] at e2'
  have e3' := congrArg (fun t => (relativeChainComplexUnivIso R X A).inv ≫
    t ≫ (relativeChainComplexUnivIso R X B).inv) e3
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id, Iso.inv_hom_id_assoc] at e3'
  change _ ≫ ((relativeSingularHomologyIsoNormalizedNat R (pair X B).hom n).hom ≫
      (homologyCokernelSingularIsoNormalized R (pair X B).hom n).inv) ≫
      HomologicalComplex.homologyMap (relativeChainComplexUnivIso R X B).inv n =
    (((relativeSingularHomologyIsoNormalizedNat R (pair X A).hom n).hom ≫
      (homologyCokernelSingularIsoNormalized R (pair X A).hom n).inv) ≫
      HomologicalComplex.homologyMap (relativeChainComplexUnivIso R X A).inv n) ≫
      HomologicalComplex.homologyMap (AlgebraicTopology.relativeChainMap R (ContinuousMap.id X)
        (Set.subset_univ A) (Set.subset_univ B) (Set.mapsTo_univ _ _) (fun _ hx => h hx)) n
  rw [Category.assoc, Category.assoc, ← HomologicalComplex.homologyMap_comp, e3',
    HomologicalComplex.homologyMap_comp, Category.assoc, reassoc_of% e2']
  exact (reassoc_of% e1) _

end TopCat
