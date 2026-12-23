import Canon.Lemmas.MainEquivalence.Kunneth.BundleElements

/-!
# Half-twisted crystals on bundles, pulled back to chains with coordinates

A functor takes the chains of Hecke actions of one group with a point of affine space over their
algebra to the chains of another group.  Over the module without labels let it be a map `q` from
bundles with a root and coordinates to bundles with a root.  Then the inverse images of half-twisted
crystals on bundles are there those along `q`.

## Main definitions

* `MainEquivalence.pointPairs a b h`: a functor of pairs of points of two prestacks.
* `MainEquivalence.coordinateRoots χ hχ α`: the bundles with roots and coordinates of chains.

## Main results

* `MainEquivalence.areNaturallyEquivalent_coordinateSheaves`
-/

universe u

open CategoryTheory AlgebraicGeometry Limits DerivedGeometry InfinityCat LanglandsStatement
  SatakeTheory ClassicalLanglands SSet
open DerivedGeometry.ClassicalPrestack (classicalPoints dgPointsMap_classicalPoints)
open LanglandsTheory.IdentityPoints (levelChains)
open SatakeTheory.MainEquivalence (prodFst prodSnd)

noncomputable section

namespace MainEquivalence

section Pairs

variable {k : Type u} [CommRing k] {A Z : ClassicalPrestack k} {C : Type*} [Category* C]
  (a : C ⥤ A.obj) (b : C ⥤ Z.obj) (h : a ⋙ A.p = b ⋙ Z.p)

/-- **A functor of pairs of points** over the same algebras. -/
def pointPairs : C ⥤ (A.prod Z).obj where
  obj c :=
    { fst := a.obj c
      snd := b.obj c
      iso := eqToIso (Functor.congr_obj h c)
      isHomLift := IsHomLift.of_fac' (𝟭 _) _ _ rfl (Functor.congr_obj h c).symm
        ((Category.id_comp _).trans (Category.id_comp _)).symm }
  map {c d} v :=
    { fst := a.map v
      snd := b.map v
      w := by
        change A.p.map (a.map v) ≫ eqToHom (Functor.congr_obj h d) =
          eqToHom (Functor.congr_obj h c) ≫ Z.p.map (b.map v)
        simpa using Functor.congr_hom h v =≫ eqToHom (Functor.congr_obj h d) }
  map_id c := ClassicalPrestack.FiberProductPoint.Hom.ext (a.map_id c) (b.map_id c)
  map_comp v w := ClassicalPrestack.FiberProductPoint.Hom.ext (a.map_comp v w) (b.map_comp v w)

end Pairs

variable {k H₁ H₂ : Type u} [Field k] [CommRing H₁] [HopfAlgebra k H₁] [CommRing H₂]
  [HopfAlgebra k H₂] [Algebra.FiniteType k H₁] [Algebra.FiniteType k H₂]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L₁ : StackLine (bunStack X (hopfGroup k H₁))} {L₂ : StackLine (bunStack X (hopfGroup k H₂))}
  (χ₁ : RatioFamily.{u, u + 1} L₁) (hχ₁ : IsDetRatio χ₁) {χ₂ : RatioFamily.{u, u + 1} L₂}
  {hχ₂ : IsDetRatio χ₂} {n : ℕ} {F : CommAlgCat.{u} k ⥤ Type u}
  (α : affineCoordinates k n ≅ F ⋙ uliftFunctor.{u + 1})

/-- **The bundles with roots and coordinates** of chains over the module without labels. -/
def coordinateRoots : (IsBunElement (globalCoordinates χ₁ hχ₁ n)).FullSubcategory ⥤
    ((squareRootGerbe L₁).prod (.ofFunctor F)).obj :=
  pointPairs (bunElementFunctor (χ₂ := χ₁) (hχ₂ := hχ₁) (b := CategoryOfElements.π _) rfl ⋙
      HeckeChain.bunRoots χ₁ hχ₁)
    ((IsBunElement _).ι ⋙ elementsPrecomp (chainAlgebra χ₁ hχ₁) _ ⋙ coordinateElements α)
    (congrArg (bunElementFunctor (b := CategoryOfElements.π _) rfl ⋙ ·) (bunRoots_proj χ₁ hχ₁))

/-- They lie over the algebras. -/
theorem coordinateRoots_proj : coordinateRoots χ₁ hχ₁ α ⋙
    ((squareRootGerbe L₁).prod (.ofFunctor F)).p = (IsBunElement _).ι ⋙ CategoryOfElements.π _ ⋙
      HeckeChain.toBase χ₁ hχ₁ ⋙ CategoryTheory.Prod.snd _ _ :=
  congrArg (bunElementFunctor (b := CategoryOfElements.π _) rfl ⋙ ·) (bunRoots_proj χ₁ hχ₁)

/-- The chains of bundles with a datum, without the datum. -/
theorem datumIdentityMap_levelChains (E : HeckeChain χ₁ hχ₁ ⥤ Type (u + 1)) :
    datumIdentityMap χ₁ hχ₁ _ ≫ levelChains χ₁ hχ₁ = levelElements E ≫
      nerveMap (bunElementFunctor (χ₂ := χ₁) (hχ₂ := hχ₁) (b := CategoryOfElements.π E) rfl) :=
  eq_of_comp_nerveMap_ι (datumIdentityMap_toChains E)

/-- The dg points of bundles with roots and coordinates are theirs. -/
theorem coordinateIdentityPoint_classicalPoints : coordinateIdentityPoint χ₁ hχ₁ α ≫
    classicalPoints _ = levelElements _ ≫ nerveMap (coordinateRoots χ₁ hχ₁ α) := by
  refine (LanglandsTheory.isPullback_pointsMap_prod (squareRootGerbe L₁) (.ofFunctor F)).hom_ext ?_ ?_
  · refine (Category.assoc _ _ _).trans ((congrArg (coordinateIdentityPoint χ₁ hχ₁ α ≫ ·)
      (dgPointsMap_classicalPoints (prodFst (squareRootGerbe L₁) (.ofFunctor F))).symm).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ classicalPoints _)
          (coordinateIdentityPoint_fst χ₁ hχ₁ α)).trans ?_)))
    exact congrArg (· ≫ nerveMap (HeckeChain.bunRoots χ₁ hχ₁))
      (datumIdentityMap_levelChains χ₁ hχ₁ _)
  · refine (Category.assoc _ _ _).trans ((congrArg (coordinateIdentityPoint χ₁ hχ₁ α ≫ ·)
      (dgPointsMap_classicalPoints (prodSnd (squareRootGerbe L₁) (.ofFunctor F))).symm).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ classicalPoints _)
          (coordinateIdentityPoint_snd χ₁ hχ₁ α)).trans ((Category.assoc _ _ _).trans
            (congrArg (pullback.snd _ _ ≫ ·) (IsPullback.lift_fst _ _ _ _))))))

variable {χ₁ hχ₁} {b : (globalCoordinates χ₁ hχ₁ n).Elements ⥤ HeckeChain χ₂ hχ₂}
  (hb : b ⋙ HeckeChain.toBase χ₂ hχ₂ = CategoryOfElements.π _ ⋙ HeckeChain.toBase χ₁ hχ₁)
  {q : ((squareRootGerbe L₁).prod (.ofFunctor F)).toBasedCategory ⥤ᵇ
    (squareRootGerbe L₂).toBasedCategory}
  (ν : coordinateRoots χ₁ hχ₁ α ⋙ q.toFunctor ⟶
    bunElementFunctor hb ⋙ HeckeChain.bunRoots χ₂ hχ₂)
  (hν : ∀ c, HEq ((squareRootGerbe L₂).p.map (ν.app c)) (𝟙 ((squareRootGerbe L₂).p.obj
    ((coordinateRoots χ₁ hχ₁ α ⋙ q.toFunctor).obj c))))
  [CharZero k]

attribute [local instance] DivisionRing.toRatAlgebra

include ν hν in
/-- **Half-twisted crystals on bundles, pulled back to chains with coordinates**, are inverse images
of crystals on bundles with roots and coordinates. -/
theorem areNaturallyEquivalent_coordinateSheaves
    (hF : InnerFibration (globalDatumSheaves.proj (globalCoordinateSpace χ₁ hχ₁ n).hom)) :
    AreNaturallyEquivalent
      (globalHeckeSheaves.ofBunSheaves χ₂ hχ₂ ≫ fibreMap
        (correspondenceFamily.pullback (moduleFamilyProj k)
          (dgPointsOverMap (globalCoordinateMap hb) (globalCoordinateMap_toAlgebras hb))
          (globalCoordinateMap_operations hb) (pullback.lift_snd _ _ _))
        (correspondenceFamily.pullback_proj (moduleFamilyProj k) _ _ _) _)
      (((halfTwisted L₂).ι ≫ Prestack.underlyingPullback (ClassicalPrestack.deRhamMap q)) ≫
        coordinateSheaves χ₁ hχ₁ α) := by
  have h := areNaturallyEquivalent_identitySections (globalCoordinateMap_operations hb)
    (pullback.lift_snd _ _ _) (dgPointsOverMap_levelElements hb)
    ((coordinateRoots_proj χ₁ hχ₁ α).trans (congrArg (fun t => (IsBunElement _).ι ⋙ t ⋙
      CategoryTheory.Prod.snd _ _) hb.symm)) ν hν (coordinateIdentityPoint_algebra χ₁ hχ₁ α)
    (coordinateIdentityPoint_classicalPoints χ₁ hχ₁ α)
  rw [← dmodPullback_eq] at h
  have := quasicategory_fibre (globalDatumSheaves.proj (globalCoordinateSpace χ₁ hχ₁ n).hom)
    (nerveEquiv.symm (HeckeActionOperad.moduleObject.{u + 1} 0))
  exact (h.comp_left (halfTwisted L₂).ι).symm

end MainEquivalence
