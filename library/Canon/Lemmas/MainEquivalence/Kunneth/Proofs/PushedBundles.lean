import Canon.Lemmas.InfinityCat.AdjunctionTransport
import Canon.Lemmas.InfinityCat.RelativeAdjoint.FibreRestriction
import Canon.Lemmas.LanglandsSpectral.HK.CommutingSquares
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.CoordinateFamily
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.CoordinateSheaves
import Canon.Lemmas.MainEquivalence.Kunneth.Proofs.CoordinatePush
import Canon.Lemmas.MainEquivalence.VacuumUnique.Proofs.MapsAlong
import Canon.Lemmas.SatakeTheory.Tori.Scalars.FullTransports

/-!
# Direct images of sheaves on bundles with a point of affine space

Over the module without labels, the sheaves on chains of Hecke actions with a point of affine space
are those on the product of the gerbe of roots with affine space.  The right adjoint of pullback to
these chains is there the direct image along the projection.  So it gives the maps along the
projection from a sheaf on affine space.

## Main results

* `MainEquivalence.isEquivalence_bunSheaves`: crystals on the gerbe of roots.
* `MainEquivalence.areNaturallyEquivalent_push_coordinateSheaves`: direct images.
* `MainEquivalence.areNaturallyEquivalentOver_fromBunSheaves_push`: maps of automorphic families.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat LanglandsStatement SatakeTheory CartesianMonoidalCategory ClassicalLanglands SSet
  LanglandsTheory LanglandsSpectral
open DerivedGeometry.ClassicalPrestack (deRhamMap dmodPullback)
open DerivedGeometry.Prestack (underlyingPullback)
open SatakeTheory.MainEquivalence (prodFst prodSnd)
open MainEquivalence.VacuumUnique

noncomputable section

namespace MainEquivalence

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (hH : HopfAlgebra.IsReductive k H) {L : StackLine (bunStack X (hopfGroup k H))}

/-- Crystals on the gerbe of roots, over the module without labels. -/
abbrev bunSheaves (χ : RatioFamily.{u, u + 1} L) (hχ : IsDetRatio χ) :
    (Prestack.QCoh (squareRootGerbe L).deRham : SSet.{u + 1}) ⟶
      fibre (correspondenceFamily.proj (globalOperations χ hχ) (pullback.snd _ _)
        (moduleFamilyProj k)) (nerveEquiv.symm (HeckeActionOperad.moduleObject.{u + 1} 0)) :=
  correspondenceFamily.sectionsToFibre eq_bunPosition.{u} (globalOperations χ hχ)
    (pullback.snd _ _) (moduleFamilyProj k) (Prestack.dgPoints.algebra (squareRootGerbe L).deRham)
    (bunIdentityPoint χ hχ) (bunIdentityPoint_algebra χ hχ)

include hH

/-- **Crystals on the gerbe of roots** are all sheaves over the module without labels. -/
theorem isEquivalence_bunSheaves (χ : RatioFamily.{u, u + 1} L) (hχ : IsDetRatio χ) :
    IsEquivalence (bunSheaves χ hχ) := by
  have := LanglandsSpectral.quasicategory_moduleBase k
  have hp := isCoCartesianFibration_moduleFamilyProj k
  have := (isCoCartesianFibration_globalHeckeSheaves hH χ hχ).1
  have : Quasicategory (LanglandsSpectral.tupleFibre (globalOperations χ hχ) (pullback.snd _ _)
      (moduleFamilyProj k) (ComposableArrows.mk₀ (HeckeActionOperad.moduleObject.{u + 1} 0))) :=
    quasicategory_fibre (correspondenceFamily.proj (globalOperations χ hχ) (pullback.snd _ _)
      (moduleFamilyProj k)) _
  exact LevelFibre.isEquivalence_sectionsToFibre eq_bunPosition.{u} (globalOperations χ hχ)
    (pullback.snd _ _) (moduleFamilyProj k) _ _ (bunIdentityPoint_algebra χ hχ) hp
      (MarkedPair.descends_of_isEquivalence hp _ (isEquivalence_bunIdentityPoint hH χ hχ).1)

variable {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ} {n : ℕ} {F : CommAlgCat.{u} k ⥤ Type u}
  (α : affineCoordinates k n ≅ F ⋙ CategoryTheory.uliftFunctor.{u + 1})
  [hE : SSet.Quasicategory (globalHeckeSheaves χ hχ)]
  [hE' : SSet.Quasicategory (coordinateFamily χ hχ n)]
  {G : (⟨coordinateFamily χ hχ n, hE'⟩ : SSet.QCat.{u + 1}) ⟶ ⟨globalHeckeSheaves χ hχ, hE⟩}
  (adj : InfinityCat.Adjunction (ObjectProperty.homMk
    (globalDatumSheaves.fromChains (globalCoordinateSpace χ hχ n).hom)) G)
  (hadj : adj.IsOver (correspondenceFamily.proj (globalOperations χ hχ) (pullback.snd _ _)
    (moduleFamilyProj k)) (globalDatumSheaves.proj (globalCoordinateSpace χ hχ n).hom))

/-- **The direct image of sheaves on bundles with roots and coordinates** is that along the
projection. -/
theorem exists_adjunction_prodFst : ∃ R :
      sheafQCat ((squareRootGerbe L).prod (.ofFunctor F)).deRham ⟶
        sheafQCat (squareRootGerbe L).deRham,
    Nonempty (InfinityCat.Adjunction (sheafArrow (underlyingPullback
      (deRhamMap (prodFst (squareRootGerbe L) (.ofFunctor F))))) R) ∧
    AreNaturallyEquivalent (R.hom ≫ bunSheaves χ hχ)
      (coordinateSheaves χ hχ α ≫ fibreMap G.hom hadj.2.1 _) := by
  have hg := isAlgebraDatum_globalCoordinateSpace χ hχ n
  have := (isCoCartesianFibration_globalHeckeSheaves hH χ hχ).1
  have := (hg.isCoCartesianFibration hH).1
  let s : (nerve HeckeActionOperad.{u + 1}) _⦋0⦌ :=
    nerveEquiv.symm (HeckeActionOperad.moduleObject.{u + 1} 0)
  have q₁ : Quasicategory (fibre (correspondenceFamily.proj (globalOperations χ hχ)
      (pullback.snd _ _) (moduleFamilyProj k)) s : SSet.{u + 1}) := quasicategory_fibre _ _
  have q₂ : Quasicategory (fibre (globalDatumSheaves.proj (globalCoordinateSpace χ hχ n).hom) s :
      SSet.{u + 1}) := quasicategory_fibre _ _
  obtain ⟨a⟩ := nonempty_adjunction_fibreMap hadj.1 hadj.2.1 adj hadj.2.2.1 hadj.2.2.2.1
    hadj.2.2.2.2.1 hadj.2.2.2.2.2 s
  exact exists_rightAdjoint_square (sheafArrow (underlyingPullback
    (deRhamMap (prodFst (squareRootGerbe L) (.ofFunctor F))))) a
    (ΦC := (ObjectProperty.homMk (bunSheaves χ hχ) : sheafQCat _ ⟶ ⟨_, q₁⟩))
    (ΦD := (ObjectProperty.homMk (coordinateSheaves χ hχ α) : sheafQCat _ ⟶ ⟨_, q₂⟩))
    (isEquivalence_bunSheaves hH χ hχ) (isEquivalence_coordinateSheaves hH χ hχ α)
    (sectionsToFibre_fromChains χ hχ α ▸ areNaturallyEquivalent_refl _)

/-- **Maps along the projection from a sheaf** are direct images. -/
theorem areNaturallyEquivalent_push_coordinateSheaves {Y : SSet.{u + 1}}
    {x y : (Prestack.QCoh ((squareRootGerbe L).prod (.ofFunctor F)).deRham : SSet.{u + 1}) _⦋0⦌}
    (hxy : IsTensorWith x (SSet.const y : Δ[0] ⟶ _) (SSet.const (Prestack.structureSheaf _)))
    {Q T : Y ⟶ Prestack.QCoh ((squareRootGerbe L).prod (.ofFunctor F)).deRham}
    {c : Y ⟶ Prestack.QCoh (squareRootGerbe L).deRham}
    (hc : IsMapsAlong (deRhamMap (prodFst (squareRootGerbe L) (.ofFunctor F))) y Q c)
    (hT : IsTensorWith x Q T) :
    AreNaturallyEquivalent (T ≫ coordinateSheaves χ hχ α ≫ fibreMap G.hom hadj.2.1 _)
      (c ≫ bunSheaves χ hχ) := by
  have := quasicategory_dgAlgebra k
  have hW := Prestack.isSymmetricMonoidal_qcohProj (isCoCartesianFamily_moduleFamilyProj k)
    ((squareRootGerbe L).prod (.ofFunctor F)).deRham
  obtain ⟨R, ⟨a⟩, hR⟩ := exists_adjunction_prodFst hH α adj hadj
  obtain ⟨Ψ, hΨ, hc⟩ := hc
  obtain ⟨V, hV⟩ := exists_isTensorWith hW x (𝟙 _)
  obtain ⟨b⟩ := nonempty_adjunction_tensor a hxy hΨ hV
  have h₁ : AreNaturallyEquivalent (Q ≫ V) T := (isTensorWith_comp hV Q).unique hW hT
    (areNaturallyEquivalent_refl _) (areNaturallyEquivalent_refl _)
  have := (isCoCartesianFibration_globalHeckeSheaves hH χ hχ).1
  have : Quasicategory (fibre (correspondenceFamily.proj (globalOperations χ hχ)
      (pullback.snd _ _) (moduleFamilyProj k))
        (nerveEquiv.symm (HeckeActionOperad.moduleObject.{u + 1} 0)) : SSet.{u + 1}) :=
    quasicategory_fibre _ _
  have h₂ := ((isRightAdjointOn_iff b Q c).1 hc).comp_right (bunSheaves χ hχ)
  have h₃ := hR.comp_left (Q ≫ V)
  exact (h₁.symm.comp_right _).trans (h₃.symm.trans h₂.symm)

/-- The same for a sheaf on affine space. -/
theorem areNaturallyEquivalent_coordinateSheaves_push
    {x y : (Prestack.QCoh (ClassicalPrestack.ofFunctor F).deRham : SSet.{u + 1}) _⦋0⦌}
    (hxy : IsTensorWith x (SSet.const y :
        Δ[0] ⟶ Prestack.QCoh (ClassicalPrestack.ofFunctor F).deRham)
      (SSet.const (Prestack.structureSheaf _))) {Y : SSet.{u + 1}}
    {Q T : Y ⟶ Prestack.QCoh ((squareRootGerbe L).prod (.ofFunctor F)).deRham}
    (hT : IsTensorWith ((dmodPullback (prodSnd (squareRootGerbe L) (.ofFunctor F))).app _ x) Q T)
    {c : Y ⟶ Prestack.QCoh (squareRootGerbe L).deRham}
    (hc : IsMapsAlong (deRhamMap (prodFst (squareRootGerbe L) (.ofFunctor F)))
      ((underlyingPullback (deRhamMap (prodSnd (squareRootGerbe L) (.ofFunctor F)))).app _ y) Q c) :
    AreNaturallyEquivalent (T ≫ coordinateSheaves χ hχ α ≫ fibreMap G.hom hadj.2.1 _)
      (c ≫ bunSheaves χ hχ) :=
  areNaturallyEquivalent_push_coordinateSheaves hH α adj hadj (isTensorWith_pullback_unit hxy
    (deRhamMap (prodSnd (squareRootGerbe L) (.ofFunctor F)))) hc hT

include adj hadj in
/-- **The value on bundles of maps of families**: let `t` be pullback to chains with a point of
affine space and the product with a sheaf there.  Followed by the direct image it gives the maps
along the projection from the inverse of this sheaf. -/
theorem areNaturallyEquivalentOver_fromBunSheaves_push {H₀ : Type u} [CommRing H₀]
    [HopfAlgebra k H₀] [Algebra.FiniteType k H₀] {L₀ : StackLine (bunStack X (hopfGroup k H₀))}
    {χ₀ : RatioFamily.{u, u + 1} L₀} {hχ₀ : IsDetRatio χ₀}
    {x y : (Prestack.QCoh (ClassicalPrestack.ofFunctor F).deRham : SSet.{u + 1}) _⦋0⦌}
    (hxy : IsTensorWith x (SSet.const y :
        Δ[0] ⟶ Prestack.QCoh (ClassicalPrestack.ofFunctor F).deRham)
      (SSet.const (Prestack.structureSheaf _)))
    {t : globalHeckeSheaves χ₀ hχ₀ ⟶ coordinateFamily χ hχ n}
    (ht : t ≫ globalDatumSheaves.proj _ = correspondenceFamily.proj _ _ _)
    {Q T : (halfTwisted L₀ : SSet.{u + 1}) ⟶
      Prestack.QCoh ((squareRootGerbe L).prod (.ofFunctor F)).deRham}
    (hT : IsTensorWith ((dmodPullback (prodSnd (squareRootGerbe L) (.ofFunctor F))).app _ x) Q T)
    (htT : AreNaturallyEquivalent (globalHeckeSheaves.ofBunSheaves χ₀ hχ₀ ≫ fibreMap t ht _)
      (T ≫ coordinateSheaves χ hχ α))
    {κ : (halfTwisted L₀ : SSet.{u + 1}) ⟶ halfTwisted L}
    (hκ : IsMapsAlong (deRhamMap (prodFst (squareRootGerbe L) (.ofFunctor F)))
      ((underlyingPullback (deRhamMap (prodSnd (squareRootGerbe L) (.ofFunctor F)))).app _ y) Q
        (κ ≫ (halfTwisted L).ι))
    {Z : SSet.{u + 1}} {f : Z ⟶ globalAutomorphicFamily χ₀ hχ₀}
    {Ξ : Z ⟶ (globalAutomorphicFamily χ hχ : SSet.{u + 1})}
    (hΞ : Ξ ≫ (globalAutomorphicFamily χ hχ).ι =
      f ≫ (globalAutomorphicFamily χ₀ hχ₀).ι ≫ t ≫ G.hom)
    {j : (halfTwisted L₀ : SSet.{u + 1}) ⟶ Z}
    (hj : j ≫ f = globalAutomorphicFamily.fromBunSheaves χ₀ hχ₀ ≫ (fibre _ _).ι) :
    AreNaturallyEquivalentOver (globalAutomorphicFamily.proj χ hχ) (j ≫ Ξ)
      (κ ≫ globalAutomorphicFamily.fromBunSheaves χ hχ ≫ (fibre _ _).ι) := by
  have := (isCoCartesianFibration_globalHeckeSheaves hH χ hχ).1
  have : Quasicategory (fibre (correspondenceFamily.proj (globalOperations χ hχ)
      (pullback.snd _ _) (moduleFamilyProj k))
        (nerveEquiv.symm (HeckeActionOperad.moduleObject.{u + 1} 0)) : SSet.{u + 1}) :=
    quasicategory_fibre _ _
  have h := (htT.comp_right (fibreMap G.hom hadj.2.1 _)).trans
    (areNaturallyEquivalent_coordinateSheaves_push hH α adj hadj hxy hT hκ)
  have h' := areNaturallyEquivalentOver_ι_of_areNaturallyEquivalent h
  have e₁ : (j ≫ Ξ) ≫ (globalAutomorphicFamily χ hχ).ι =
      ((globalHeckeSheaves.ofBunSheaves χ₀ hχ₀ ≫ fibreMap t ht _) ≫ fibreMap G.hom hadj.2.1 _) ≫
        (fibre _ _).ι := by
    refine (Category.assoc _ _ _).trans ((j ≫= hΞ).trans ((Category.assoc _ _ _).symm.trans
      ((hj =≫ _).trans ?_)))
    refine Eq.symm ((Category.assoc _ _ _).trans ((_ ≫= Subcomplex.lift_ι _ _).trans
      ((Category.assoc _ _ _).symm.trans ((((Category.assoc _ _ _).trans
        (_ ≫= Subcomplex.lift_ι _ _)) =≫ _).trans ?_))))
    rfl
  exact areNaturallyEquivalentOver_fullSubfamily (e₁.symm ▸ h')

end MainEquivalence

end
