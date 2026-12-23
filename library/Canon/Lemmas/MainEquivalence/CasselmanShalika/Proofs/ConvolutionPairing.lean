import Canon.Lemmas.MainEquivalence.CasselmanShalika.Proofs.TranslatedKernels
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Composition.Proofs.LoopUniversal
import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.SheafWeights

/-!
# Convolution in the pairing of crystals on the affine Grassmannian

Pairing with a convolution is pairing with the other factor after the transposed convolution.
Convolutions with two objects of the Satake category compose to the convolution with their product.

## Main results

* `SatakeTheory.MainEquivalence.exists_satakeArrow`: products of objects of the Satake category.
* `SatakeTheory.MainEquivalence.IsConvolution.comp`: composites of transposed convolutions.
* `SatakeTheory.MainEquivalence.nonempty_transpose_iso`: transposed functors in the pairing.
* `SatakeTheory.MainEquivalence.nonempty_pairing_iso`: convolution in the pairing.
-/

noncomputable section

universe w u

open CategoryTheory MonoidalCategory DerivedGeometry LanglandsSpectral HopfAlgebra AlgebraicGeometry
  SatakeTheory.OneLabel LanglandsStatement LanglandsTheory
open ClassicalLanglands (pushforwardDModule)
open DerivedGeometry.ClassicalPrestack (deRhamMap toFinal)
open DerivedGeometry.Prestack (QCoh pullbackClass sheafClass)
open LanglandsTheory.CrystalPoint (isSeparated_of_fullSubcategory schemePrestack
  smooth_of_fullSubcategory)

namespace SatakeTheory.MainEquivalence

attribute [local instance low] CategoryTheory.instHasWeakSheafifyOfHasSheafify
attribute [local instance] smooth_of_fullSubcategory isSeparated_of_fullSubcategory

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)
  {Φ Φ' Ψ : sheafColours (framedChains k H 1).deRham ⥤ sheafColours (framedChains k H 1).deRham}
  {W : sheafColours (framedChains k H 1).deRham} {F F' : sheafColours (framedChains k H 1).deRham ⥤
    sheafColours (ClassicalPrestack.base k).deRham}

include hH

/-- **The kernel of a composite** of functors to the first of two points. -/
theorem hasKernel_transpose {S S' S'' : sheafColours (loopPrestack k H (Fin 2)).deRham}
    {κ : (colourPullback (deRhamMap (bundlePair k H (0 : Fin 3) 1))).obj S ⊗
      (colourPullback (deRhamMap (bundlePair k H (1 : Fin 3) 2))).obj S' ⟶
        (colourPullback (deRhamMap (bundlePair k H (0 : Fin 3) 2))).obj S''}
    (hκ : (colourPullback (deRhamMap (bundlePair k H (0 : Fin 3) 2))).IsUniversalArrowTo κ)
    (hΦ : HasKernel (deRhamMap (framedRestrict k H ![(1 : Fin 2)]))
      (deRhamMap (framedRestrict k H ![(0 : Fin 2)]))
      ((colourPullback (deRhamMap (lastPair k H))).obj S') Φ)
    (hΨ : HasKernel (deRhamMap (framedRestrict k H ![(1 : Fin 2)]))
      (deRhamMap (framedRestrict k H ![(0 : Fin 2)]))
      ((colourPullback (deRhamMap (lastPair k H))).obj S) Ψ) :
    HasKernel (deRhamMap (framedRestrict k H ![(1 : Fin 2)]))
      (deRhamMap (framedRestrict k H ![(0 : Fin 2)]))
      ((colourPullback (deRhamMap (lastPair k H))).obj S'') (Φ ⋙ Ψ) := by
  have := hH.1
  have : Algebra.FiniteType k H := inferInstance
  obtain ⟨κ', hκ'⟩ := exists_convolutionArrow hH hκ
  have w {f g : Fin 2 → Fin 3} {a b : Fin 1 → Fin 2} (h : f (a 0) = g (b 0)) :
      deRhamMap (framedRestrict k H f) ≫ deRhamMap (framedRestrict k H a) =
        deRhamMap (framedRestrict k H g) ≫ deRhamMap (framedRestrict k H b) := by
    rw [← deRhamMap_comp', ← deRhamMap_comp', framedRestrict_comp_framedRestrict h]
  exact HasKernel.comp (m := deRhamMap (framedRestrict k H ![(0 : Fin 3), 2])) hΦ hΨ
    (isUniversallyLeftAdjointable_framedRestrict hH _ (finSuccEquiv'_symm_comp_some 1) 0)
    (ClassicalPrestack.leftFibrations_points_deRhamMap _
      (leftFibrations_framedRestrict _ (finSuccEquiv'_symm_comp_some 1)))
    (ClassicalPrestack.isPullback_points_deRhamMap isPullback_framedRestrict (w rfl)) (w rfl)
    (w rfl) (isUniversallyLeftAdjointable_framedRestrict hH threePlaces threePlaces_comp_some 0)
    ((Functor.IsUniversalArrowTo.precomp_iff (β_ _ _).hom _).2 hκ')

/-- **A functor with a kernel moves to the other side of the pairing** as its transpose. -/
theorem nonempty_transpose_iso {S : sheafColours (framedChains k H 2).deRham}
    (hΦ : HasKernel (deRhamMap (framedRestrict k H ![(1 : Fin 2)]))
      (deRhamMap (framedRestrict k H ![(0 : Fin 2)])) S Φ)
    (hΦ' : HasKernel (deRhamMap (framedRestrict k H ![(0 : Fin 2)]))
      (deRhamMap (framedRestrict k H ![(1 : Fin 2)])) S Φ')
    (hF : HasKernel (𝟙 _) (deRhamMap (toFinal _)) W F)
    (hF' : HasKernel (𝟙 _) (deRhamMap (toFinal _)) (Φ'.obj W) F') : Nonempty (Φ ⋙ F ≅ F') := by
  have := hH.1
  have : Algebra.FiniteType k H := inferInstance
  obtain ⟨η, hη⟩ := hΦ'
  have (X : Prestack k) : IsIso (𝟙 X : X ⟶ X).hom.left := inferInstanceAs (IsIso (𝟙 X.obj.left))
  have w : deRhamMap (framedRestrict k H ![(0 : Fin 2)]) ≫ deRhamMap (toFinal _) =
      deRhamMap (framedRestrict k H ![(1 : Fin 2)]) ≫ deRhamMap (toFinal _) := by
    have h : (framedRestrict k H ![(0 : Fin 2)]).comp (toFinal _) =
      (framedRestrict k H ![(1 : Fin 2)]).comp (toFinal _) := rfl
    rw [deRhamMap_comp_eq, h, deRhamMap_comp_eq]
  let e : (colourPullback (𝟙 _)).obj S ⊗
      (colourPullback (deRhamMap (framedRestrict k H ![(0 : Fin 2)]))).obj W ≅
        (colourPullback (deRhamMap (framedRestrict k H ![(0 : Fin 2)]))).obj W ⊗ S :=
    whiskerRightIso (eqToIso (colourPullback_id_obj S)) _ ≪≫ β_ _ _
  have h : HasKernel (𝟙 _) (deRhamMap (toFinal _)) (Φ'.obj W) (Φ ⋙ F) :=
    HasKernel.comp (p₁ := 𝟙 _) (p₂ := deRhamMap (framedRestrict k H ![(0 : Fin 2)]))
      (m := deRhamMap (framedRestrict k H ![(1 : Fin 2)])) (κ := e.hom ≫ η.app W) hΦ hF
      (isUniversallyLeftAdjointable_framedRestrict hH _ (finSuccEquiv'_symm_comp_some 1) 0)
      (ClassicalPrestack.leftFibrations_points_deRhamMap _
        (leftFibrations_framedRestrict _ (finSuccEquiv'_symm_comp_some 1)))
      (IsPullback.of_horiz_isIso ⟨rfl⟩) ((Category.id_comp _).trans (Category.comp_id _).symm)
      w (isUniversallyLeftAdjointable_framedRestrict hH _ (finSuccEquiv'_symm_comp_some 0) 0)
      ((Functor.IsUniversalArrowTo.precomp_iff e.hom _).2 (hη W))
  exact h.nonempty_iso (Iso.refl _) hF'

variable {ρ : MatrixRealisation k H} {X : Type u} [AddCommGroup X] [Module.Free ℤ X]
  [Module.Finite ℤ X] {P : BorelTorus k H X}
  [∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, HasDerivedCategory.{w} (DModule Y.obj)]
  {E : ∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, DerivedCategory (DModule Y.obj) ⥤
    SSet.hoFunctor.obj (QCoh (schemePrestack Y.obj).deRham : SSet.{u + 1})}
  (hE : ∀ Y, IsCrystalComparison Y (E Y))
  {hP : ∀ N M, ρ.IsSatakeModule P N M →
      ρ.IsSatakeModule P (N + 1) ((pushforwardDModule (ρ.ambientInclusion N k)).obj M)}
  {L : LatticeCrystals ρ (P := ρ.IsSatakeModule P)
    (F := fun N => pushforwardDModule (ρ.ambientInclusion N k)) hP}
  (hLE : L.crystal = levelCrystal ρ P E) [MonoidalCategory (ρ.SatakeCategory P)]
  {U V : ρ.SatakeCategory P} (hVU : HasUniversalProduct L V U)

include hE hLE hVU

/-- **The crystal of a product** of two objects of the Satake category is the direct image of the
product of their crystals on chains of three bundles. -/
theorem exists_satakeArrow :
    ∃ κ : (colourPullback (deRhamMap (bundlePair k H (0 : Fin 3) 1))).obj
          ((toSheafColours _).obj ((satakeCrystal L).obj V)) ⊗
        (colourPullback (deRhamMap (bundlePair k H (1 : Fin 3) 2))).obj
          ((toSheafColours _).obj ((satakeCrystal L).obj U)) ⟶
        (colourPullback (deRhamMap (bundlePair k H (0 : Fin 3) 2))).obj
          ((toSheafColours _).obj ((satakeCrystal L).obj (V ⊗ U))),
      (colourPullback (deRhamMap (bundlePair k H (0 : Fin 3) 2))).IsUniversalArrowTo κ := by
  have := hH.1
  have : Algebra.FiniteType k H := inferInstance
  obtain ⟨x, hx⟩ := Prestack.exists_sheafClass_eq
    (pullbackClass (deRhamMap (bundlePair k H (0 : Fin 3) 1))
        (sheafClass ((satakeCrystal L).obj V).as.as) *
      pullbackClass (deRhamMap (bundlePair k H (1 : Fin 3) 2))
        (sheafClass ((satakeCrystal L).obj U).as.as))
  obtain ⟨η, hη⟩ := exists_universalArrow_of_hasUniversalProduct hH hE hLE hVU
    (K := SSet.hoObj x) hx
  obtain ⟨i⟩ : Nonempty ((colourPullback (deRhamMap (bundlePair k H (0 : Fin 3) 1))).obj
          ((toSheafColours _).obj ((satakeCrystal L).obj V)) ⊗
        (colourPullback (deRhamMap (bundlePair k H (1 : Fin 3) 2))).obj
          ((toSheafColours _).obj ((satakeCrystal L).obj U)) ≅
      (toSheafColours (loopPrestack k H (Fin 3)).deRham).obj (SSet.hoObj x)) := by
    refine CategoryTheory.toSkeleton_eq_toSkeleton_iff.1 ?_
    rw [Skeleton.toSkeleton_tensorObj, Tori.toSkeleton_colourPullback,
      Tori.toSkeleton_colourPullback]
    exact hx.symm
  exact ⟨i.hom ≫ _, (Functor.IsUniversalArrowTo.precomp_iff _ _).2
    ((isUniversalArrowTo_colourPullback_iff _ η).2 hη)⟩

/-- **Transposed convolutions compose** as the objects of the Satake category multiply. -/
theorem IsConvolution.comp (hΦ : IsConvolution L U 1 Φ) (hΨ : IsConvolution L V 1 Ψ) :
    IsConvolution L (V ⊗ U) 1 (Φ ⋙ Ψ) :=
  let ⟨_, hκ⟩ := exists_satakeArrow hH hE hLE hVU
  hasKernel_transpose hH hκ hΦ hΨ

/-- **Convolution in the pairing**: pairing with a convolution is pairing with the other factor
after the transposed convolution. -/
theorem nonempty_pairing_iso (hΦ : IsConvolution L U 1 Φ) (hΦ' : IsConvolution L V 0 Φ')
    (hΨ : IsConvolution L (V ⊗ U) 1 Ψ) (hF : HasKernel (𝟙 _) (deRhamMap (toFinal _)) W F)
    (hF' : HasKernel (𝟙 _) (deRhamMap (toFinal _)) (Φ'.obj W) F') :
    Nonempty (Φ ⋙ F' ≅ Ψ ⋙ F) := by
  have := hH.1
  have : Algebra.FiniteType k H := inferInstance
  obtain ⟨Θ, hΘ⟩ := exists_hasKernel (deRhamMap (framedRestrict k H ![(1 : Fin 2)]))
    (isUniversallyLeftAdjointable_framedRestrict hH _ (finSuccEquiv'_symm_comp_some 1) 0)
    (satakeKernel L V)
  obtain ⟨i⟩ := nonempty_transpose_iso hH hΘ hΦ' hF hF'
  obtain ⟨j⟩ := (IsConvolution.comp hH hE hLE hVU hΦ hΘ).nonempty_iso (Iso.refl _) hΨ
  exact ⟨Functor.isoWhiskerLeft Φ i.symm ≪≫ Functor.isoWhiskerRight j F⟩

end SatakeTheory.MainEquivalence

end
