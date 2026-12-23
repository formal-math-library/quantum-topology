import Canon.ClassicalLanglands.DModule.InverseImage
import Canon.Lemmas.ClassicalLanglands.DerivedTensor.Associativity
import Canon.Lemmas.ClassicalLanglands.DerivedTensor.ExactTensor
import Canon.Lemmas.ClassicalLanglands.SixOperations.InverseImageProjectionStalk
import Canon.Lemmas.SatakeTheory.Package.ClassicalLanglands.SixOperations.DualityProjectionGenerator

/-!
# Duality and inverse images along flat morphisms

For a flat morphism `f : X ⟶ Y` of smooth schemes the inverse image is the tensor product with
`D_{X→Y}`. So `Lf^* D_Y` and `D_X Lf^*` are represented by functors of complexes, and agree where
a natural map of these is a quasi-isomorphism.

## Main definitions

* `ClassicalLanglands.dualityDerivedInverseImageQIso`,
  `ClassicalLanglands.derivedInverseImageDualityQIso`: the two functors, on complexes.

## Main results

* `ClassicalLanglands.RelativeBimodule.nonempty_iso_of_isQuasiIsoOn`
-/

noncomputable section

universe w w' u

open AlgebraicGeometry CategoryTheory Limits Opposite DerivedGeometry

namespace SatakePackage.ClassicalLanglands

open _root_.ClassicalLanglands

namespace RelativeBimodule

variable {C D : Type (u + 1)} [Category.{u} C] [Category.{u} D] [pC : Preadditive C]
  [pD : Preadditive D] [CategoryWithHomology D]
  {P₁ P₂ : Opposite.{u + 2} (CochainComplex C ℤ) ⥤ CochainComplex D ℤ}
  {aC : Abelian C} {aD : Abelian D} [HasDerivedCategory.{w} C] [HasDerivedCategory.{w'} D]
  {Q : CochainComplex C ℤ ⥤ DerivedCategory C} {Q' : CochainComplex D ℤ ⥤ DerivedCategory D}
  {F₁ F₂ : (DerivedCategory C)ᵒᵖ ⥤ DerivedCategory D}

/-- Contravariant functors of derived categories represented by functors of complexes agree on a
class of complexes when a natural map of the latter is a quasi-isomorphism there. -/
theorem nonempty_iso_of_isQuasiIsoOn (a : Q.op ⋙ F₁ ≅ P₁ ⋙ Q') (c : Q.op ⋙ F₂ ≅ P₂ ⋙ Q')
    (hC : aC.toPreadditive = pC) (hD : aD.toPreadditive = pD)
    (hQ : HEq Q (DerivedCategory.Q (C := C))) (hQ' : HEq Q' (DerivedCategory.Q (C := D)))
    {S : ObjectProperty (DerivedCategory C)} [S.IsClosedUnderIsomorphisms] {τ : P₁ ⟶ P₂}
    (hτ : IsQuasiIsoOn (fun K => S (Q.obj K)) τ) {H : ObjectProperty (DerivedCategory C)}
    (hH : H ≤ S) : Nonempty (H.ι.op ⋙ F₁ ≅ H.ι.op ⋙ F₂) := by
  subst hC hD
  obtain rfl := eq_of_heq hQ
  obtain rfl := eq_of_heq hQ'
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : F₁ ⟶ F₂, ∀ K : CochainComplex C ℤ, QuasiIso (τ.app (op K)) →
      IsIso (Φ.app (DerivedCategory.Q.op.obj (op K))) := by
    refine ⟨Localization.liftNatTrans DerivedCategory.Q.op
      (HomologicalComplex.quasiIso C (ComplexShape.up ℤ)).op _ _ F₁ F₂
        (a.hom ≫ Functor.whiskerRight τ DerivedCategory.Q ≫ c.inv), fun K hK => ?_⟩
    rw [Localization.liftNatTrans_app]
    simp only [NatTrans.comp_app, Functor.whiskerRight_app]
    exact IsIso.comp_isIso' inferInstance (IsIso.comp_isIso' (IsIso.comp_isIso'
      (a.app (op K)).isIso_hom (IsIso.comp_isIso' inferInstance (c.app (op K)).isIso_inv))
        inferInstance)
  have hH' : ∀ A, H A → IsIso (Φ.app (op A)) := fun A hA =>
    let e := DerivedCategory.Q.objObjPreimageIso A
    (NatTrans.isIso_app_iff_of_iso Φ e.op).2 (hΦ _ (hτ _ (S.prop_of_iso e.symm (hH A hA))))
  exact ⟨NatIso.ofComponents
    (fun A => @asIso _ _ _ _ (Φ.app (H.ι.op.obj A)) (hH' _ A.unop.property))
    fun g => Φ.naturality (H.ι.op.map g)⟩

end RelativeBimodule

variable {k : Type u} [Field k] [CharZero k] {X Y : Over (Spec (CommRingCat.of k))}
  [Smooth X.hom] [Smooth Y.hom]
  [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf Y))]
  [HasDerivedCategory.{w'} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  (f : X ⟶ Y) [Flat f.left]

/-- On complexes the inverse image along a flat morphism is the tensor product with
`D_{X→Y}`. -/
def derivedInverseImageQIso : DerivedCategory.Q ⋙ derivedInverseImage f ≅
    RelativeBimodule.onComplexes (transferBimodule f).sheafTensorOnSheaves ⋙
      DerivedCategory.Q :=
  haveI := (isStalkFlat_transferBimodule f).preservesFiniteLimits_sheafTensorOnSheaves
  haveI := (isStalkFlat_transferBimodule f).preservesFiniteColimits_sheafTensorOnSheaves
  Functor.isoWhiskerLeft _
      (RelativeBimodule.derivedTensorIsoOfExact (constantsHom Y) (transferBimodule f)) ≪≫
    (transferBimodule f).sheafTensorOnSheaves.mapDerivedCategoryFactors

/-- The inverse image of the dual of a complex, as a complex. -/
def dualityDerivedInverseImageQIso :
    DerivedCategory.Q.op ⋙ duality Y ⋙ derivedInverseImage f ≅
      (dualComplexFunctor Y (dualityResolution Y) ⋙
        RelativeBimodule.onComplexes (transferBimodule f).sheafTensorOnSheaves) ⋙
          DerivedCategory.Q :=
  (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight (dualityQIso Y) _ ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ (derivedInverseImageQIso f) ≪≫
    (Functor.associator _ _ _).symm

/-- The dual of the inverse image of a complex, as a complex. -/
def derivedInverseImageDualityQIso :
    DerivedCategory.Q.op ⋙ (derivedInverseImage f).op ⋙ duality X ≅
      ((RelativeBimodule.onComplexes (transferBimodule f).sheafTensorOnSheaves).op ⋙
        dualComplexFunctor X (dualityResolution X)) ⋙ DerivedCategory.Q :=
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight ((Functor.opComp _ _).symm ≪≫
      (NatIso.op (derivedInverseImageQIso f)).symm ≪≫ Functor.opComp _ _) _ ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ (dualityQIso X) ≪≫
    (Functor.associator _ _ _).symm

end SatakePackage.ClassicalLanglands

end
