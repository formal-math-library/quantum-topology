import Canon.Lemmas.SatakeTheory.PinningPart2.IntegrateStrata

/-!
# Direct images and the choice of derived categories

Whether a module in degree zero is the direct image of another one does not depend on the choice of
the derived categories.

## Main result

* `SatakeTheory.IsDirectImage.of_hasDerivedCategory`
-/

noncomputable section

universe w w' u

open CategoryTheory AlgebraicGeometry DerivedGeometry ClassicalLanglands DerivedCategory

namespace SatakeTheory

variable {k : Type u} [Field k] [CharZero k] {X Y : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
  [Smooth Y.hom] (f : X ⟶ Y)

/-- The direct image of a module, as a complex up to homotopy. -/
private def directImageComplex (M : SheafOfModules.{u} (differentialOperatorSheaf X)) :
    HomotopyCategory (SheafOfModules.{u} (differentialOperatorSheaf Y)) (ComplexShape.up ℤ) :=
  letI := HasDerivedCategory.standard
    (SheafOfModules.{u} (inverseImageRing f.left.base (differentialOperatorSheaf Y).obj))
  haveI := isLeftAdjoint_Qh_sheafOfModules
    (inverseImageRing f.left.base (differentialOperatorSheaf Y).obj)
  ((pushforwardModules f).mapHomotopyCategory (ComplexShape.up ℤ)).obj
    (Qh.rightAdjoint.obj (Q.obj ((RelativeBimodule.tensorComplex (constantsHom X)
      (transferBimoduleLeft f)).obj ((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj M))))

private theorem nonempty_directImage_iso
    [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
    [HasDerivedCategory.{w'} (SheafOfModules.{u} (differentialOperatorSheaf Y))]
    (M : SheafOfModules.{u} (differentialOperatorSheaf X)) :
    Nonempty ((directImage f).obj ((singleFunctor _ 0).obj M) ≅
      Qh.obj (directImageComplex f M)) := by
  let := HasDerivedCategory.standard
    (SheafOfModules.{u} (inverseImageRing f.left.base (differentialOperatorSheaf Y).obj))
  exact ⟨(derivedPushforwardModules f).mapIso
    ((RelativeBimodule.derivedTensor (constantsHom X) (transferBimoduleLeft f)).mapIso
      ((singleFunctorIsoCompQ _ 0).app M) ≪≫
        (RelativeBimodule.derivedTensorFactors (constantsHom X) (transferBimoduleLeft f)).app _)⟩

/-- **Direct images do not depend on the choice of derived categories.** -/
theorem IsDirectImage.of_hasDerivedCategory {f : X ⟶ Y}
    {M : SheafOfModules.{u} (differentialOperatorSheaf X)}
    {N : SheafOfModules.{u} (differentialOperatorSheaf Y)}
    {hX : HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))}
    {hY : HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf Y))}
    (h : IsDirectImage f M N)
    [hX' : HasDerivedCategory.{w'} (SheafOfModules.{u} (differentialOperatorSheaf X))]
    [hY' : HasDerivedCategory.{w'} (SheafOfModules.{u} (differentialOperatorSheaf Y))] :
    IsDirectImage f M N := by
  let C := SheafOfModules.{u} (differentialOperatorSheaf Y)
  let W := HomotopyCategory.quasiIso C (ComplexShape.up ℤ)
  let L := HomologicalComplex.single C (ComplexShape.up ℤ) 0 ⋙ HomotopyCategory.quotient C _
  let L₁ := @Qh C _ _ hY
  let L₂ := @Qh C _ _ hY'
  let e := Localization.compUniqFunctor L₁ L₂ W
  obtain ⟨i⟩ := @IsDirectImage.nonempty_iso _ _ _ _ _ _ _ hX hY f M N h
  obtain ⟨i₁⟩ := @nonempty_directImage_iso _ _ _ _ _ _ _ f hX hY M
  obtain ⟨i₂⟩ := @nonempty_directImage_iso _ _ _ _ _ _ _ f hX' hY' M
  let s₁ := (@singleFunctorIsoCompQ C _ _ hY 0).app N ≪≫ ((@quotientCompQhIso C _ _ hY).symm.app _)
  let s₂ := (@singleFunctorIsoCompQ C _ _ hY' 0).app N ≪≫
    ((@quotientCompQhIso C _ _ hY').symm.app _)
  exact ⟨⟨i₂ ≪≫ (e.symm.app _) ≪≫ (Localization.uniq L₁ L₂ W).functor.mapIso
    (i₁.symm ≪≫ i ≪≫ s₁) ≪≫ e.app _ ≪≫ s₂.symm⟩⟩

end SatakeTheory

end
