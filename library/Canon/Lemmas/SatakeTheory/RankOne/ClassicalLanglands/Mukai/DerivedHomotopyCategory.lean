import Canon.Lemmas.InfinityCat.LocalizationDescent
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Mukai.ModelObjects

/-!
# The homotopy category of a family of derived categories

In a family of derived categories of quasi-coherent sheaves the homotopy category of the fibre
over a quasi-compact separated scheme is the derived category of quasi-coherent modules: both are
the localisation of K-flat complexes at the quasi-isomorphisms.

## Main definitions and results

* `AlgebraicGeometry.Scheme.IsDerivedQCohFamily.homotopyEquivalence`: the equivalence.
* `AlgebraicGeometry.Scheme.IsDerivedQCohFamily.nonempty_iso_Q`: on all complexes it is the class
  of a K-flat replacement.
-/

attribute [local instance 10000] SatakeTheory.RankOne.integerSemigroup
  SatakeTheory.RankOne.integerCancel

universe u

open CategoryTheory Limits Opposite Simplicial SSet InfinityCat

noncomputable section

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

namespace SatakeTheory.RankOne.AlgebraicGeometry.Scheme

open SatakeTheory.RankOne _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme
open _root_.AlgebraicGeometry.Scheme.Modules SatakeTheory.RankOne.AlgebraicGeometry.Scheme.Modules

variable {S : Scheme.{u}} {P : ObjectProperty (Over S)} {E : SSet.{u + 1}}
  {L : nerve (KFlatTuple P) ⟶ E} {q : E ⟶ operatorBase P} (h : IsDerivedQCohFamily P L q)

namespace IsDerivedQCohFamily

/-- K-flat complexes in the homotopy category of the fibre. -/
def kFlatToHo (X : P.FullSubcategory) : (isKFlatQuasicoherent X.obj.left).FullSubcategory ⥤
    hoFunctor.obj (familyValue q X : SSet.{u + 1}) :=
  nerveToHo ⋙ (hoFunctor.map (h.modelLocalization X)).toFunctor

/-- The homotopy category of the fibre is a localisation of K-flat complexes. -/
theorem isLocalization_kFlatToHo (X : P.FullSubcategory) :
    (h.kFlatToHo X).IsLocalization (kFlatQuasiIso X.obj.left) := by
  have := h.quasicategory_derivedQCoh X
  exact isLocalization_nerveToHo_comp (h.isLocalizationAt_modelLocalization X)

variable (X : P.FullSubcategory) [X.obj.left.IsSeparated] [CompactSpace X.obj.left]
  [HasDerivedCategory.{u + 1} (qcProp X.obj.left).FullSubcategory]

/-- **The homotopy category of the fibre is the derived category.** -/
def homotopyEquivalence : hoFunctor.obj (familyValue q X : SSet.{u + 1}) ≌
    DerivedCategory (qcProp X.obj.left).FullSubcategory :=
  haveI := h.isLocalization_kFlatToHo X
  haveI := isLocalization_kFlatToDerived (X := X.obj.left)
  Localization.uniq (h.kFlatToHo X) (kFlatToDerived X.obj.left) (kFlatQuasiIso X.obj.left)

/-- The equivalence keeps the classes of K-flat complexes. -/
theorem nonempty_kFlatToHo_comp_homotopyEquivalence :
    Nonempty (h.kFlatToHo X ⋙ (h.homotopyEquivalence X).functor ≅ kFlatToDerived X.obj.left) :=
  haveI := h.isLocalization_kFlatToHo X
  haveI := isLocalization_kFlatToDerived (X := X.obj.left)
  ⟨Localization.compUniqFunctor (h.kFlatToHo X) (kFlatToDerived X.obj.left)
    (kFlatQuasiIso X.obj.left)⟩

variable {X} in
/-- On all complexes the equivalence is the class of a K-flat replacement. -/
theorem nonempty_iso_Q {ι : Type u} [LinearOrder ι] [Fintype ι] {U : ι → X.obj.left.Opens}
    (hU : ∀ i, IsAffineOpen (U i)) (hcov : ⨆ i, U i = ⊤) :
    Nonempty (toKFlat hU ⋙ h.kFlatToHo X ≅
      DerivedCategory.Q ⋙ (h.homotopyEquivalence X).inverse) := by
  let e := h.homotopyEquivalence X
  obtain ⟨i⟩ := h.nonempty_kFlatToHo_comp_homotopyEquivalence X
  let j : toKFlat hU ⋙ kFlatToDerived X.obj.left ≅ kFlatReplacement hU ⋙ DerivedCategory.Q :=
    NatIso.ofComponents (fun _ => Iso.refl _) fun _ =>
      (Category.comp_id _).trans (Category.id_comp _).symm
  have : IsIso (Functor.whiskerRight (kFlatReplacementToSections hU) DerivedCategory.Q) :=
    @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ fun K =>
      Localization.inverts DerivedCategory.Q (HomologicalComplex.quasiIso _ (.up ℤ)) _
        (quasiIso_kFlatReplacementToSections hU K)
  have : IsIso (Functor.whiskerRight (toSectionsReplacement hU) DerivedCategory.Q) :=
    @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ fun K =>
      Localization.inverts DerivedCategory.Q (HomologicalComplex.quasiIso _ (.up ℤ)) _
        (quasiIso_toSectionsReplacement hU hcov K)
  let a : toKFlat hU ⋙ kFlatToDerived X.obj.left ≅ DerivedCategory.Q :=
    j ≪≫ asIso (Functor.whiskerRight (kFlatReplacementToSections hU) DerivedCategory.Q) ≪≫
      (asIso (Functor.whiskerRight (toSectionsReplacement hU) DerivedCategory.Q)).symm ≪≫
        Functor.leftUnitor _
  exact ⟨(Functor.rightUnitor _).symm ≪≫ Functor.isoWhiskerLeft _ e.unitIso ≪≫
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight
      (Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ i ≪≫ a) e.inverse⟩

end IsDerivedQCohFamily

end SatakeTheory.RankOne.AlgebraicGeometry.Scheme

end
