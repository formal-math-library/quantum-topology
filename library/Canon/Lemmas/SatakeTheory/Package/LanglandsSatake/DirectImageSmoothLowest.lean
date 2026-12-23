import Canon.Lemmas.ClassicalLanglands.SixOperations.ProjectionDirectImage
import Canon.Lemmas.LanglandsSatake.DerivedCategory.RightAdjointDegreeZero
import Canon.Lemmas.LanglandsSatake.DerivedCategory.SingleIsoOfMinus

/-!
# The lowest cohomology of a direct image along a smooth morphism

For `f : X ⟶ Y` smooth of relative dimension `d` the direct image of a D-module has no cohomology
below degree `-d`, and that in degree `-d` is `f_* Hom_{D_X}(D_{X→Y}, -)`, the sheaf of sections
horizontal along the fibres, right adjoint to the inverse image of D-modules.

## Main results

* `LanglandsSatake.isGE_directImage_single`
* `LanglandsSatake.nonempty_lowest_directImage_iso`
-/

noncomputable section

universe w w' u

open AlgebraicGeometry CategoryTheory Limits DerivedGeometry DerivedCategory ClassicalLanglands
  ClassicalLanglands.SixOperations

namespace SatakePackage.LanglandsSatake

/-- A functor of derived categories that agrees on modules with the shift by `d` of the derived
functor of the right adjoint `G` of an exact functor: its lowest cohomology is `G`. -/
private theorem exists_lowest_of_iso_shift {A B : Type*} [Category* A] [Abelian A]
    [HasDerivedCategory A] [Category* B] [Abelian B] [HasDerivedCategory B] {F : B ⥤ A} {G : A ⥤ B}
    [F.Additive] [G.Additive] (adj : F ⊣ G) [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [(Qh (C := A)).IsLeftAdjoint] {H : DerivedCategory A ⥤ DerivedCategory B} (d : ℕ)
    (e : singleFunctor A 0 ⋙ kInjectiveDerived G ⋙ shiftFunctor _ (d : ℤ) ≅
      singleFunctor A 0 ⋙ H) :
    (∀ M, (H.obj ((singleFunctor A 0).obj M)).IsGE (-(d : ℤ))) ∧
      Nonempty (singleFunctor A 0 ⋙ H ⋙ homologyFunctor B (-(d : ℤ)) ≅ G) := by
  refine ⟨fun M => ?_, ⟨?_⟩⟩
  · have := adj.isGE_kInjectiveDerived_obj ((singleFunctor A 0).obj M) 0
    have : TStructure.t.IsGE ((singleFunctor A 0 ⋙ kInjectiveDerived G ⋙
        shiftFunctor _ (d : ℤ)).obj M) (-(d : ℤ)) :=
      TStructure.t.isGE_shift ((kInjectiveDerived G).obj ((singleFunctor A 0).obj M)) 0 (d : ℤ)
        (-(d : ℤ)) (by omega)
    exact TStructure.t.isGE_of_iso (e.app M) _
  · exact (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight e.symm _ ≪≫
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ (Functor.associator _ _ _) ≪≫
      Functor.isoWhiskerLeft _ (Functor.isoWhiskerLeft _
        ((homologyFunctor _ 0).shiftIso (d : ℤ) (-(d : ℤ)) 0 (by omega))) ≪≫
      adj.homologyKInjectiveDerivedSingleIso.symm

attribute [local instance] DerivedCategory.kInjectiveDerivedCommShift

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {X Y : Over (Spec (CommRingCat.of k))}
  [Smooth X.hom] [Smooth Y.hom] (f : X ⟶ Y) (d : ℕ) [SmoothOfRelativeDimension d f.left]
  [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  [HasDerivedCategory.{w'} (SheafOfModules.{u} (differentialOperatorSheaf Y))]

/-- The direct image of a module along a map smooth of relative dimension `d` is in degrees at
least `-d`, and its cohomology in that degree is `Hom(D_{X→Y}, -)`, naturally. -/
theorem exists_lowest_directImage :
    (∀ M, ((directImage f).obj ((singleFunctor _ 0).obj M)).IsGE (-(d : ℤ))) ∧
      Nonempty (singleFunctor _ 0 ⋙ directImage f ⋙
        homologyFunctor (SheafOfModules.{u} (differentialOperatorSheaf Y)) (-(d : ℤ)) ≅
          (transferBimodule f).sheafHom) := by
  have := SheafOfModules.isGrothendieckAbelian (differentialOperatorSheaf X)
  have := isLeftAdjoint_Qh_sheafOfModules (differentialOperatorSheaf X)
  have : Smooth f.left := SmoothOfRelativeDimension.smooth d f.left
  have hflat := isStalkFlat_transferBimodule f
  have := hflat.preservesFiniteLimits_sheafTensorOnSheaves
  have := hflat.preservesFiniteColimits_sheafTensorOnSheaves
  obtain ⟨e⟩ := nonempty_minus_derivedSheafHom_iso_directImage f d
  exact exists_lowest_of_iso_shift (F := (transferBimodule f).sheafTensorOnSheaves)
    (transferBimodule f).sheafTensorAdjunction d (singleIsoOfMinus 0 e)

/-- The direct image of a module along a map smooth of relative dimension `d` is in degrees at
least `-d`. -/
theorem isGE_directImage_single (M : SheafOfModules.{u} (differentialOperatorSheaf X)) :
    ((directImage f).obj ((singleFunctor _ 0).obj M)).IsGE (-(d : ℤ)) :=
  (exists_lowest_directImage f d).1 M

/-- **`H^{-d} f_* M = f_* Hom_{D_X}(D_{X→Y}, M)`** for a module `M` and `f` smooth of relative
dimension `d`. -/
theorem nonempty_lowest_directImage_iso :
    Nonempty (singleFunctor _ 0 ⋙ directImage f ⋙
      homologyFunctor (SheafOfModules.{u} (differentialOperatorSheaf Y)) (-(d : ℤ)) ≅
        (transferBimodule f).sheafHom) :=
  (exists_lowest_directImage f d).2

end SatakePackage.LanglandsSatake

end
