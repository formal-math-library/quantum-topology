import Canon.DerivedGeometry.DModuleTuples
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.SmoothCrystals.Descent.OpenSectionsAdjoint

/-!
# Extensions of K-projective complexes from affine opens are K-flat

The extension from an affine open of a complex of modules over the differential operators is a
K-flat complex of quasi-coherent sheaves when the complex is K-flat over the functions, for
example when it is K-projective: such complexes give tuples of D-modules whose inverse images are
supported over the open.

## Main results

* `DerivedGeometry.SmoothCrystals.isKFlatDModuleComplex_extendSections`;
* `DerivedGeometry.SmoothCrystals.isKFlatDModuleComplex_extendSections_of_isKProjective`.
-/

attribute [local instance 10000] SatakeTheory.RankOne.integerSemigroup
  SatakeTheory.RankOne.integerCancel

universe u

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace

noncomputable section

namespace SatakeTheory.RankOne.DerivedGeometry.SmoothCrystals

open SatakeTheory.RankOne _root_.DerivedGeometry _root_.DerivedGeometry.SmoothCrystals

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
  [X.left.IsSeparated] {W : X.left.Opens} (hW : IsAffineOpen W)
  (N : CochainComplex (ModuleCat.{u} (differentialOperators k Γ(X.left, W))) ℤ)

/-- The extension of a complex, as a complex of all D-modules. -/
abbrev extendSectionsComplex :
    CochainComplex (SheafOfModules.{u} (differentialOperatorSheaf X)) ℤ :=
  ((extendSections hW ⋙ (isQuasicoherentDModule X).ι).mapHomologicalComplex _).obj N

/-- The sections over the open of an extension, over the functions, are the module. -/
def functionsSectionsExtendIso :
    ModuleCat.restrictScalars (functionsHom k Γ(X.left, W)) ≅
      extendSections hW ⋙ (isQuasicoherentDModule X).ι ⋙ forgetAction X ⋙
        Scheme.Modules.openModuleSections W :=
  (Functor.leftUnitor _).symm ≪≫
    Functor.isoWhiskerRight (asIso (openSectionsAdjunction hW).counit).symm _ ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (extendSections hW) (openSectionsUnderlyingIso hW)

/-- The sections over the open of the extension of a complex, over the functions. -/
def sectionsExtendSectionsIso :
    ((ModuleCat.restrictScalars (functionsHom k Γ(X.left, W))).mapHomologicalComplex _).obj N ≅
      Scheme.sectionsComplex ((forgetActionComplex X).obj (extendSectionsComplex hW N)) W :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n => (functionsSectionsExtendIso hW).app (N.X n))
    fun i j _ => ((functionsSectionsExtendIso hW).hom.naturality (N.d i j)).symm

/-- The extension of a complex with K-flat underlying complex is K-flat. -/
theorem isKFlatDModuleComplex_extendSections
    (h : CochainComplex.IsKFlat
      (((ModuleCat.restrictScalars (functionsHom k Γ(X.left, W))).mapHomologicalComplex _).obj
        N)) :
    isKFlatDModuleComplex X (extendSectionsComplex hW N) :=
  have : ∀ n, (((forgetActionComplex X).obj (extendSectionsComplex hW N)).X n).IsQuasicoherent :=
    fun n => ((extendSections hW).obj (N.X n)).property
  hW.isKFlatQuasicoherent_of_sections _ (fun n => isSupported_extendSections hW (N.X n))
    (h.of_iso (sectionsExtendSectionsIso hW N))

/-- The extension of a K-projective complex is K-flat. -/
theorem isKFlatDModuleComplex_extendSections_of_isKProjective [N.IsKProjective] :
    isKFlatDModuleComplex X (extendSectionsComplex hW N) := by
  have := smooth_sections hW
  have : Module.Projective Γ(X.left, W)
      ((ModuleCat.restrictScalars (functionsHom k Γ(X.left, W))).obj (ModuleCat.of
        (differentialOperators k Γ(X.left, W)) (differentialOperators k Γ(X.left, W)))) :=
    Module.Projective.of_equiv (operatorsEquiv k Γ(X.left, W))
  have := ModuleCat.isKProjective_restrictScalars (functionsHom k Γ(X.left, W)) N
  exact isKFlatDModuleComplex_extendSections hW N (CochainComplex.isKFlat_of_isKProjective _)

end SatakeTheory.RankOne.DerivedGeometry.SmoothCrystals

end
