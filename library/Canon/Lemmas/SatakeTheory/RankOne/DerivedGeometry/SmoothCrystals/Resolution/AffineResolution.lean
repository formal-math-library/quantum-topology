import Canon.DerivedGeometry.DModuleTuples
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.SmoothCrystals.Resolution.AffineSupport
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.SmoothCrystals.Resolution.SectionResolution

/-!
# Resolutions on affine opens by K-flat complexes of D-modules

On a smooth separated scheme over a field of characteristic zero, for an affine open `W` the
complex of free D-modules extended from `W` of the semifree resolution of the sections over `W`
is a K-flat complex of quasi-coherent sheaves over `O`, and its augmentation to the extension of
a complex of quasi-coherent D-modules is a quasi-isomorphism.

## Main results

* `DerivedGeometry.SmoothCrystals.isKFlatDModuleComplex_freeResolution`;
* `DerivedGeometry.SmoothCrystals.isKFlatDModuleComplex_extend`;
* `DerivedGeometry.SmoothCrystals.quasiIso_augmentationComplex`.
-/

attribute [local instance 10000] SatakeTheory.RankOne.integerSemigroup
  SatakeTheory.RankOne.integerCancel

universe u

open AlgebraicGeometry SatakeTheory.RankOne.AlgebraicGeometry CategoryTheory Limits Opposite
  TopologicalSpace ClassicalLanglands SatakeTheory.RankOne.ClassicalLanglands CochainComplex

noncomputable section

namespace SatakeTheory.RankOne.DerivedGeometry.SmoothCrystals

open SatakeTheory.RankOne _root_.DerivedGeometry

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  {W : X.left.Opens} (K : CochainComplex (SheafOfModules.{u} (differentialOperatorSheaf X)) ℤ)

omit [CharZero k] in
/-- Forgetting the action reflects isomorphisms. -/
instance reflectsIsomorphisms_forgetAction : (forgetAction X).ReflectsIsomorphisms :=
  haveI : (forgetAction X ⋙ Scheme.Modules.toAbSheaf (X := X.left)).ReflectsIsomorphisms :=
    inferInstanceAs (SheafOfModules.toSheaf (differentialOperatorSheaf X)).ReflectsIsomorphisms
  reflectsIsomorphisms_of_comp _ (Scheme.Modules.toAbSheaf (X := X.left))

/-- The extension of a complex from an open. -/
abbrev extendComplex (W : X.left.Opens) :
    CochainComplex (SheafOfModules.{u} (differentialOperatorSheaf X)) ℤ :=
  ((extendFromOpen W (differentialOperatorSheaf X)).mapHomologicalComplex _).obj K

omit [CharZero k] in
lemma extendValue_self {M N : SheafOfModules.{u} (differentialOperatorSheaf X)}
    (φ : (extendFromOpen W (differentialOperatorSheaf X)).obj N ⟶
      (extendFromOpen W (differentialOperatorSheaf X)).obj M)
    (x : ExtendSections W N) : extendValue le_rfl φ x = φ.val.app (op W) x :=
  congrArg (φ.val.app (op W))
    (resHom_self ((extendFromOpen W (differentialOperatorSheaf X)).obj N) _ x)

/-- The sections of a complex, over the functions. -/
abbrev functionSections (W : X.left.Opens)
    (L : CochainComplex (ModuleCat.{u} ((differentialOperatorSheaf X).obj.obj (op W))) ℤ) :
    CochainComplex (ModuleCat.{u} Γ(X.left, W)) ℤ :=
  ((ModuleCat.restrictScalars (operatorsHom W)).mapHomologicalComplex _).obj L

variable (W) in
/-- The sections over the functions of a complex are those of its underlying complex. -/
def forgetSectionsIso :
    functionSections W (sectionsOn W K) ≅
      Scheme.sectionsComplex ((forgetActionComplex X).obj K) W :=
  HomologicalComplex.Hom.isoOfComponents (fun _ ↦ Iso.refl _) fun _ _ _ ↦
    (Category.id_comp _).trans (Category.comp_id _).symm

variable (W) in
/-- The sections over the open of a complex to those of its extension. -/
def toExtendSections (n : ℤ) :
    (functionSections W (sectionsOn W K)).X n ⟶
      (Scheme.sectionsComplex ((forgetActionComplex X).obj (extendComplex K W)) W).X n :=
  ModuleCat.ofHom
    (X := (functionSections W (sectionsOn W K)).X n)
    (Y := (Scheme.sectionsComplex ((forgetActionComplex X).obj (extendComplex K W)) W).X n)
    { toFun := unitSections W K n
      map_add' := map_add _
      map_smul' := fun r x ↦ (unitSections W K n).map_smul (operatorsHom W r) x }

omit [CharZero k] in
variable (W) in
/-- The sections over the open of a complex are those of its extension. -/
lemma isIso_toExtendSections (n : ℤ) : IsIso (toExtendSections W K n) :=
  (ConcreteCategory.isIso_iff_bijective _).2 (bijective_unit_sections W (K.X n))

variable (W) in
/-- The sections over the open of a complex are those of its extension, as complexes. -/
def extendSectionsIso :
    functionSections W (sectionsOn W K) ≅
      Scheme.sectionsComplex ((forgetActionComplex X).obj (extendComplex K W)) W :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n ↦ have := isIso_toExtendSections W K n; asIso (toExtendSections W K n))
    fun i j _ ↦ ModuleCat.hom_ext (LinearMap.ext fun x ↦
      (congr(($((extendFromOpenUnit W (differentialOperatorSheaf X)).naturality
        (K.d i j))).val.app (op W) x)).symm)

omit [CharZero k] in
/-- The terms of an extension are supported in the open. -/
lemma isSupported_extendComplex (n : ℤ) :
    IsAffineOpen.IsSupported W (((forgetActionComplex X).obj (extendComplex K W)).X n) :=
  isSupported_extendFromOpen (K.X n)

omit [CharZero k] in
/-- The terms of a resolution are supported in the open. -/
lemma isSupported_freeResolution (n : ℤ) :
    IsAffineOpen.IsSupported W (((forgetActionComplex X).obj (freeResolution W K)).X n) :=
  isSupported_extendFromOpen _

variable [X.left.IsSeparated]

omit [CharZero k] in
/-- The terms of an extension are quasi-coherent. -/
lemma isQuasicoherent_extendComplex (hW : IsAffineOpen W)
    (hK : ∀ n, isQuasicoherentDModule X (K.X n)) (n : ℤ) :
    SheafOfModules.IsQuasicoherent (R := X.left.ringCatSheaf)
      (((forgetActionComplex X).obj (extendComplex K W)).X n) :=
  isQuasicoherentDModule_extendFromOpen hW (hK n)

omit [CharZero k] in
/-- The extension from an affine open of a complex with K-flat sections there is K-flat. -/
theorem isKFlatDModuleComplex_extend (hW : IsAffineOpen W)
    (hK : isKFlatDModuleComplex X K) : isKFlatDModuleComplex X (extendComplex K W) :=
  have := isQuasicoherent_extendComplex K hW hK.1
  hW.isKFlatQuasicoherent_of_sections _ (isSupported_extendComplex K)
    ((hK.2 W hW).of_iso ((forgetSectionsIso W K).symm ≪≫ extendSectionsIso W K))

variable [Smooth X.hom]

/-- The terms of a resolution are quasi-coherent. -/
lemma isQuasicoherent_freeResolution (hW : IsAffineOpen W) (n : ℤ) :
    SheafOfModules.IsQuasicoherent (R := X.left.ringCatSheaf)
      (((forgetActionComplex X).obj (freeResolution W K)).X n) :=
  isQuasicoherentDModule_extendFromOpen hW (isQuasicoherentDModule_free _)

/-- The semifree resolution to the sections of the resolution. -/
def toResolutionSections (n : ℤ) :
    (functionSections W (SemifreeResolution.complex (sectionsOn W K))).X n ⟶
      (Scheme.sectionsComplex ((forgetActionComplex X).obj (freeResolution W K)) W).X n :=
  ModuleCat.ofHom
    (X := (functionSections W (SemifreeResolution.complex (sectionsOn W K))).X n)
    (Y := (Scheme.sectionsComplex ((forgetActionComplex X).obj (freeResolution W K)) W).X n)
    { toFun := toFreeExtend (differentialOperatorSheaf X) W
        (SemifreeResolution.Gen (sectionsOn W K) n)
      map_add' := map_add _
      map_smul' := fun r x ↦ (toFreeExtend (differentialOperatorSheaf X) W
        (SemifreeResolution.Gen (sectionsOn W K) n)).map_smul (operatorsHom W r) x }

omit [X.left.IsSeparated] in
/-- Over an affine open the sections of the resolution are the semifree resolution. -/
lemma isIso_toResolutionSections (hW : IsAffineOpen W) (n : ℤ) :
    IsIso (toResolutionSections (W := W) K n) :=
  (ConcreteCategory.isIso_iff_bijective _).2 (bijective_toFreeExtend hW _)

variable (hW : IsAffineOpen W)

/-- Over an affine open the sections of the resolution are the semifree resolution, as
complexes. -/
def resolutionSectionsIso :
    functionSections W (SemifreeResolution.complex (sectionsOn W K)) ≅
      Scheme.sectionsComplex ((forgetActionComplex X).obj (freeResolution W K)) W :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n ↦ have := isIso_toResolutionSections K hW n; asIso (toResolutionSections K n))
    fun i j _ ↦ ModuleCat.hom_ext (LinearMap.ext fun x ↦
      (extendValue_self _ _).symm.trans (extendValue_freeExtendMap le_rfl
        (ofLinear ((SemifreeResolution.complex (sectionsOn W K)).d i j).hom) x))

include hW in
/-- **The resolution on an affine open is K-flat.** -/
theorem isKFlatDModuleComplex_freeResolution :
    isKFlatDModuleComplex X (freeResolution W K) := by
  have := isQuasicoherent_freeResolution K hW
  have := projective_operatorsOn (X := X) hW
  have := SemifreeResolution.isKProjective_complex (sectionsOn W K)
  have := ModuleCat.isKProjective_restrictScalars (operatorsHom W)
    (SemifreeResolution.complex (sectionsOn W K))
  exact hW.isKFlatQuasicoherent_of_sections _ (isSupported_freeResolution K)
    ((isKFlat_of_isKProjective (functionSections W
      (SemifreeResolution.complex (sectionsOn W K)))).of_iso (resolutionSectionsIso K hW))

include hW in
/-- **The augmentation on an affine open is a quasi-isomorphism.** -/
theorem quasiIso_augmentationComplex (hK : ∀ n, isQuasicoherentDModule X (K.X n)) :
    QuasiIso (augmentationComplex W K) := by
  have := isQuasicoherent_freeResolution K hW
  have := isQuasicoherent_extendComplex K hW hK
  have := SemifreeResolution.quasiIso_π (sectionsOn W K)
  let π := ((ModuleCat.restrictScalars (operatorsHom W)).mapHomologicalComplex
    (ComplexShape.up ℤ)).map (SemifreeResolution.π (sectionsOn W K))
  let F := ModuleCat.restrictScalars.{u} (operatorsHom W)
  have : PreservesFiniteLimits F := ⟨fun _ _ _ => ⟨fun {_} => inferInstance⟩⟩
  have : PreservesFiniteColimits F := ⟨fun _ _ _ => ⟨fun {_} => inferInstance⟩⟩
  have : F.PreservesHomology := inferInstance
  have : QuasiIso π := HomologicalComplex.quasiIso_map_of_preservesHomology
    (F := F) (SemifreeResolution.π (sectionsOn W K))
  have : QuasiIso (AlgebraicGeometry.sectionsMap
      ((forgetActionComplex X).map (augmentationComplex W K)) W) :=
    (quasiIso_iff_of_arrow_mk_iso π _
      (Arrow.isoMk (resolutionSectionsIso K hW) (extendSectionsIso W K) (by
        refine HomologicalComplex.hom_ext _ _ fun n ↦ ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
        exact (extendValue_self _ _).symm.trans (extendValue_augmentationHom W K n x)))).1
      inferInstance
  exact (HomologicalComplex.quasiIso_map_iff_of_preservesHomology _ (forgetAction X)).1
    (hW.quasiIso_of_sections (isSupported_freeResolution K) (isSupported_extendComplex K)
      ((forgetActionComplex X).map (augmentationComplex W K)))

end SatakeTheory.RankOne.DerivedGeometry.SmoothCrystals

end
