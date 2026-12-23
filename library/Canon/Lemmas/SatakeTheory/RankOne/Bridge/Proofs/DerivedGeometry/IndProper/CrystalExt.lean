import Canon.Bridge.Proofs.InfinityCat.DerivedStable.LocalizationExt
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.DModule.QuasicoherentExt
import Canon.Lemmas.SatakeTheory.RankOne.IntegerShape

/-!
# Extensions of the structure sheaf in a localisation of complexes of D-modules

Let `L` be a localisation of the complexes of quasi-coherent D-modules on a smooth separated
scheme of finite type at quasi-isomorphisms, in a stable infinity-category, and `K` a complex
that is `O_X` in degree `0`. The maps from the value at `K` to its shift by `n` in the homotopy
category are `Ext^n(O_X, O_X)` among all sheaves of D-modules, linearly, and none if `n` is
negative.

## Main results

* `DerivedGeometry.exists_structureExt_equiv`: the extensions.
* `DerivedGeometry.subsingleton_hom_shift_structure`: negative degrees.
-/

attribute [local instance 10000] SatakeTheory.RankOne.integerSemigroup
  SatakeTheory.RankOne.integerCancel

universe u

open CategoryTheory CategoryTheory.Limits Simplicial Opposite SSet InfinityCat InfinityFoundations
open CategoryTheory.Abelian
open AlgebraicGeometry (Smooth IsSeparated QuasiCompact Scheme)
open SSet.Truncated (mapHomotopyCategory)

noncomputable section

namespace SatakeTheory.RankOne.DerivedGeometry

open _root_.DerivedGeometry

/-- An exact linear functor that is bijective on extensions of an object carries them linearly to
those of any object equal to its image. Stated for abstract categories, as the comparison is
dear to check on sheaves. -/
theorem exists_mapExt_equiv {R : Type*} [CommRing R] {A B : Type*} [Category* A]
    [Category* B] [Abelian A] [Abelian B] [Linear R A] [Linear R B] [HasExt.{u} A]
    [HasExt.{u} B] (F : A ⥤ B) [F.Additive] [F.Linear R] [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] {M : A} {M' : B} (n : ℕ)
    (hF : Function.Bijective (F.mapExtAddHom M M n)) (h : F.obj M = M') :
    ∃ γ : Ext M M n ≃+ Ext M' M' n, ∀ (a : R) (x : Ext M M n), γ (a • x) = a • γ x := by
  subst h
  exact ⟨AddEquiv.ofBijective _ hF, fun a x =>
    Functor.mapExactFunctor_smul (F := F) (R := R) (r := a) (f := x)⟩

/-- **The maps to a shift in a localisation are the extensions among the values of a functor**
that is exact, linear and bijective on the extensions of an object. -/
theorem exists_ext_equiv_of_functor {R : Type u} [CommRing R] {A : Type (u + 1)} {B : Type*}
    [Category.{u} A] [Category* B] {aA : Abelian A} {aB : Abelian B} {F : A ⥤ B}
    {fA : F.Additive} {fl : PreservesFiniteLimits F} {fc : PreservesFiniteColimits F}
    {hB : HasExt.{u} B} {M : A} {M' : B} (n : ℕ)
    (hF : ∀ _ : HasExt.{u} A, Function.Bijective (F.mapExtAddHom M M n)) (h : F.obj M = M')
    (gA : IsGrothendieckAbelian.{u} A) {lA : Linear R A} {lB : Linear R B} (fL : F.Linear R)
    {C : SSet.{u + 1}} [Quasicategory C] (hC : IsStableCategory C)
    [Preadditive (hoFunctor.obj C)] [HasShift (hoFunctor.obj C) ℤ]
    (φ : SuspensionIso C (shiftFunctor (hoFunctor.obj C) (1 : ℤ)))
    {L : nerve (CochainComplex A ℤ) ⟶ C}
    (hL : IsLocalizationAt (nerveEdges (HomologicalComplex.quasiIso A (ComplexShape.up ℤ))) L)
    {H : CochainComplex A ℤ ⥤ hoFunctor.obj C}
    (hH : nerveToHo ⋙ mapHomotopyCategory ((truncation 2).map L) = H)
    {K : CochainComplex A ℤ} (e : K ≅ (HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj M) :
    ∃ β : (H.obj K ⟶ (H.obj K)⟦(n : ℤ)⟧) ≃+ Ext M' M' n,
      ∀ (a : R) f, β (H.map (a • 𝟙 K) ≫ f) = a • β f := by
  have := hasExt_of_enoughInjectives.{u} A
  obtain ⟨β, hβ⟩ := exists_ext_equiv_of_isLocalizationAt hC φ hL hH e (R := R) n
  obtain ⟨γ, hγ⟩ := exists_mapExt_equiv (R := R) F n (hF _) h
  exact ⟨β.trans γ, fun a f => (congrArg γ (hβ a f)).trans (hγ a (β f))⟩

variable {k : Type u} [Field k] [CharZero k]
  {X : Over (AlgebraicGeometry.Spec (CommRingCat.of k))}
  [Smooth X.hom] [IsSeparated X.hom] [QuasiCompact X.hom]
  {C : SSet.{u + 1}} [Quasicategory C] (hC : IsStableCategory C)
  [Preadditive (hoFunctor.obj C)] [HasShift (hoFunctor.obj C) ℤ]
  (φ : SuspensionIso C (shiftFunctor (hoFunctor.obj C) (1 : ℤ)))
  {L : nerve (CochainComplex (DModule X) ℤ) ⟶ C}
  (hL : InfinityCat.IsLocalization L
    {f | QuasiIso (((isQuasicoherentDModule X).ι.mapHomologicalComplex (ComplexShape.up ℤ)).map
      (show ComposableArrows (CochainComplex (DModule X) ℤ) 1 from f).hom)})
  {H : CochainComplex (DModule X) ℤ ⥤ hoFunctor.obj C}
  (hH : nerveToHo ⋙ mapHomotopyCategory ((truncation 2).map L) = H)
  {K : CochainComplex (DModule X) ℤ}
  (e : ((isQuasicoherentDModule X).ι.mapHomologicalComplex (ComplexShape.up ℤ)).obj K ≅
    (HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj (DModule.structureSheaf X).obj)

omit [CharZero k] [Smooth X.hom] [IsSeparated X.hom] [QuasiCompact X.hom]
    [Preadditive (hoFunctor.obj C)] [HasShift (hoFunctor.obj C) ℤ] in
/-- A localisation at the maps that are quasi-isomorphisms of sheaves of D-modules is one at
the quasi-isomorphisms of complexes of quasi-coherent D-modules. -/
theorem isLocalizationAt_quasiIso_dModule
    (hL : InfinityCat.IsLocalization L
      {f | QuasiIso (((isQuasicoherentDModule X).ι.mapHomologicalComplex (ComplexShape.up ℤ)).map
        (show ComposableArrows (CochainComplex (DModule X) ℤ) 1 from f).hom)}) :
    IsLocalizationAt
      (nerveEdges (HomologicalComplex.quasiIso (DModule X) (ComplexShape.up ℤ))) L := by
  have := isLocalizationAt_mem_of_isLocalization hL
  refine (congrArg (IsLocalizationAt · L) (funext fun f => propext ?_)).mp this
  exact HomologicalComplex.quasiIso_map_iff_of_preservesHomology _ _

attribute [local instance] ClassicalLanglands.hasExt_differentialOperatorSheaf
  ClassicalLanglands.isNoetherian_left_of_smooth

include hC φ hL hH e in
/-- **The maps to a shift are the extensions of `O_X` among all sheaves of D-modules.** -/
theorem exists_structureExt_equiv (n : ℕ) :
    ∃ β : (H.obj K ⟶ (H.obj K)⟦(n : ℤ)⟧) ≃+ Ext (structureModule X) (structureModule X) n,
      ∀ (a : k) f, β (H.map (a • 𝟙 K) ≫ f) = a • β f := by
  let ι := (isQuasicoherentDModule X).ι
  let eK : K ≅ (HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj (DModule.structureSheaf X) :=
    (ι.mapHomologicalComplex (ComplexShape.up ℤ)).preimageIso
      (e ≪≫ ((HomologicalComplex.singleMapHomologicalComplex ι (ComplexShape.up ℤ) 0).symm.app
        (DModule.structureSheaf X) :))
  exact exists_ext_equiv_of_functor n
    (fun _ => ClassicalLanglands.mapExtAddHom_bijective_dModule (DModule.structureSheaf X)
      (DModule.structureSheaf X) n) rfl inferInstance inferInstance hC φ
    (isLocalizationAt_quasiIso_dModule hL) hH eK

include hC φ hL hH e in
/-- **There are no maps to a negative shift.** -/
theorem subsingleton_hom_shift_structure {n : ℤ} (hn : n < 0) :
    Subsingleton (H.obj K ⟶ (H.obj K)⟦n⟧) :=
  subsingleton_hom_shift_of_isLocalizationAt hC φ (isLocalizationAt_quasiIso_dModule hL) hH
    (M := DModule.structureSheaf X)
    (((isQuasicoherentDModule X).ι.mapHomologicalComplex (ComplexShape.up ℤ)).preimageIso
      (e ≪≫ ((HomologicalComplex.singleMapHomologicalComplex (isQuasicoherentDModule X).ι
        (ComplexShape.up ℤ) 0).symm.app (DModule.structureSheaf X) :))) hn

end SatakeTheory.RankOne.DerivedGeometry

end
