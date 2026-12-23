import Canon.Lemmas.ClassicalLanglands.DModule.DualityConcentration
import Canon.Lemmas.ClassicalLanglands.DModule.DualityHolonomicH0
import Canon.Lemmas.ClassicalLanglands.InvariantAlong.Biproduct
import Canon.Lemmas.ClassicalLanglands.InvariantAlong.TransferPullback
import Canon.Lemmas.ClassicalLanglands.SixOperations.HolonomicClosure
import Canon.Lemmas.ClassicalLanglands.SixOperations.PointPullback
import Canon.Lemmas.SatakeTheory.Package.ClassicalLanglands.DModule.IntermediatePairDual
import Canon.Lemmas.SatakeTheory.Package.ClassicalLanglands.SixOperations.DualityProjection

/-!
# Duality keeps equivariance

The dual of a holonomic module is a holonomic module in degree zero, vanishing where the module
does. Along smooth maps of a relative dimension duality commutes with inverse images, so the dual of
a module invariant along two such maps is invariant along them.

## Main results

* `LanglandsSatake.exists_isHolonomicDModule_iso_duality`
* `LanglandsSatake.isInvariantAlong_of_iso_duality`
-/

universe w w' u

noncomputable section

open AlgebraicGeometry CategoryTheory Limits DerivedGeometry Opposite TopologicalSpace
  ClassicalLanglands SatakePackage.ClassicalLanglands FilteredAlgebra Abelian

namespace SatakePackage.LanglandsSatake

variable {k : Type u} [Field k] {X Z : Over (Spec (CommRingCat.of k))}

/-- Extensions out of a zero object vanish. -/
theorem subsingleton_ext_of_isZero {C : Type*} [Category C] [Abelian C] [HasExt.{w} C] {A B : C}
    (hA : IsZero A) (n : ℕ) : Subsingleton (Ext.{w} A B n) :=
  subsingleton_of_forall_eq 0 fun x => by
    rw [← Ext.mk₀_id_comp x, hA.eq_of_src (𝟙 A) 0, Ext.mk₀_zero, Ext.zero_comp]

/-- Two inverse images of a module along one map are isomorphic. -/
theorem nonempty_iso_of_isUniversal {f : Z ⟶ X}
    {M : SheafOfModules.{u} (differentialOperatorSheaf X)}
    {N N' : SheafOfModules.{u} (differentialOperatorSheaf Z)} {φ : DModuleMap f M N}
    {ψ : DModuleMap f M N'} (hφ : φ.IsUniversal) (hψ : ψ.IsUniversal) : Nonempty (N ≅ N') := by
  obtain ⟨g, hg, -⟩ := hφ N' ψ
  obtain ⟨g', hg', -⟩ := hψ N φ
  refine ⟨⟨g, g', (hφ N φ).unique (fun U m => ?_) fun U m => rfl,
    (hψ N' ψ).unique (fun U m => ?_) fun U m => rfl⟩⟩
  · exact (congrArg _ (hg U m)).trans (hg' U m)
  · exact (congrArg _ (hg' U m)).trans (hg U m)

/-- The derived inverse image of a module along a flat map is the inverse image in degree zero. -/
theorem nonempty_derivedInverseImage_single_iso
    [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
    [HasDerivedCategory.{w'} (SheafOfModules.{u} (differentialOperatorSheaf Z))]
    [CharZero k] [Smooth X.hom] [Smooth Z.hom] (f : Z ⟶ X) [Flat f.left]
    (M : SheafOfModules.{u} (differentialOperatorSheaf X)) :
    Nonempty ((derivedInverseImage f).obj ((DerivedCategory.singleFunctor _ 0).obj M) ≅
      (DerivedCategory.singleFunctor _ 0).obj (transferPullback f M)) :=
  ⟨(isStalkFlat_transferBimodule f).derivedTensorSingleIso (_root_.ClassicalLanglands.constantsHom
      X) (Iso.refl _)⟩

variable [CharZero k] [Smooth X.hom]
  [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]

/-- **The dual of a holonomic module is a holonomic module placed in degree zero.** -/
theorem exists_isHolonomicDModule_iso_duality
    {M : SheafOfModules.{u} (differentialOperatorSheaf X)} (hM : IsHolonomicDModule M) :
    ∃ M', IsHolonomicDModule M' ∧
      Nonempty ((duality X).obj (op ((DerivedCategory.singleFunctor _ 0).obj M)) ≅
        (DerivedCategory.singleFunctor _ 0).obj M') :=
  ⟨_, isHolonomicDModule_homology_duality hM,
    DerivedCategory.nonempty_iso_singleFunctor_homology _ fun _ hi =>
      isZero_homology_duality_single hM hi⟩

/-- A holonomic module in degree zero is a bounded complex with holonomic cohomology. -/
theorem holonomicComplexes_of_module {M : SheafOfModules.{u} (differentialOperatorSheaf X)}
    (hM : IsHolonomicDModule M) :
    holonomicComplexes X ((DerivedCategory.singleFunctor _ 0).obj M) := by
  refine ⟨⟨⟨0, inferInstance⟩, 0, inferInstance⟩, fun i => ?_⟩
  rcases lt_trichotomy i 0 with hi | rfl | hi
  · exact ObjectProperty.prop_of_isZero _ (DerivedCategory.isZero_of_isGE _ 0 i hi)
  · exact ObjectProperty.prop_of_iso _
      ((DerivedCategory.singleFunctorCompHomologyFunctorIso _ 0).app M).symm hM
  · exact ObjectProperty.prop_of_isZero _ (DerivedCategory.isZero_of_isLE _ 0 i hi)

attribute [local instance] sectionsAlgebra operatorsRing

/-- **The dual of a holonomic module vanishes where the module does.** -/
theorem isZeroOn_of_iso_duality {M M' : SheafOfModules.{u} (differentialOperatorSheaf X)}
    (hM : IsHolonomicDModule M)
    (e : (duality X).obj (op ((DerivedCategory.singleFunctor _ 0).obj M)) ≅
      (DerivedCategory.singleFunctor _ 0).obj M')
    {W : X.left.Opens} (hW : IsZeroOn M W) : IsZeroOn M' W := by
  refine isZeroOn_of_subsingleton fun U m c hUW => ?_
  obtain ⟨-, E, hE, -⟩ := exists_homology_zero_duality_dualExt_equiv hM.1 U.2 c
  have : Subsingleton (dSections M U.1) := hW U.1 hUW
  have := smooth_sections (k := k) (X := X) U.2
  have : Subsingleton (DualExt.{u}
      (ModuleCat.of (differentialOperatorsOn X U.1) (dSections M U.1)) m) :=
    subsingleton_ext_of_isZero (ModuleCat.isZero_of_subsingleton _) m
  let S := (DerivedCategory.homologyFunctor _ 0).obj
    ((duality X).obj (op ((DerivedCategory.singleFunctor _ 0).obj M)))
  have hS : Subsingleton (sectionsModule X S U.1) := hE.2.subsingleton
  let i : S ≅ M' := (DerivedCategory.homologyFunctor _ 0).mapIso e ≪≫
    (DerivedCategory.singleFunctorCompHomologyFunctorIso _ 0).app M'
  refine ⟨fun s t => ?_⟩
  have h : ∀ x : dSections M' U.1, i.hom.val.app (op U.1) (i.inv.val.app (op U.1) x) = x := fun x =>
    congrArg (fun q : M' ⟶ M' => q.val.app (op U.1) x) i.inv_hom_id
  rw [← h s, ← h t]
  exact congrArg _ (@Subsingleton.elim _ hS _ _)

variable [IsAlgClosed k] [Smooth Z.hom]
  [HasDerivedCategory.{w'} (SheafOfModules.{u} (differentialOperatorSheaf Z))]

/-- Along a smooth map of a relative dimension the dual of the inverse image of a holonomic module
is the inverse image of its dual. -/
theorem nonempty_duality_transferPullback_iso (f : Z ⟶ X) (d : ℕ)
    [SmoothOfRelativeDimension d f.left]
    {M M' : SheafOfModules.{u} (differentialOperatorSheaf X)} (hM : IsHolonomicDModule M)
    (e : (duality X).obj (op ((DerivedCategory.singleFunctor _ 0).obj M)) ≅
      (DerivedCategory.singleFunctor _ 0).obj M') :
    Nonempty ((duality Z).obj
        (op ((DerivedCategory.singleFunctor _ 0).obj (transferPullback f M))) ≅
      (DerivedCategory.singleFunctor _ 0).obj (transferPullback f M')) := by
  have : Smooth f.left := SmoothOfRelativeDimension.smooth d f.left
  obtain ⟨γ⟩ := nonempty_duality_derivedInverseImage_iso_of_smoothOfRelativeDimension
    (Y := X) (X := Z) f d
  obtain ⟨a⟩ := nonempty_derivedInverseImage_single_iso f M
  obtain ⟨b⟩ := nonempty_derivedInverseImage_single_iso f M'
  exact ⟨(duality Z).mapIso a.op ≪≫
    (γ.app (op ⟨(DerivedCategory.singleFunctor _ 0).obj M,
      holonomicComplexes_of_module hM⟩)).symm ≪≫
    (derivedInverseImage f).mapIso e ≪≫ b⟩

/-- **The dual of an equivariant holonomic module is equivariant.** If `M` is invariant along two
maps, smooth of relative dimensions, so is the module that is the dual of `M`. -/
theorem isInvariantAlong_of_iso_duality (a p : Z ⟶ X) (d d' : ℕ)
    [SmoothOfRelativeDimension d a.left] [SmoothOfRelativeDimension d' p.left]
    {M M' : SheafOfModules.{u} (differentialOperatorSheaf X)} (hM : IsHolonomicDModule M)
    (hM' : isQuasicoherentDModule X M') (h : IsInvariantAlong a p M)
    (e : (duality X).obj (op ((DerivedCategory.singleFunctor _ 0).obj M)) ≅
      (DerivedCategory.singleFunctor _ 0).obj M') : IsInvariantAlong a p M' := by
  have : Smooth a.left := SmoothOfRelativeDimension.smooth d a.left
  have : Smooth p.left := SmoothOfRelativeDimension.smooth d' p.left
  obtain ⟨N, φ, ψ, hφ, hψ⟩ := h
  obtain ⟨ea⟩ := nonempty_iso_of_isUniversal hφ (isUniversal_transferUnit a hM.1.1)
  obtain ⟨ep⟩ := nonempty_iso_of_isUniversal hψ (isUniversal_transferUnit p hM.1.1)
  obtain ⟨α⟩ := nonempty_duality_transferPullback_iso a d hM e
  obtain ⟨β⟩ := nonempty_duality_transferPullback_iso p d' hM e
  let i : transferPullback p M' ≅ transferPullback a M' :=
    (DerivedCategory.singleFunctor _ 0).preimageIso (β.symm ≪≫
      (duality Z).mapIso ((DerivedCategory.singleFunctor _ 0).mapIso (ea.symm ≪≫ ep)).op ≪≫ α)
  exact ⟨_, transferUnit a M', DModuleMap.postHom (transferUnit p M') i.hom,
    isUniversal_transferUnit a hM', (isUniversal_transferUnit p hM').postHom_iso i⟩

end SatakePackage.LanglandsSatake

end
