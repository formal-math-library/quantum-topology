/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.ClassicalLanglands.DModule.DerivedTensorProduct
import Canon.Lemmas.Algebra.Homology.BifunctorSplit
import Canon.Lemmas.Algebra.Homology.InverseImageTriangulated
import Canon.Lemmas.ClassicalLanglands.DerivedTensor.InducedTensor
import Canon.Lemmas.ClassicalLanglands.DModule.BiInduction

/-!
# The derived tensor product in one variable

The tensor product over a field of complexes of D-modules sends sequences that split in every
degree, in either variable, to short exact sequences.  Hence the inverse image of a triangulated
property along the derived tensor product with a fixed object is triangulated.  All that does not
concern D-modules is proved for variable categories.

## Main statements

* `SatakeTheory.SixOperations.isTriangulated_inverseImage_sectL_derivedTensorProduct`
* `SatakeTheory.SixOperations.isTriangulated_inverseImage_sectR_derivedTensorProduct`
-/

noncomputable section

universe w w' v v' v'' u u' u''

open CategoryTheory Limits Pretriangulated HomologicalComplex Opposite TopologicalSpace

namespace SatakeTheory.SixOperations

section General

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]
  {E : Type u'} [Category.{v'} E] [Abelian E] [HasDerivedCategory.{w'} E]
  {T : Type u''} [Category.{v''} T] [HasZeroObject T] [HasShift T ℤ] [Preadditive T]
  [∀ n : ℤ, (shiftFunctor T n).Additive] [Pretriangulated T]
  {A : Type*} [Category A] [Abelian A]
  {G : CochainComplex C ℤ × CochainComplex C ℤ ⥤ CochainComplex E ℤ}
  (hG : ((quasiIso C (ComplexShape.up ℤ)).prod (quasiIso C (ComplexShape.up ℤ))).IsInvertedBy
    (G ⋙ DerivedCategory.Q))
  {K : CochainComplex C ℤ × CochainComplex C ℤ ⥤ CochainComplex A ℤ} {F : A ⥤ E} [F.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  (hK : G = K ⋙ F.mapHomologicalComplex (ComplexShape.up ℤ))
  (H : DerivedCategory E ⥤ T) [H.CommShift ℤ] [H.IsTriangulated]
  (P : ObjectProperty T) [P.IsTriangulated] [P.IsClosedUnderIsomorphisms]
  (N : DerivedCategory C)

include hG in
omit [HasDerivedCategory C] in
/-- A bifunctor inverting pairs of quasi-isomorphisms takes them to quasi-isomorphisms. -/
theorem quasiIso_map_of_isInvertedBy {K L : CochainComplex C ℤ × CochainComplex C ℤ} (φ : K ⟶ L)
    (h₁ : QuasiIso φ.1) (h₂ : QuasiIso φ.2) : QuasiIso (G.map φ) :=
  (DerivedCategory.isIso_Q_map_iff_quasiIso (C := E) _).1 (hG φ ⟨h₁, h₂⟩)

include hK in
/-- The inverse image of a triangulated property under a derived bifunctor in its first variable is
triangulated, if the bifunctor of complexes is exact on sequences that split in every degree. -/
theorem isTriangulated_inverseImage_sectL
    [∀ L : CochainComplex C ℤ, (Prod.sectL _ L ⋙ K).PreservesZeroMorphisms]
    (hsplit : ∀ (L : CochainComplex C ℤ) (S : ShortComplex (CochainComplex C ℤ)),
      (∀ n, (S.map (eval C (ComplexShape.up ℤ) n)).Splitting) → ∀ n,
        ((S.map (Prod.sectL _ L ⋙ K)).map (eval A (ComplexShape.up ℤ) n)).ShortExact) :
    (P.inverseImage (Prod.sectL _ N ⋙ Localization.lift (G ⋙ DerivedCategory.Q) hG
      (DerivedCategory.Q.prod DerivedCategory.Q) ⋙ H)).IsTriangulated := by
  subst hK
  let L := DerivedCategory.Q.objPreimage N
  exact DerivedCategory.isTriangulated_inverseImage
    (G := (Prod.sectL _ L ⋙ K) ⋙ F.mapHomologicalComplex (ComplexShape.up ℤ))
    (fun _ _ _ hφ => quasiIso_map_of_isInvertedBy hG _ hφ (inferInstanceAs (QuasiIso (𝟙 _))))
    (fun S σ => shortExact_of_degreewise_shortExact _ fun n => (hsplit L S σ n).map_of_exact F) H
    (sectLFactors ((Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight
      (Localization.fac (_ ⋙ DerivedCategory.Q) hG (DerivedCategory.Q.prod DerivedCategory.Q)) H)
      (DerivedCategory.Q.objObjPreimageIso N)) P

include hK in
/-- The same in the second variable. -/
theorem isTriangulated_inverseImage_sectR
    [∀ L : CochainComplex C ℤ, (Prod.sectR L _ ⋙ K).PreservesZeroMorphisms]
    (hsplit : ∀ (L : CochainComplex C ℤ) (S : ShortComplex (CochainComplex C ℤ)),
      (∀ n, (S.map (eval C (ComplexShape.up ℤ) n)).Splitting) → ∀ n,
        ((S.map (Prod.sectR L _ ⋙ K)).map (eval A (ComplexShape.up ℤ) n)).ShortExact) :
    (P.inverseImage (Prod.sectR N _ ⋙ Localization.lift (G ⋙ DerivedCategory.Q) hG
      (DerivedCategory.Q.prod DerivedCategory.Q) ⋙ H)).IsTriangulated := by
  subst hK
  let L := DerivedCategory.Q.objPreimage N
  exact DerivedCategory.isTriangulated_inverseImage
    (G := (Prod.sectR L _ ⋙ K) ⋙ F.mapHomologicalComplex (ComplexShape.up ℤ))
    (fun _ _ _ hφ => quasiIso_map_of_isInvertedBy hG _ (inferInstanceAs (QuasiIso (𝟙 _))) hφ)
    (fun S σ => shortExact_of_degreewise_shortExact _ fun n => (hsplit L S σ n).map_of_exact F) H
    (sectRFactors ((Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight
      (Localization.fac (_ ⋙ DerivedCategory.Q) hG (DerivedCategory.Q.prod DerivedCategory.Q)) H)
      (DerivedCategory.Q.objObjPreimageIso N)) P

end General

section Modules

variable {k : Type u} [CommRing k] (S : ShortComplex (CochainComplex (ModuleCat.{u} k) ℤ))
  (σ : ∀ n, (S.map (eval _ (ComplexShape.up ℤ) n)).Splitting)
  {K : CochainComplex (ModuleCat.{u} k) ℤ} {e : K ⟶ K} (he : e = 𝟙 K) (n : ℤ)

/-- A splitting of modules, on elements. -/
theorem injective_surjective_exact {S : ShortComplex (ModuleCat.{u} k)} (σ : S.Splitting) :
    Function.Injective S.f ∧ Function.Surjective S.g ∧ Function.Exact S.f S.g :=
  ⟨(ModuleCat.mono_iff_injective _).1 σ.shortExact.mono_f,
    (ModuleCat.epi_iff_surjective _).1 σ.shortExact.epi_g,
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1 σ.exact⟩

include σ he in
/-- The tensor product with a complex keeps sequences that split in every degree exact. -/
theorem injective_surjective_exact_tensorHom_left :
    Function.Injective ((tensorHom S.f e).f n) ∧ Function.Surjective ((tensorHom S.g e).f n) ∧
      Function.Exact ((tensorHom S.f e).f n) ((tensorHom S.g e).f n) := by
  subst he
  exact injective_surjective_exact (mapBifunctorSplitting₁ (ComplexShape.up ℤ)
    (MonoidalCategory.curriedTensor (ModuleCat.{u} k)) S K σ n)

include σ he in
/-- The same in the second variable. -/
theorem injective_surjective_exact_tensorHom_right :
    Function.Injective ((tensorHom e S.f).f n) ∧ Function.Surjective ((tensorHom e S.g).f n) ∧
      Function.Exact ((tensorHom e S.f).f n) ((tensorHom e S.g).f n) := by
  subst he
  exact injective_surjective_exact (mapBifunctorSplitting₂ (ComplexShape.up ℤ)
    (MonoidalCategory.curriedTensor (ModuleCat.{u} k)) K S σ n)

/-- Presheaves of modules exact on every open are exact. -/
theorem shortExact_of_forall {X : TopCat.{u}} {R : (Opens X)ᵒᵖ ⥤ RingCat.{u}}
    (S : ShortComplex (PresheafOfModules.{u} R))
    (h : ∀ U, Function.Injective (S.f.app U) ∧ Function.Surjective (S.g.app U) ∧
      Function.Exact (S.f.app U) (S.g.app U)) : S.ShortExact :=
  .mk' ((ClassicalLanglands.DerivedTensor.exact_iff_forall_function_exact S).2 fun U => (h U).2.2)
    (PresheafOfModules.mono_of_injective fun U => (h U).1)
    (PresheafOfModules.epi_of_surjective fun U => (h U).2.1)

end Modules

section Operators

open AlgebraicGeometry DerivedGeometry ClassicalLanglands

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k)))

instance (L : CochainComplex (SheafOfModules.{u} (differentialOperatorSheaf X)) ℤ) :
    (Prod.sectL _ L ⋙ externalFunctor X).PreservesZeroMorphisms where
  map_zero K K' := by
    ext n U z
    exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (externalSections_ext
      (f := (externalMapSections (0 : K ⟶ K') (𝟙 L) U.unop).f n) (g := 0) fun p q h a b =>
        (externalMapSections_tmul _ _ h a b).trans
          ((congrArg _ (TensorProduct.zero_tmul _ _)).trans (map_zero _)))) z

instance (L : CochainComplex (SheafOfModules.{u} (differentialOperatorSheaf X)) ℤ) :
    (Prod.sectR L _ ⋙ externalFunctor X).PreservesZeroMorphisms where
  map_zero K K' := by
    ext n U z
    exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (externalSections_ext
      (f := (externalMapSections (𝟙 L) (0 : K ⟶ K') U.unop).f n) (g := 0) fun p q h a b =>
        (externalMapSections_tmul _ _ h a b).trans
          ((congrArg _ (TensorProduct.tmul_zero _ _)).trans (map_zero _)))) z

instance : (biModuleSheafify X).IsLeftAdjoint :=
  (PresheafOfModules.sheafificationAdjunction (toBiOperatorSheaf X)).isLeftAdjoint

variable [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  (P : ObjectProperty (DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X))))
  [P.IsTriangulated] [P.IsClosedUnderIsomorphisms]
  (N : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X)))

/-- The objects whose derived tensor product with `N` has a triangulated property are closed under
triangles. -/
theorem isTriangulated_inverseImage_sectL_derivedTensorProduct :
    (P.inverseImage (Prod.sectL _ N ⋙ derivedTensorProduct X)).IsTriangulated := by
  let := HasDerivedCategory.standard (SheafOfModules.{u} (biOperatorSheaf X))
  exact isTriangulated_inverseImage_sectL (externalTensor_isInvertedBy X) (K := externalFunctor X)
    (F := biModuleSheafify X) rfl
    (RelativeBimodule.derivedTensor (biConstantsHom X) (bidifferentialBimodule X)) P N
    fun L S σ n => shortExact_of_forall _ fun U =>
      injective_surjective_exact_tensorHom_left
        (S.map ((linearSections X U.unop).mapHomologicalComplex (ComplexShape.up ℤ)))
        (fun p => (σ p).map (linearSections X U.unop))
        (CategoryTheory.Functor.map_id ((linearSections X U.unop).mapHomologicalComplex _) L) n

/-- The same in the second variable. -/
theorem isTriangulated_inverseImage_sectR_derivedTensorProduct :
    (P.inverseImage (Prod.sectR N _ ⋙ derivedTensorProduct X)).IsTriangulated := by
  let := HasDerivedCategory.standard (SheafOfModules.{u} (biOperatorSheaf X))
  exact isTriangulated_inverseImage_sectR (externalTensor_isInvertedBy X) (K := externalFunctor X)
    (F := biModuleSheafify X) rfl
    (RelativeBimodule.derivedTensor (biConstantsHom X) (bidifferentialBimodule X)) P N
    fun L S σ n => shortExact_of_forall _ fun U =>
      injective_surjective_exact_tensorHom_right
        (S.map ((linearSections X U.unop).mapHomologicalComplex (ComplexShape.up ℤ)))
        (fun p => (σ p).map (linearSections X U.unop))
        (CategoryTheory.Functor.map_id ((linearSections X U.unop).mapHomologicalComplex _) L) n

end Operators

end SatakeTheory.SixOperations
