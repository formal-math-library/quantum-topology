/-
Associativity and symmetry of derived external products.
-/
import Canon.AlgebraicGeometry.EquivariantSheaf.DerivedTensor
import Canon.Lemmas.Algebra.Homology.Map2CochainComplex
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.ExternalProductColimit

/-!
# Associativity and symmetry of derived external products

On derived categories external products are associative and symmetric up to derived pullback
along the reindexing morphisms of products, naturally in all variables.

## Main results

* `KernelCalculus.AlgebraicGeometry.GradedRingDiagram.derivedExternalProductAssoc`
* `KernelCalculus.AlgebraicGeometry.GradedRingDiagram.derivedExternalProductSwap`
-/

open CategoryTheory CategoryTheory.Linear CategoryTheory.Limits ComplexShape HomologicalComplex

noncomputable section

namespace KernelCalculus.CategoryTheory.Functor

open _root_.CategoryTheory.Functor

universe w v u

variable {A₁ A₂ A₃ A₁₂ A₂₃ A₀ A₄ : Type u} [Category.{v} A₁] [Category.{v} A₂] [Category.{v} A₃]
  [Category.{v} A₁₂] [Category.{v} A₂₃] [Category.{v} A₀] [Category.{v} A₄]
  [Abelian A₁] [Abelian A₂] [Abelian A₃] [Abelian A₁₂] [Abelian A₂₃] [Abelian A₀] [Abelian A₄]
  [HasDerivedCategory.{w} A₁] [HasDerivedCategory.{w} A₂] [HasDerivedCategory.{w} A₃]
  [HasDerivedCategory.{w} A₁₂] [HasDerivedCategory.{w} A₂₃] [HasDerivedCategory.{w} A₀]
  [HasDerivedCategory.{w} A₄]

section Lifting

variable [∀ K : HomologicalComplex₂ A₁₂ (up ℤ) (up ℤ), K.HasTotal (up ℤ)]

/-- The functor localising the total complexes of a bifunctor lifts the bifunctor on complexes. -/
@[instance_reducible]
def liftingOfTotal {F : A₁ ⥤ A₂ ⥤ A₁₂} [F.Additive] [∀ X, (F.obj X).Additive]
    {T : CochainComplex A₁ ℤ ⥤ CochainComplex A₂ ℤ ⥤ CochainComplex A₁₂ ℤ}
    (hT : T = F.mapBifunctorHomologicalComplex (up ℤ) (up ℤ) ⋙
      (whiskeringRight _ _ _).obj (HomologicalComplex₂.totalFunctor A₁₂ (up ℤ) (up ℤ) (up ℤ)))
    (h : MorphismProperty.IsInvertedBy₂ (quasiIso A₁ (up ℤ)) (quasiIso A₂ (up ℤ))
      (T ⋙ (whiskeringRight _ _ _).obj DerivedCategory.Q))
    {L : DerivedCategory A₁ ⥤ DerivedCategory A₂ ⥤ DerivedCategory A₁₂}
    (hL : L = Localization.lift₂ _ h DerivedCategory.Q DerivedCategory.Q) :
    Localization.Lifting₂ DerivedCategory.Q DerivedCategory.Q
      (quasiIso A₁ (up ℤ)) (quasiIso A₂ (up ℤ))
      (F.map₂CochainComplex ⋙ (whiskeringRight _ _ _).obj DerivedCategory.Q) L where
  iso := by
    subst hL
    exact Localization.Lifting₂.iso DerivedCategory.Q DerivedCategory.Q
        (quasiIso A₁ (up ℤ)) (quasiIso A₂ (up ℤ))
        (T ⋙ (whiskeringRight _ _ _).obj DerivedCategory.Q)
        (Localization.lift₂ _ h DerivedCategory.Q DerivedCategory.Q) ≪≫
      isoWhiskerRight (eqToIso hT ≪≫ map₂CochainComplexIsoTotal F) _

end Lifting

variable [∀ K : HomologicalComplex₂ A₁₂ (up ℤ) (up ℤ), K.HasTotal (up ℤ)]
  [∀ K : HomologicalComplex₂ A₂₃ (up ℤ) (up ℤ), K.HasTotal (up ℤ)]
  [∀ K : HomologicalComplex₂ A₀ (up ℤ) (up ℤ), K.HasTotal (up ℤ)]
  [∀ K : HomologicalComplex₂ A₄ (up ℤ) (up ℤ), K.HasTotal (up ℤ)]

/-- An associator of bifunctors gives one of the bifunctors that localise their total complexes. -/
theorem nonempty_associator_of_total
    {F₁₂ : A₁ ⥤ A₂ ⥤ A₁₂} [F₁₂.Additive] [∀ X, (F₁₂.obj X).Additive]
    {T₁₂ : CochainComplex A₁ ℤ ⥤ CochainComplex A₂ ℤ ⥤ CochainComplex A₁₂ ℤ}
    (hT₁₂ : T₁₂ = F₁₂.mapBifunctorHomologicalComplex (up ℤ) (up ℤ) ⋙
      (whiskeringRight _ _ _).obj (HomologicalComplex₂.totalFunctor A₁₂ (up ℤ) (up ℤ) (up ℤ)))
    (h₁₂ : MorphismProperty.IsInvertedBy₂ (quasiIso A₁ (up ℤ)) (quasiIso A₂ (up ℤ))
      (T₁₂ ⋙ (whiskeringRight _ _ _).obj DerivedCategory.Q))
    {L₁₂ : DerivedCategory A₁ ⥤ DerivedCategory A₂ ⥤ DerivedCategory A₁₂}
    (hL₁₂ : L₁₂ = Localization.lift₂ _ h₁₂ DerivedCategory.Q DerivedCategory.Q)
    {G : A₁₂ ⥤ A₃ ⥤ A₄} [G.Additive] [∀ X, (G.obj X).Additive]
    [∀ (J : Type) (X : A₃), PreservesColimitsOfShape (Discrete J) (G.flip.obj X)]
    {T : CochainComplex A₁₂ ℤ ⥤ CochainComplex A₃ ℤ ⥤ CochainComplex A₄ ℤ}
    (hT : T = G.mapBifunctorHomologicalComplex (up ℤ) (up ℤ) ⋙
      (whiskeringRight _ _ _).obj (HomologicalComplex₂.totalFunctor A₄ (up ℤ) (up ℤ) (up ℤ)))
    (h : MorphismProperty.IsInvertedBy₂ (quasiIso A₁₂ (up ℤ)) (quasiIso A₃ (up ℤ))
      (T ⋙ (whiskeringRight _ _ _).obj DerivedCategory.Q))
    {L : DerivedCategory A₁₂ ⥤ DerivedCategory A₃ ⥤ DerivedCategory A₄}
    (hL : L = Localization.lift₂ _ h DerivedCategory.Q DerivedCategory.Q)
    {G₂₃ : A₂ ⥤ A₃ ⥤ A₂₃} [G₂₃.Additive] [∀ X, (G₂₃.obj X).Additive]
    {T₂₃ : CochainComplex A₂ ℤ ⥤ CochainComplex A₃ ℤ ⥤ CochainComplex A₂₃ ℤ}
    (hT₂₃ : T₂₃ = G₂₃.mapBifunctorHomologicalComplex (up ℤ) (up ℤ) ⋙
      (whiskeringRight _ _ _).obj (HomologicalComplex₂.totalFunctor A₂₃ (up ℤ) (up ℤ) (up ℤ)))
    (h₂₃ : MorphismProperty.IsInvertedBy₂ (quasiIso A₂ (up ℤ)) (quasiIso A₃ (up ℤ))
      (T₂₃ ⋙ (whiskeringRight _ _ _).obj DerivedCategory.Q))
    {L₂₃ : DerivedCategory A₂ ⥤ DerivedCategory A₃ ⥤ DerivedCategory A₂₃}
    (hL₂₃ : L₂₃ = Localization.lift₂ _ h₂₃ DerivedCategory.Q DerivedCategory.Q)
    {F : A₁ ⥤ A₂₃ ⥤ A₀} [F.Additive] [∀ X, (F.obj X).Additive]
    [∀ (J : Type) (X : A₁), PreservesColimitsOfShape (Discrete J) (F.obj X)]
    {T₀ : CochainComplex A₁ ℤ ⥤ CochainComplex A₂₃ ℤ ⥤ CochainComplex A₀ ℤ}
    (hT₀ : T₀ = F.mapBifunctorHomologicalComplex (up ℤ) (up ℤ) ⋙
      (whiskeringRight _ _ _).obj (HomologicalComplex₂.totalFunctor A₀ (up ℤ) (up ℤ) (up ℤ)))
    (h₀ : MorphismProperty.IsInvertedBy₂ (quasiIso A₁ (up ℤ)) (quasiIso A₂₃ (up ℤ))
      (T₀ ⋙ (whiskeringRight _ _ _).obj DerivedCategory.Q))
    {L₀ : DerivedCategory A₁ ⥤ DerivedCategory A₂₃ ⥤ DerivedCategory A₀}
    (hL₀ : L₀ = Localization.lift₂ _ h₀ DerivedCategory.Q DerivedCategory.Q)
    (R : A₀ ⥤ A₄) [R.Additive] [∀ J : Type, PreservesColimitsOfShape (Discrete J) R]
    [PreservesFiniteLimits R] [PreservesFiniteColimits R]
    (e : bifunctorComp₁₂ F₁₂ G ≅ bifunctorComp₂₃ (F ⋙ (whiskeringRight _ _ _).obj R) G₂₃) :
    Nonempty (bifunctorComp₁₂ L₁₂ L ≅
      bifunctorComp₂₃ (L₀ ⋙ (whiskeringRight _ _ _).obj R.mapDerivedCategory) L₂₃) := by
  let := liftingOfTotal hT₁₂ h₁₂ hL₁₂
  let := liftingOfTotal hT h hL
  let := liftingOfTotal hT₂₃ h₂₃ hL₂₃
  let := liftingOfTotal hT₀ h₀ hL₀
  exact ⟨map₂LocalizedAssociator (L₁ := DerivedCategory.Q) (L₂ := DerivedCategory.Q)
    (L₃ := DerivedCategory.Q) (L₁₂ := DerivedCategory.Q) (L₂₃ := DerivedCategory.Q)
    (quasiIso A₁ (up ℤ)) (quasiIso A₂ (up ℤ)) R R.mapDerivedCategoryFactors
    (quasiIso A₃ (up ℤ)) (quasiIso A₁₂ (up ℤ)) (quasiIso A₂₃ (up ℤ)) e _ _ _ _⟩

/-- A symmetry of bifunctors gives one of the bifunctors that localise their total complexes. -/
theorem nonempty_swap_of_total
    {F : A₁ ⥤ A₂ ⥤ A₄} [F.Additive] [∀ X, (F.obj X).Additive]
    {T : CochainComplex A₁ ℤ ⥤ CochainComplex A₂ ℤ ⥤ CochainComplex A₄ ℤ}
    (hT : T = F.mapBifunctorHomologicalComplex (up ℤ) (up ℤ) ⋙
      (whiskeringRight _ _ _).obj (HomologicalComplex₂.totalFunctor A₄ (up ℤ) (up ℤ) (up ℤ)))
    (h : MorphismProperty.IsInvertedBy₂ (quasiIso A₁ (up ℤ)) (quasiIso A₂ (up ℤ))
      (T ⋙ (whiskeringRight _ _ _).obj DerivedCategory.Q))
    {L : DerivedCategory A₁ ⥤ DerivedCategory A₂ ⥤ DerivedCategory A₄}
    (hL : L = Localization.lift₂ _ h DerivedCategory.Q DerivedCategory.Q)
    {F₀ : A₂ ⥤ A₁ ⥤ A₀} [F₀.Additive] [∀ X, (F₀.obj X).Additive]
    {T₀ : CochainComplex A₂ ℤ ⥤ CochainComplex A₁ ℤ ⥤ CochainComplex A₀ ℤ}
    (hT₀ : T₀ = F₀.mapBifunctorHomologicalComplex (up ℤ) (up ℤ) ⋙
      (whiskeringRight _ _ _).obj (HomologicalComplex₂.totalFunctor A₀ (up ℤ) (up ℤ) (up ℤ)))
    (h₀ : MorphismProperty.IsInvertedBy₂ (quasiIso A₂ (up ℤ)) (quasiIso A₁ (up ℤ))
      (T₀ ⋙ (whiskeringRight _ _ _).obj DerivedCategory.Q))
    {L₀ : DerivedCategory A₂ ⥤ DerivedCategory A₁ ⥤ DerivedCategory A₀}
    (hL₀ : L₀ = Localization.lift₂ _ h₀ DerivedCategory.Q DerivedCategory.Q)
    (R : A₀ ⥤ A₄) [R.Additive] [∀ J : Type, PreservesColimitsOfShape (Discrete J) R]
    [PreservesFiniteLimits R] [PreservesFiniteColimits R]
    (e : F ≅ F₀.flip ⋙ (whiskeringRight _ _ _).obj R) :
    Nonempty (L ≅ L₀.flip ⋙ (whiskeringRight _ _ _).obj R.mapDerivedCategory) := by
  let := liftingOfTotal hT h hL
  let := liftingOfTotal hT₀ h₀ hL₀
  exact ⟨map₂LocalizedSwap (L₁ := DerivedCategory.Q) (L₂ := DerivedCategory.Q)
    (quasiIso A₁ (up ℤ)) (quasiIso A₂ (up ℤ)) R R.mapDerivedCategoryFactors e _ _⟩

end KernelCalculus.CategoryTheory.Functor

namespace KernelCalculus.AlgebraicGeometry.GradedRingDiagram

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.GradedRingDiagram

variable {P Q S : Type} [Preorder P] [Preorder Q] [Preorder S] (X : GradedRingDiagram P)
  (Y : GradedRingDiagram Q) (Z : GradedRingDiagram S)

attribute [local instance 10000] Preadditive.preadditiveHasZeroMorphisms Abelian.toPreadditive in
instance derivedExternalProductLifting :
    Localization.Lifting₂ DerivedCategory.Q DerivedCategory.Q
      (quasiIso X.Modules (up ℤ)) (quasiIso Y.Modules (up ℤ))
      ((externalProduct X Y).map₂CochainComplex ⋙
        (Functor.whiskeringRight _ _ _).obj DerivedCategory.Q)
      (derivedExternalProduct X Y) :=
  CategoryTheory.Functor.liftingOfTotal (F := externalProduct X Y) (T := externalTotal X Y) rfl
    (isInvertedBy₂_externalTotal X Y) (L := derivedExternalProduct X Y) rfl

section Assoc

/-- The derived external product is associative up to restriction. -/
theorem nonempty_derivedExternalProductAssocRestrict :
    Nonempty (bifunctorComp₁₂ (derivedExternalProduct X Y) (derivedExternalProduct (X.prod Y) Z) ≅
      bifunctorComp₂₃ (derivedExternalProduct X (Y.prod Z) ⋙
          (Functor.whiskeringRight _ _ _).obj
            (RightModule.restrict (k := ℂ) (Map.prodAssocFunctor X Y Z)).mapDerivedCategory)
        (derivedExternalProduct Y Z)) :=
  CategoryTheory.Functor.nonempty_associator_of_total
    (T₁₂ := externalTotal X Y) rfl (isInvertedBy₂_externalTotal X Y)
    (L₁₂ := derivedExternalProduct X Y) rfl
    (T := externalTotal (X.prod Y) Z) rfl (isInvertedBy₂_externalTotal (X.prod Y) Z)
    (L := derivedExternalProduct (X.prod Y) Z) rfl
    (T₂₃ := externalTotal Y Z) rfl (isInvertedBy₂_externalTotal Y Z)
    (L₂₃ := derivedExternalProduct Y Z) rfl
    (T₀ := externalTotal X (Y.prod Z)) rfl (isInvertedBy₂_externalTotal X (Y.prod Z))
    (L₀ := derivedExternalProduct X (Y.prod Z)) rfl
    (RightModule.restrict (k := ℂ) (Map.prodAssocFunctor X Y Z)) (externalProductAssoc X Y Z)

/-- The derived external product is associative up to restriction. -/
def derivedExternalProductAssocRestrict :
    bifunctorComp₁₂ (derivedExternalProduct X Y) (derivedExternalProduct (X.prod Y) Z) ≅
      bifunctorComp₂₃ (derivedExternalProduct X (Y.prod Z) ⋙
          (Functor.whiskeringRight _ _ _).obj
            (RightModule.restrict (k := ℂ) (Map.prodAssocFunctor X Y Z)).mapDerivedCategory)
        (derivedExternalProduct Y Z) :=
  (nonempty_derivedExternalProductAssocRestrict X Y Z).some

/-- **Derived external products are associative**, naturally in the three variables. -/
def derivedExternalProductAssoc :
    bifunctorComp₁₂ (derivedExternalProduct X Y) (derivedExternalProduct (X.prod Y) Z) ≅
      bifunctorComp₂₃ (derivedExternalProduct X (Y.prod Z) ⋙
          (Functor.whiskeringRight _ _ _).obj (derivedPullback (Map.prodAssoc X Y Z)))
        (derivedExternalProduct Y Z) :=
  derivedExternalProductAssocRestrict X Y Z ≪≫
    (bifunctorComp₂₃Functor.mapIso (Functor.isoWhiskerLeft (derivedExternalProduct X (Y.prod Z))
      ((Functor.whiskeringRight _ _ _).mapIso (derivedPullbackIsoRestrict (Map.prodAssoc X Y Z)
        (Map.bijective_prodAssoc_app X Y Z)).symm))).app (derivedExternalProduct Y Z)

end Assoc

section Swap

/-- The derived external product is symmetric up to restriction. -/
theorem nonempty_derivedExternalProductSwapRestrict :
    Nonempty (derivedExternalProduct X Y ≅
      (derivedExternalProduct Y X).flip ⋙ (Functor.whiskeringRight _ _ _).obj
        (RightModule.restrict (k := ℂ) (Map.swapFunctor X Y)).mapDerivedCategory) :=
  CategoryTheory.Functor.nonempty_swap_of_total
    (T := externalTotal X Y) rfl (isInvertedBy₂_externalTotal X Y)
    (L := derivedExternalProduct X Y) rfl
    (T₀ := externalTotal Y X) rfl (isInvertedBy₂_externalTotal Y X)
    (L₀ := derivedExternalProduct Y X) rfl
    (RightModule.restrict (k := ℂ) (Map.swapFunctor X Y)) (externalProductSwap X Y)

/-- The derived external product is symmetric up to restriction. -/
def derivedExternalProductSwapRestrict :
    derivedExternalProduct X Y ≅
      (derivedExternalProduct Y X).flip ⋙ (Functor.whiskeringRight _ _ _).obj
        (RightModule.restrict (k := ℂ) (Map.swapFunctor X Y)).mapDerivedCategory :=
  (nonempty_derivedExternalProductSwapRestrict X Y).some

/-- **Derived external products are symmetric**, naturally in both variables. -/
def derivedExternalProductSwap :
    derivedExternalProduct X Y ≅
      (derivedExternalProduct Y X).flip ⋙
        (Functor.whiskeringRight _ _ _).obj (derivedPullback (Map.swap X Y)) :=
  derivedExternalProductSwapRestrict X Y ≪≫
    Functor.isoWhiskerLeft (derivedExternalProduct Y X).flip
      ((Functor.whiskeringRight _ _ _).mapIso
        (derivedPullbackIsoRestrict (Map.swap X Y) (Map.bijective_swap_app X Y)).symm)

end Swap

end KernelCalculus.AlgebraicGeometry.GradedRingDiagram

end
