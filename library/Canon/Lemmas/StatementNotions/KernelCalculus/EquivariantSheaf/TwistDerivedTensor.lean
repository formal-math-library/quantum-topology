/-
Derived external and tensor products of twisted objects.
-/
import Canon.AlgebraicGeometry.EquivariantSheaf.DerivedTensor
import Canon.Lemmas.Algebra.Homology.MapBifunctorTransport
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.TwistExternalProduct

/-!
# Derived external and tensor products of twisted objects

For `a + b = c` the derived external and tensor products of `A{a}` and `B{b}` are those of `A`
and `B`, twisted by `c`.

## Main results

* `KernelCalculus.AlgebraicGeometry.GradedRingDiagram.derivedTwistZeroIso`
* `KernelCalculus.AlgebraicGeometry.GradedRingDiagram.derivedExternalProductTwistIso`
* `KernelCalculus.AlgebraicGeometry.GradedRingDiagram.derivedTensorTwistIso`,
  `derivedTensorTwistLeftIso`, `derivedTensorTwistRightIso` -/

open CategoryTheory Limits ComplexShape

noncomputable section

namespace KernelCalculus.CategoryTheory.Functor

open _root_.CategoryTheory.Functor

universe w₁ w₂ w₃

variable {A B C : Type*} [Category* A] [Category* B] [Category* C] [Abelian A] [Abelian B]
  [Abelian C] [HasDerivedCategory.{w₁} A] [HasDerivedCategory.{w₂} B] [HasDerivedCategory.{w₃} C]
  (T : CochainComplex A ℤ ⥤ CochainComplex B ℤ ⥤ CochainComplex C ℤ)
  (E : DerivedCategory A ⥤ DerivedCategory B ⥤ DerivedCategory C)
  [Localization.Lifting₂ DerivedCategory.Q DerivedCategory.Q
    (HomologicalComplex.quasiIso A (up ℤ)) (HomologicalComplex.quasiIso B (up ℤ))
    (T ⋙ (whiskeringRight _ _ _).obj DerivedCategory.Q) E]
  (H₁ : A ⥤ A) [H₁.Additive] [PreservesFiniteLimits H₁] [PreservesFiniteColimits H₁]
  (H₂ : B ⥤ B) [H₂.Additive] [PreservesFiniteLimits H₂] [PreservesFiniteColimits H₂]
  (H₃ : C ⥤ C) [H₃.Additive] [PreservesFiniteLimits H₃] [PreservesFiniteColimits H₃]
  (e : H₁.mapHomologicalComplex (up ℤ) ⋙ T ⋙
      (whiskeringLeft _ _ _).obj (H₂.mapHomologicalComplex (up ℤ)) ≅
    T ⋙ (whiskeringRight _ _ _).obj (H₃.mapHomologicalComplex (up ℤ)))

/-- Exact functors exchanged with a bifunctor on complexes, on the classes of complexes. -/
def exchangeLiftIso :
    (((whiskeringLeft₂ _).obj DerivedCategory.Q).obj DerivedCategory.Q).obj
        (H₁.mapDerivedCategory ⋙ E ⋙ (whiskeringLeft _ _ _).obj H₂.mapDerivedCategory) ≅
      (((whiskeringLeft₂ _).obj DerivedCategory.Q).obj DerivedCategory.Q).obj
        (E ⋙ (whiskeringRight _ _ _).obj H₃.mapDerivedCategory) :=
  isoWhiskerRight H₁.mapDerivedCategoryFactors
      (E ⋙ (whiskeringLeft _ _ _).obj H₂.mapDerivedCategory ⋙
        (whiskeringLeft _ _ _).obj DerivedCategory.Q) ≪≫
    isoWhiskerLeft (H₁.mapHomologicalComplex (up ℤ) ⋙ DerivedCategory.Q ⋙ E)
      ((whiskeringLeft _ _ _).mapIso H₂.mapDerivedCategoryFactors) ≪≫
    isoWhiskerLeft (H₁.mapHomologicalComplex (up ℤ))
      (isoWhiskerRight (Localization.Lifting₂.iso DerivedCategory.Q DerivedCategory.Q
        (HomologicalComplex.quasiIso A (up ℤ))
        (HomologicalComplex.quasiIso B (up ℤ))
        (T ⋙ (whiskeringRight _ _ _).obj DerivedCategory.Q) E)
        ((whiskeringLeft _ _ _).obj (H₂.mapHomologicalComplex (up ℤ)))) ≪≫
    isoWhiskerRight e ((whiskeringRight _ _ _).obj DerivedCategory.Q) ≪≫
    isoWhiskerLeft T ((whiskeringRight _ _ _).mapIso H₃.mapDerivedCategoryFactors.symm) ≪≫
    isoWhiskerRight (Localization.Lifting₂.iso DerivedCategory.Q DerivedCategory.Q
        (HomologicalComplex.quasiIso A (up ℤ))
        (HomologicalComplex.quasiIso B (up ℤ))
        (T ⋙ (whiskeringRight _ _ _).obj DerivedCategory.Q) E).symm
      ((whiskeringRight _ _ _).obj H₃.mapDerivedCategory)

end KernelCalculus.CategoryTheory.Functor

namespace KernelCalculus.AlgebraicGeometry.GradedRingDiagram

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.GradedRingDiagram

variable {P Q : Type} [Preorder P] [Preorder Q] (X : GradedRingDiagram P)
  (Y : GradedRingDiagram Q)

/-- The twist by zero on the derived category is the identity. -/
def derivedTwistZeroIso : X.derivedTwist 0 ≅ 𝟭 (DerivedCategory X.Modules) :=
  (CochainComplex.descendMapIso (X.twist 0)).symm ≪≫
    CochainComplex.descendNatIso (NatIso.mapHomologicalComplex twistZeroFunctorIso (up ℤ) ≪≫
      Functor.mapHomologicalComplexIdIso _ _) ≪≫
    CochainComplex.descendId

instance : Localization.Lifting₂ DerivedCategory.Q DerivedCategory.Q
    (HomologicalComplex.quasiIso X.Modules (up ℤ)) (HomologicalComplex.quasiIso Y.Modules (up ℤ))
    (externalTotal X Y ⋙ (Functor.whiskeringRight _ _ _).obj DerivedCategory.Q)
    (derivedExternalProduct X Y) :=
  Localization.instLifting₂Lift₂ _ (isInvertedBy₂_externalTotal X Y) DerivedCategory.Q
    DerivedCategory.Q

variable {a b c : ℤ} (h : a + b = c)

/-- The total external products of twisted complexes. -/
def externalTotalTwistIso :
    (X.twist a).mapHomologicalComplex (up ℤ) ⋙ externalTotal X Y ⋙
        (Functor.whiskeringLeft _ _ _).obj ((Y.twist b).mapHomologicalComplex (up ℤ)) ≅
      externalTotal X Y ⋙ (Functor.whiskeringRight _ _ _).obj
        (((X.prod Y).twist c).mapHomologicalComplex (up ℤ)) :=
  Functor.mapBifunctorTotalTransportIso (externalProductTwistIso X Y h)

/-- The external product of twisted objects, on the classes of complexes. -/
def derivedExternalProductTwistLiftIso :
    (((Functor.whiskeringLeft₂ _).obj DerivedCategory.Q).obj DerivedCategory.Q).obj
        (X.derivedTwist a ⋙ derivedExternalProduct X Y ⋙
          (Functor.whiskeringLeft _ _ _).obj (Y.derivedTwist b)) ≅
      (((Functor.whiskeringLeft₂ _).obj DerivedCategory.Q).obj DerivedCategory.Q).obj
        (derivedExternalProduct X Y ⋙
          (Functor.whiskeringRight _ _ _).obj ((X.prod Y).derivedTwist c)) :=
  CategoryTheory.Functor.exchangeLiftIso (externalTotal X Y) (derivedExternalProduct X Y)
    (X.twist a) (Y.twist b)
    ((X.prod Y).twist c) (externalTotalTwistIso X Y h)

/-- **The derived external product of twisted objects**, natural in both variables. -/
def derivedExternalProductTwistIso :
    X.derivedTwist a ⋙ derivedExternalProduct X Y ⋙
        (Functor.whiskeringLeft _ _ _).obj (Y.derivedTwist b) ≅
      derivedExternalProduct X Y ⋙
        (Functor.whiskeringRight _ _ _).obj ((X.prod Y).derivedTwist c) :=
  let F := (((Functor.whiskeringLeft₂ _).obj DerivedCategory.Q).obj DerivedCategory.Q).obj
    (derivedExternalProduct X Y ⋙
      (Functor.whiskeringRight _ _ _).obj ((X.prod Y).derivedTwist c))
  letI : Localization.Lifting₂ DerivedCategory.Q DerivedCategory.Q
      (HomologicalComplex.quasiIso X.Modules (up ℤ)) (HomologicalComplex.quasiIso Y.Modules (up ℤ))
      F (X.derivedTwist a ⋙ derivedExternalProduct X Y ⋙
        (Functor.whiskeringLeft _ _ _).obj (Y.derivedTwist b)) :=
    ⟨derivedExternalProductTwistLiftIso X Y h⟩
  letI : Localization.Lifting₂ DerivedCategory.Q DerivedCategory.Q
      (HomologicalComplex.quasiIso X.Modules (up ℤ)) (HomologicalComplex.quasiIso Y.Modules (up ℤ))
      F (derivedExternalProduct X Y ⋙
        (Functor.whiskeringRight _ _ _).obj ((X.prod Y).derivedTwist c)) :=
    ⟨Iso.refl _⟩
  Localization.lift₂NatIso DerivedCategory.Q DerivedCategory.Q
    (HomologicalComplex.quasiIso X.Modules (up ℤ)) (HomologicalComplex.quasiIso Y.Modules (up ℤ))
    F F _ _ (Iso.refl F)

/-- **The derived tensor product of twisted objects**, natural in both variables. -/
def derivedTensorTwistIso :
    X.derivedTwist a ⋙ derivedTensor X ⋙
        (Functor.whiskeringLeft _ _ _).obj (X.derivedTwist b) ≅
      derivedTensor X ⋙ (Functor.whiskeringRight _ _ _).obj (X.derivedTwist c) :=
  Functor.isoWhiskerRight (derivedExternalProductTwistIso X X h)
      ((Functor.whiskeringRight _ _ _).obj (derivedPullback (Map.diagonal X))) ≪≫
    Functor.isoWhiskerLeft (derivedExternalProduct X X) ((Functor.whiskeringRight _ _ _).mapIso
      (derivedTwistPullbackIso (Map.diagonal X) c))

/-- The derived tensor product commutes with twists of the first variable. -/
def derivedTensorTwistLeftIso (m : ℤ) :
    X.derivedTwist m ⋙ derivedTensor X ≅
      derivedTensor X ⋙ (Functor.whiskeringRight _ _ _).obj (X.derivedTwist m) :=
  (Functor.isoWhiskerLeft (X.derivedTwist m ⋙ derivedTensor X)
    ((Functor.whiskeringLeft _ _ _).mapIso (derivedTwistZeroIso X))).symm ≪≫
    derivedTensorTwistIso X (add_zero m)

/-- The derived tensor product commutes with twists of the second variable. -/
def derivedTensorTwistRightIso (m : ℤ) :
    derivedTensor X ⋙ (Functor.whiskeringLeft _ _ _).obj (X.derivedTwist m) ≅
      derivedTensor X ⋙ (Functor.whiskeringRight _ _ _).obj (X.derivedTwist m) :=
  (Functor.isoWhiskerRight (derivedTwistZeroIso X)
    (derivedTensor X ⋙ (Functor.whiskeringLeft _ _ _).obj (X.derivedTwist m))).symm ≪≫
    derivedTensorTwistIso X (zero_add m)

end KernelCalculus.AlgebraicGeometry.GradedRingDiagram

end
