import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.DerivedValues

/-!
# The cohomology of derived products

A functor of two variables that is exact in the first one passes to derived categories. Then the
cohomology of the product of a complex with an object in degree zero is the product of the
cohomology with this object, naturally in both.

## Main definition

* `SatakeTheory.derivedPairsHomologyIso`: the cohomology.
-/

universe w w' w''

open CategoryTheory Limits HomologicalComplex
open ComplexShape (up)
open DerivedCategory (singleFunctor homologyFunctor)
open LanglandsSatake (derivedBifunctor derivedBifunctorHomologyIso)

noncomputable section

namespace SatakeTheory

section Restrict

attribute [local instance 0] Preadditive.fullSubcategory
  ObjectProperty.instHasZeroMorphismsFullSubcategory

variable {A B D : Type*} [Category* A] [Category* B] [Category* D] {P : ObjectProperty A}
  {Q : ObjectProperty B} {R : ObjectProperty D} {F : A ⥤ B ⥤ D}
  (h : ∀ M N, P M → Q N → R ((F.obj M).obj N)) (N : Q.FullSubcategory)

/-- A restricted functor of two variables is additive in the first one. -/
theorem additive_restrictBifunctor_flip [Abelian A] [Abelian D] [Abelian P.FullSubcategory]
    [P.ι.Additive] [Abelian R.FullSubcategory] [R.ι.Additive] [(F.flip.obj N.obj).Additive] :
    ((restrictBifunctor P Q h).flip.obj N).Additive :=
  additive_restrictFunctor (F := F.flip.obj N.obj) fun A hA => h A N.obj hA N.property

/-- A restricted functor of two variables is left exact in the first one. -/
theorem preservesFiniteLimits_restrictBifunctor_flip [PreservesFiniteLimits P.ι]
    [PreservesFiniteLimits (F.flip.obj N.obj)] :
    PreservesFiniteLimits ((restrictBifunctor P Q h).flip.obj N) :=
  preservesFiniteLimits_restrictFunctor (F := F.flip.obj N.obj) fun A hA => h A N.obj hA N.property

/-- A restricted functor of two variables is right exact in the first one. -/
theorem preservesFiniteColimits_restrictBifunctor_flip [PreservesFiniteColimits P.ι]
    [PreservesFiniteColimits (F.flip.obj N.obj)] :
    PreservesFiniteColimits ((restrictBifunctor P Q h).flip.obj N) :=
  preservesFiniteColimits_restrictFunctor (F := F.flip.obj N.obj) fun A hA =>
    h A N.obj hA N.property

end Restrict

variable {C₁ C₂ D : Type*} [Category* C₁] [Category* C₂] [Category* D] [Abelian C₁] [Abelian C₂]
  [Abelian D] [HasDerivedCategory.{w} C₁] [HasDerivedCategory.{w'} C₂] [HasDerivedCategory.{w''} D]
  (F : C₁ ⥤ C₂ ⥤ D) [F.Additive] [∀ X, (F.obj X).Additive]
  [∀ K : HomologicalComplex₂ D (up ℤ) (up ℤ), K.HasTotal (up ℤ)]
  (hF : ((quasiIso C₁ (up ℤ)).prod (quasiIso C₂ (up ℤ))).IsInvertedBy
    (totalPairs F ⋙ DerivedCategory.Q)) [∀ N, (F.flip.obj N).Additive]
  [∀ N, PreservesFiniteLimits (F.flip.obj N)] [∀ N, PreservesFiniteColimits (F.flip.obj N)]

/-- **The cohomology of the derived product with an object in degree zero.** -/
def derivedPairsHomologyIso (n : ℤ) : (𝟭 _).prod (singleFunctor C₂ 0) ⋙ derivedPairs F hF ⋙
      homologyFunctor D n ≅ (homologyFunctor C₁ n).prod (𝟭 C₂) ⋙ Functor.uncurry.obj F :=
  let a : (𝟭 _).prod (singleFunctor C₂ 0) ≅
      (𝟭 _).prod (singleFunctor C₂ 0 ⋙ shiftFunctor (DerivedCategory C₂) (0 : ℤ)) :=
    NatIso.prod (Iso.refl (𝟭 (DerivedCategory C₁)))
      (Functor.isoWhiskerLeft (singleFunctor C₂ 0) (shiftFunctorZero _ ℤ).symm)
  let b := Functor.isoWhiskerLeft (CategoryTheory.Prod.swap C₂ (DerivedCategory C₁))
      (Functor.isoWhiskerRight a (derivedPairs F hF)) ≪≫ derivedSingleRightIso F hF 0 ≪≫
    Functor.isoWhiskerLeft (Functor.uncurry.obj (derivedBifunctor F.flip)) (shiftFunctorZero _ ℤ)
  Functor.isoWhiskerLeft (CategoryTheory.Prod.swap (DerivedCategory C₁) C₂)
    (Functor.isoWhiskerRight b (homologyFunctor D n) ≪≫ derivedBifunctorHomologyIso F.flip n) ≪≫
      NatIso.ofComponents (fun _ => Iso.refl _) fun {K L} f => by simp

end SatakeTheory

end
