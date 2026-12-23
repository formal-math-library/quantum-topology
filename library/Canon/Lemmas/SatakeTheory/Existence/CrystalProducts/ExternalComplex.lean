import Canon.LanglandsSatake.ExternalProduct
import Canon.Lemmas.Algebra.Homology.BiexactTotal
import Canon.Lemmas.Algebra.Homology.Map2CochainComplex
import Canon.Lemmas.ClassicalLanglands.DerivedTensor.ExactTensor
import Canon.Lemmas.LanglandsSatake.ExternalProduct.Exact
import Mathlib.Algebra.Homology.DerivedCategory.Basic
import Mathlib.CategoryTheory.Localization.Bifunctor

/-!
# External products of complexes of D-modules

On smooth schemes over a field of characteristic zero the external product of D-modules is exact in
each variable, so total complexes give external products of complexes and of objects of derived
categories, with no boundedness and no resolutions.

Everything is done for an arbitrary functor of sheaves of modules in two variables and then applied
to the external product, whose definition should not be unfolded.

Original citation: Hotta, Takeuchi, Tanisaki, D-modules, perverse sheaves, and representation theory.
See more: Chen, Geometric Representation Theory I, Lecture 11, Construction 4.1.

## Main definitions and results

* `SatakeTheory.totalBifunctor`: the functor of complexes of a functor in two variables, with
  `SatakeTheory.quasiIso_mapBifunctorMap_of_biexact`.
* `SatakeTheory.derivedBiexact`: the functor of derived categories.
* `SatakeTheory.externalComplex`, `SatakeTheory.derivedExternalProduct`: the case of external products.
-/

universe w w' w'' u

open CategoryTheory Limits AlgebraicGeometry DerivedGeometry ClassicalLanglands LanglandsSatake
  TopologicalSpace HomologicalComplex
open ComplexShape (up)

noncomputable section

namespace SatakeTheory

/-- A bifunctor that is additive in the first variable for each value of the second one. -/
theorem additive_of_flip {A B C : Type*} [Category* A] [Category* B] [Category* C]
    [Preadditive A] [Preadditive C] (F : A ⥤ B ⥤ C) (h : ∀ N, (F.flip.obj N).Additive) :
    F.Additive where
  map_add {_ _ f g} := NatTrans.ext (funext fun N => (F.flip.obj N).map_add (f := f) (g := g))

/-- A functor in two variables that is exact in each of them. -/
class IsBiexact {A B C : Type*} [Category* A] [Category* B] [Category* C] (F : A ⥤ B ⥤ C) :
    Prop where
  limits (M : A) : PreservesFiniteLimits (F.obj M)
  colimits (M : A) : PreservesFiniteColimits (F.obj M)
  limits_flip (N : B) : PreservesFiniteLimits (F.flip.obj N)
  colimits_flip (N : B) : PreservesFiniteColimits (F.flip.obj N)

section Biexact

attribute [local instance] IsBiexact.limits IsBiexact.colimits IsBiexact.limits_flip
  IsBiexact.colimits_flip

variable {X Y Z : TopCat.{u}} {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
  {S : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}}
  {T : Sheaf (Opens.grothendieckTopology Z) RingCat.{u}}
  (F : SheafOfModules.{u} R ⥤ SheafOfModules.{u} S ⥤ SheafOfModules.{u} T) [F.Additive]
  [∀ M, (F.obj M).Additive]

/-- The total complexes of the bicomplexes of a functor of sheaves of modules in two variables. -/
def totalBifunctor : CochainComplex (SheafOfModules.{u} R) ℤ ⥤
    CochainComplex (SheafOfModules.{u} S) ℤ ⥤ CochainComplex (SheafOfModules.{u} T) ℤ :=
  F.map₂CochainComplex

variable [IsBiexact F]

/-- **Total complexes of biexact functors of sheaves of modules** keep quasi-isomorphisms in both
variables. -/
theorem quasiIso_mapBifunctorMap_of_biexact {K K' : CochainComplex (SheafOfModules.{u} R) ℤ}
    (φ : K ⟶ K') [QuasiIso φ] {L L' : CochainComplex (SheafOfModules.{u} S) ℤ} (ψ : L ⟶ L')
    [QuasiIso ψ] : QuasiIso (mapBifunctorMap φ ψ F (up ℤ)) := by
  have (x : Z) : PreservesColimitsOfSize.{0, 0} (RelativeBimodule.stalkModule (S := T) x) :=
    have := SheafOfModules.preservesColimitsOfSize_stalkAb (R := T) x
    have := preservesColimitsOfSize_shrink.{0, u, 0, u} (SheafOfModules.stalkAb T x)
    inferInstance
  exact CochainComplex.quasiIso_mapBifunctorMap_of_detect inferInstance inferInstance F
    (fun x : Z => RelativeBimodule.stalkModule (S := T) x)
    (fun f h => ((RelativeBimodule.jointlyReflectIsomorphisms_stalkModule
      (S := T)).quasiIso_iff f).2 h) φ ψ

/-- The functor of complexes passes to derived categories. -/
theorem isInvertedBy₂_totalBifunctor [HasDerivedCategory.{w} (SheafOfModules.{u} T)] :
    MorphismProperty.IsInvertedBy₂ (quasiIso (SheafOfModules.{u} R) (up ℤ))
      (quasiIso (SheafOfModules.{u} S) (up ℤ))
      (totalBifunctor F ⋙ (Functor.whiskeringRight _ _ _).obj DerivedCategory.Q) := by
  rintro ⟨K, L⟩ ⟨K', L'⟩ ⟨φ, ψ⟩ ⟨hφ, hψ⟩
  have h₁ : QuasiIso φ := (mem_quasiIso_iff φ).1 hφ
  have h₂ : QuasiIso ψ := (mem_quasiIso_iff ψ).1 hψ
  refine IsIso.comp_isIso' ?_ ?_
  · exact Localization.inverts DerivedCategory.Q (quasiIso _ (up ℤ)) _
      ((mem_quasiIso_iff _).2 (quasiIso_mapBifunctorMap_of_biexact F φ (𝟙 L)))
  · exact Localization.inverts DerivedCategory.Q (quasiIso _ (up ℤ)) _
      ((mem_quasiIso_iff _).2 (quasiIso_mapBifunctorMap_of_biexact F (𝟙 K') ψ))

variable [HasDerivedCategory.{w} (SheafOfModules.{u} R)]
  [HasDerivedCategory.{w'} (SheafOfModules.{u} S)] [HasDerivedCategory.{w''} (SheafOfModules.{u} T)]

/-- The functor of derived categories of a biexact functor of sheaves of modules. -/
def derivedBiexact : DerivedCategory (SheafOfModules.{u} R) ⥤
    DerivedCategory (SheafOfModules.{u} S) ⥤ DerivedCategory (SheafOfModules.{u} T) :=
  Localization.lift₂ _ (isInvertedBy₂_totalBifunctor F) DerivedCategory.Q DerivedCategory.Q

/-- It is given by total complexes. -/
instance derivedBiexactLifting :
    Localization.Lifting₂ DerivedCategory.Q DerivedCategory.Q
      (quasiIso (SheafOfModules.{u} R) (up ℤ)) (quasiIso (SheafOfModules.{u} S) (up ℤ))
      (totalBifunctor F ⋙ (Functor.whiskeringRight _ _ _).obj DerivedCategory.Q)
      (derivedBiexact F) :=
  inferInstanceAs (Localization.Lifting₂ _ _ _ _ _ (Localization.lift₂ _ _ _ _))

end Biexact

variable {k : Type u} [Field k] (X Y : Over (Spec (CommRingCat.of k)))

instance : (externalProduct X Y).Additive :=
  additive_of_flip _ fun _ => inferInstance

instance isBiexact_externalProduct [CharZero k] [Smooth X.hom] [Smooth Y.hom] :
    IsBiexact (externalProduct X Y) where
  limits _ := inferInstance
  colimits _ := inferInstance
  limits_flip _ := inferInstance
  colimits_flip _ := inferInstance

/-- The external product of complexes of D-modules: the total complex of the external products of
the terms. -/
abbrev externalComplex :
    CochainComplex (SheafOfModules.{u} (differentialOperatorSheaf X)) ℤ ⥤
      CochainComplex (SheafOfModules.{u} (differentialOperatorSheaf Y)) ℤ ⥤
        CochainComplex (SheafOfModules.{u} (differentialOperatorSheaf (X ⨯ Y))) ℤ :=
  totalBifunctor (externalProduct X Y)

/-- **The external product on derived categories** of D-modules. -/
abbrev derivedExternalProduct [CharZero k] [Smooth X.hom] [Smooth Y.hom]
    [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
    [HasDerivedCategory.{w'} (SheafOfModules.{u} (differentialOperatorSheaf Y))]
    [HasDerivedCategory.{w''} (SheafOfModules.{u} (differentialOperatorSheaf (X ⨯ Y)))] :
    DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X)) ⥤
      DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf Y)) ⥤
        DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf (X ⨯ Y))) :=
  derivedBiexact (externalProduct X Y)

end SatakeTheory

end
