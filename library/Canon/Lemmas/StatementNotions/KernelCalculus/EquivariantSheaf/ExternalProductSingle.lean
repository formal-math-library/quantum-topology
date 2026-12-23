/-
External products with a sheaf in degree zero on derived categories.
-/
import Canon.AlgebraicGeometry.EquivariantSheaf.DerivedTensor
import Canon.Lemmas.Algebra.Homology.TotalisationSingle
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.SingleObjects

/-!
# External products with a sheaf in degree zero

The total external product with a sheaf in degree `0` is the external product with it termwise, so
on derived categories it is that exact functor.

## Main results

* `KernelCalculus.AlgebraicGeometry.GradedRingDiagram.externalTotalObjSingleIso`
* `KernelCalculus.AlgebraicGeometry.GradedRingDiagram.derivedExternalProductObjSingleIso`
-/

open CategoryTheory CategoryTheory.Linear Limits ComplexShape

noncomputable section

namespace KernelCalculus

/-- The total complex of a bicomplex with one column is the column, naturally. -/
def HomologicalComplex₂.totalOnSingleIso (A : Type*) [Category* A] [Abelian A]
    [∀ K : HomologicalComplex₂ A (up ℤ) (up ℤ), K.HasTotal (up ℤ)] :
    HomologicalComplex.single (CochainComplex A ℤ) (up ℤ) 0 ⋙
      HomologicalComplex₂.totalFunctor A (up ℤ) (up ℤ) (up ℤ) ≅ 𝟭 (CochainComplex A ℤ) :=
  HomologicalComplex₂.totalisationOnSingleIso (𝟭 (CochainComplex A ℤ))

end KernelCalculus

namespace KernelCalculus.AlgebraicGeometry.GradedRingDiagram

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.GradedRingDiagram

variable {P Q : Type} [Preorder P] [Preorder Q] {X : GradedRingDiagram P}
  {Y : GradedRingDiagram Q} (M : X.Modules)

instance : PreservesFiniteLimits ((externalProduct X Y).obj M) :=
  ((externalProduct X Y).obj M).preservesFiniteLimits_of_preservesHomology

instance : PreservesFiniteColimits ((externalProduct X Y).obj M) :=
  ((externalProduct X Y).obj M).preservesFiniteColimits_of_preservesHomology

/-- The bicomplexes of external products with a sheaf in degree `0` have one column, naturally. -/
def externalBicomplexObjSingleIso :
    ((externalProduct X Y).mapBifunctorHomologicalComplex (up ℤ) (up ℤ)).obj
        ((HomologicalComplex.single X.Modules (up ℤ) 0).obj M) ≅
      ((externalProduct X Y).obj M).mapHomologicalComplex (up ℤ) ⋙
        HomologicalComplex.single (CochainComplex (X.prod Y).Modules ℤ) (up ℤ) 0 :=
  NatIso.ofComponents (externalBicomplexSingleIso M) fun {L L'} ψ => by
    refine HomologicalComplex.hom_ext _ _ fun p => ?_
    by_cases hp : p = 0
    · subst hp
      refine HomologicalComplex.hom_ext _ _ fun q => ?_
      simp [externalBicomplexSingleIso, HomologicalComplex.single_map_f_self,
        HomologicalComplex.singleObjXIsoOfEq, HomologicalComplex.singleObjXSelf]
      exact ((externalProduct X Y).map
        (HomologicalComplex.singleObjXIsoOfEq (up ℤ) 0 M 0 rfl).hom).naturality_assoc (ψ.f q) _
    · exact (HomologicalComplex.isZero_single_obj_X (up ℤ) 0 _ p hp).eq_of_tgt _ _

/-- **The total external product with a sheaf in degree `0` is the termwise external product.** -/
def externalTotalObjSingleIso :
    (externalTotal X Y).obj ((HomologicalComplex.single X.Modules (up ℤ) 0).obj M) ≅
      ((externalProduct X Y).obj M).mapHomologicalComplex (up ℤ) :=
  Functor.isoWhiskerRight (externalBicomplexObjSingleIso M)
      (HomologicalComplex₂.totalFunctor (X.prod Y).Modules (up ℤ) (up ℤ) (up ℤ)) ≪≫
    Functor.isoWhiskerLeft (((externalProduct X Y).obj M).mapHomologicalComplex (up ℤ))
      (HomologicalComplex₂.totalOnSingleIso (X.prod Y).Modules)

/-- **The derived external product with a sheaf in degree `0`** is the external product with it. -/
def derivedExternalProductObjSingleIso :
    (derivedExternalProduct X Y).obj
        (DerivedCategory.Q.obj ((HomologicalComplex.single X.Modules (up ℤ) 0).obj M)) ≅
      ((externalProduct X Y).obj M).mapDerivedCategory :=
  have : Localization.Lifting₂ DerivedCategory.Q DerivedCategory.Q
      (HomologicalComplex.quasiIso X.Modules (up ℤ)) (HomologicalComplex.quasiIso Y.Modules (up ℤ))
      (externalTotal X Y ⋙ (Functor.whiskeringRight _ _ _).obj DerivedCategory.Q)
      (derivedExternalProduct X Y) :=
    Localization.instLifting₂Lift₂ _ (isInvertedBy₂_externalTotal X Y) DerivedCategory.Q
      DerivedCategory.Q
  have : Localization.Lifting DerivedCategory.Q (HomologicalComplex.quasiIso Y.Modules (up ℤ))
      ((externalTotal X Y).obj ((HomologicalComplex.single X.Modules (up ℤ) 0).obj M) ⋙
        DerivedCategory.Q)
      ((derivedExternalProduct X Y).obj
        (DerivedCategory.Q.obj ((HomologicalComplex.single X.Modules (up ℤ) 0).obj M))) :=
    Localization.Lifting₂.fst DerivedCategory.Q DerivedCategory.Q
      (HomologicalComplex.quasiIso X.Modules (up ℤ)) _
      (externalTotal X Y ⋙ (Functor.whiskeringRight _ _ _).obj DerivedCategory.Q) _ _
  have : Localization.Lifting DerivedCategory.Q (HomologicalComplex.quasiIso Y.Modules (up ℤ))
      (((externalProduct X Y).obj M).mapHomologicalComplex (up ℤ) ⋙ DerivedCategory.Q)
      ((externalProduct X Y).obj M).mapDerivedCategory :=
    ⟨((externalProduct X Y).obj M).mapDerivedCategoryFactors⟩
  Localization.liftNatIso DerivedCategory.Q (HomologicalComplex.quasiIso Y.Modules (up ℤ)) _ _ _ _
    (Functor.isoWhiskerRight (externalTotalObjSingleIso M) DerivedCategory.Q)

end KernelCalculus.AlgebraicGeometry.GradedRingDiagram

end
