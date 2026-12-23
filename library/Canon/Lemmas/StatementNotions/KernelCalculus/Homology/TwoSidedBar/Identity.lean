/-
Derived tensor products with bimodules that act as the identity.
-/
import Canon.Lemmas.Algebra.Homology.TotalisationDerivedComposite
import Canon.Lemmas.Algebra.Homology.TwoSidedBar.FreeValues
import Canon.Lemmas.StatementNotions.KernelCalculus.Abstract.Totalisation

/-!
# Derived tensor products with bimodules that act as the identity

A derived totalisation of a functor quasi-isomorphic to the identity in degree `0` is the
identity of the derived category, compatibly with shifts.  In particular this holds for the
derived tensor product with a bimodule with free values that gives back every module by tensor
product.

## Main results

* `KernelCalculus.HomologicalComplex₂.derivedTotalisationIdIso`
* `KernelCalculus.CategoryTheory.Linear.RightModule.derivedBarIdIso`
-/

universe v w v' u'

open CategoryTheory Limits ComplexShape

noncomputable section

namespace KernelCalculus.HomologicalComplex₂

open _root_.HomologicalComplex₂

attribute [local instance] HomologicalComplex₂.totalFunctorCommShift

variable {A : Type u'} [Category.{v'} A] [Abelian A]
  [∀ K : HomologicalComplex₂ A (up ℤ) (up ℤ), K.HasTotal (up ℤ)]
  {Φ : A ⥤ CochainComplex A ℤ} [Φ.Additive]
  (η : Φ ⟶ 𝟭 A ⋙ HomologicalComplex.single A (up ℤ) 0)

/-- The totalised augmentation to the complexes themselves. -/
def totalisationToId : totalisation Φ ⟶ 𝟭 (CochainComplex A ℤ) :=
  totalisationMap η ≫ (totalisationSingleIso (𝟭 A)).hom ≫
    (Functor.mapHomologicalComplexIdIso A (up ℤ)).hom

theorem quasiIso_totalisationToId (hη : ∀ L, QuasiIso ((totalisationMap η).app L))
    (L : CochainComplex A ℤ) : QuasiIso ((totalisationToId η).app L) := by
  have := hη L
  exact inferInstanceAs (QuasiIso ((totalisationMap η).app L ≫
    (totalisationSingleIso (𝟭 A)).hom.app L ≫
      (Functor.mapHomologicalComplexIdIso A (up ℤ)).hom.app L))

variable [HasDerivedCategory.{w} A]
  (h : (HomologicalComplex.quasiIso A (up ℤ)).IsInvertedBy
    (@totalisation A _ _ A _ _ _ Φ (Functor.preservesZeroMorphisms_of_additive Φ) ⋙
      DerivedCategory.Q))
  (hη : (HomologicalComplex.quasiIso A (up ℤ)).functorCategory _ (totalisationMap η))

/-- **A derived totalisation of a functor quasi-isomorphic to the identity in degree `0` is the
identity.** -/
def derivedTotalisationIdIso : derivedTotalisation Φ h ≅ 𝟭 (DerivedCategory A) :=
  have := mapsQuasiIsos_of_isInvertedBy _ h
  CochainComplex.descendIsoOfQuasiIso (totalisationToId η) (quasiIso_totalisationToId η fun L =>
    (HomologicalComplex.mem_quasiIso_iff _).1 (hη L)) ≪≫
    CochainComplex.descendId

end KernelCalculus.HomologicalComplex₂

namespace KernelCalculus.CategoryTheory.Linear.RightModule

open _root_.CategoryTheory.Linear _root_.CategoryTheory.Linear.RightModule

variable {k : Type v} [Field k] {C : Type v} [SmallCategory C] [Preadditive C] [Linear k C]
  {K : PreBimodule k C C} [IsLinearBimodule K] [HasFreeValues K]

/-- The augmentation to the modules themselves. -/
def barToSingle (ε : tensorWith K ≅ 𝟭 (RightModule k C)) :
    bar K ⟶ 𝟭 (RightModule k C) ⋙ HomologicalComplex.single _ (up ℤ) 0 :=
  barToTensor K ≫ Functor.whiskerRight ε.hom _

theorem quasiIso_barToSingle (ε : tensorWith K ≅ 𝟭 (RightModule k C)) (M : RightModule k C) :
    QuasiIso ((barToSingle ε).app M) := by
  have := quasiIso_barToTensor K M
  exact inferInstanceAs (QuasiIso ((barToTensor K).app M ≫
    (HomologicalComplex.single _ (up ℤ) 0).map (ε.hom.app M)))

theorem quasiIso_totalisationMap_barToSingle (ε : tensorWith K ≅ 𝟭 (RightModule k C)) :
    (HomologicalComplex.quasiIso (RightModule k C) (up ℤ)).functorCategory _
      (HomologicalComplex₂.totalisationMap (barToSingle ε)) :=
  HomologicalComplex₂.quasiIso_totalisationMap_toSingle _
    (jointlyReflectIsomorphisms_valueAt (k := k) (D := C)) (barToSingle ε) (quasiIso_barToSingle ε)

variable [HasDerivedCategory (RightModule k C)]

/-- **The derived tensor product with a bimodule acting as the identity is the identity.** -/
def derivedBarIdIso (ε : tensorWith K ≅ 𝟭 (RightModule k C)) :
    HomologicalComplex₂.derivedTotalisation (bar K) (isInvertedBy_totalisation_bar K) ≅ 𝟭 _ :=
  HomologicalComplex₂.derivedTotalisationIdIso (barToSingle ε) _
    (quasiIso_totalisationMap_barToSingle ε)

end KernelCalculus.CategoryTheory.Linear.RightModule

end
