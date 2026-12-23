import Canon.Lemmas.ClassicalLanglands.DerivedTensor.SingleHomology
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Pinning.TransferPullbackStalk

/-!
# The derived inverse image of a module and its inverse image in degree zero

For a morphism `f : X ⟶ Y` the derived inverse image of a module in degree zero lies in degrees
`≤ 0` and maps naturally to the inverse image `D_{X→Y} ⊗ f⁻¹M` in degree zero, invertibly where the
stalks have no higher Tor. For `Y` smooth this holds of the functions.

## Main definitions

* `LanglandsSatake.inverseImageToDegreeZero`: the map.

## Main results

* `LanglandsSatake.isLE_derivedInverseImage_single`: degrees `≤ 0`.
* `LanglandsSatake.isIso_inverseImageToDegreeZero_structureModule`: invertible on the functions.
-/

noncomputable section

universe w w' u

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite DerivedGeometry
  ClassicalLanglands LanglandsStatement DerivedCategory

namespace SatakePackage.LanglandsSatake

/-- A map of complexes to the values of a functor in degree zero, in the derived category. -/
def toSingleFunctor {A B : Type*} [Category* A] [Category* B] [Abelian B] [HasDerivedCategory B]
    (F : A ⥤ B) {R : A ⥤ CochainComplex B ℤ} (α : R ⟶ F ⋙ CochainComplex.singleFunctor B 0) :
    R ⋙ Q ⟶ F ⋙ singleFunctor B 0 :=
  Functor.whiskerRight α Q ≫ Functor.whiskerLeft F (singleFunctorIsoCompQ B 0).inv

/-- It is invertible on the objects where the map of complexes is a quasi-isomorphism. -/
theorem isIso_toSingleFunctor_app {A B : Type*} [Category* A] [Category* B] [Abelian B]
    [HasDerivedCategory B] (F : A ⥤ B) {R : A ⥤ CochainComplex B ℤ}
    (α : R ⟶ F ⋙ CochainComplex.singleFunctor B 0) {M : A} (h : QuasiIso (α.app M)) :
    IsIso ((toSingleFunctor F α).app M) :=
  have := h
  inferInstanceAs (IsIso (Q.map (α.app M) ≫ ((singleFunctorIsoCompQ B 0).app (F.obj M)).inv))

/-- An isomorphism of functors followed by a map invertible at an object. -/
private theorem isIso_iso_hom_comp_app {A B : Type*} [Category* A] [Category* B] {F G H : A ⥤ B}
    (e : F ≅ G) (α : G ⟶ H) (M : A) [IsIso (α.app M)] : IsIso ((e.hom ≫ α).app M) :=
  inferInstanceAs (IsIso (e.hom.app M ≫ α.app M))

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] {X Y : Over (Spec (CommRingCat.of k))} (f : X ⟶ Y)
  [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf Y))]
  [HasDerivedCategory.{w'} (SheafOfModules.{u} (differentialOperatorSheaf X))]

/-- The map from the derived inverse image of a module in degree zero to its inverse image in
degree zero. -/
def inverseImageToDegreeZero :
    singleFunctor (SheafOfModules.{u} (differentialOperatorSheaf Y)) 0 ⋙ derivedInverseImage f ⟶
      (transferBimodule f).sheafTensorOnSheaves ⋙ singleFunctor _ 0 :=
  (RelativeBimodule.derivedTensorSingleIso (constantsHom Y) (transferBimodule f)).hom ≫
    toSingleFunctor (transferBimodule f).sheafTensorOnSheaves
      (RelativeBimodule.tensorResolutionAugmentation (constantsHom Y) (transferBimodule f))

/-- The derived inverse image of a module in degree zero lies in degrees `≤ 0`. -/
instance isLE_derivedInverseImage_single (M : SheafOfModules.{u} (differentialOperatorSheaf Y)) :
    ((derivedInverseImage f).obj ((singleFunctor _ 0).obj M)).IsLE 0 := by
  rw [isLE_iff]
  intro i hi
  refine IsZero.of_iso ?_ ((RelativeBimodule.derivedTensorSingleHomology (constantsHom Y)
    (transferBimodule f) i).app M)
  exact (HomologicalComplex.exactAt_iff_isZero_homology _ _).1 (HomologicalComplex.ExactAt.of_isZero
    ((transferBimodule f).sheafTensor.map_isZero (HomologicalComplex.isZero_extend_X _ _ i
      fun n (hn : -(n : ℤ) = i) => by omega)))

/-- The map is invertible where the stalks have no higher Tor. -/
theorem isIso_inverseImageToDegreeZero_app (M : SheafOfModules.{u} (differentialOperatorSheaf Y))
    (h : ∀ x, (transferBimodule f).IsTorAcyclicAt x
      ((DerivedTensor.moduleStalk (differentialOperatorSheaf Y).obj (f.left.base x)).obj
        ((SheafOfModules.forget _).obj M))) :
    IsIso ((inverseImageToDegreeZero f).app M) := by
  have := isIso_toSingleFunctor_app (transferBimodule f).sheafTensorOnSheaves
    (RelativeBimodule.tensorResolutionAugmentation (constantsHom Y) (transferBimodule f))
    ((RelativeBimodule.quasiIso_tensorResolutionAugmentation_iff (constantsHom Y)
      (transferBimodule f) M).2 h)
  exact isIso_iso_hom_comp_app _ _ M

/-- **The derived inverse image of the functions is their inverse image in degree zero.** -/
theorem isIso_inverseImageToDegreeZero_structureModule [CharZero k] [Smooth Y.hom] :
    IsIso ((inverseImageToDegreeZero f).app (structureModule Y)) := by
  refine isIso_inverseImageToDegreeZero_app f _ fun x => ?_
  obtain ⟨V, hxV, hV, n, ⟨c⟩⟩ := exists_isAffineOpen_coordinateSystem (X := Y) (f.left x)
  let := stalkPullbackModule f x
  refine (transferBimodule f).isTorAcyclicAt_of_isInducedRight
    (isInducedRight_transferStalk f hV c hxV) _ ?_
  refine DifferentialFrame.isFlatLeft_of_bijective _ (κ := PUnit.{u + 1})
    (fun _ => stalkOne Y (f.left x)) ?_
  have hsingle : Function.Bijective fun b : Y.left.presheaf.stalk (f.left x) =>
      (Finsupp.single PUnit.unit.{u + 1} b) :=
    ⟨Finsupp.single_injective _, fun c => ⟨c PUnit.unit, (Finsupp.unique_single c).symm⟩⟩
  refine (Function.Bijective.of_comp_iff _ hsingle).1 ?_
  refine Eq.mpr (congrArg Function.Bijective (funext fun b => ?_))
    (bijective_stalkCoeff_smul_stalkOne Y (f.left x))
  exact Finsupp.liftAddHom_apply_single _ _ b

end SatakePackage.LanglandsSatake
