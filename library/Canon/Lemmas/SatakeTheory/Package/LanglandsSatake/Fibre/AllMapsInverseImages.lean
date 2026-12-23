import Canon.Lemmas.LanglandsSatake.Fibre.SliceCocycle
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.SmoothPullbackSystem

/-!
# Inverse images of D-modules along all maps of smooth schemes

They compose up to coherent isomorphisms, so that sections of smooth maps, along which inverse
images are not exact, can be used to normalise maps of inverse images.

## Main definitions

* `LanglandsSatake.allInverseImages`.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory DerivedGeometry ClassicalLanglands

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

variable (k : Type u) [Field k]

/-- The schemes smooth over the field, with all their maps over it. -/
abbrev SmoothOver :=
  (MorphismProperty.overObj (X := Spec (CommRingCat.of k)) @Smooth.{u}).FullSubcategory

variable {k}

instance smoothOver_smooth (X : SmoothOver k) : Smooth X.obj.hom := X.property

/-- The D-modules on a smooth scheme. -/
abbrev SmoothOver.Modules (X : SmoothOver k) :=
  SheafOfModules.{u} (differentialOperatorSheaf X.obj)

theorem smoothOver_hom_comp {R Q P : SmoothOver k} {g : R ⟶ Q} {f : Q ⟶ P} {h : R ⟶ P}
    (e : g ≫ f = h) : g.hom ≫ f.hom = h.hom :=
  congrArg InducedCategory.Hom.hom e

variable [CharZero k]

/-- **Inverse images of D-modules along all maps of smooth schemes.** -/
def allInverseImages : InverseImages (V := SmoothOver k) SmoothOver.Modules where
  pull f := (transferBimodule f.hom).sheafTensorOnSheaves
  compIso g f _ e := transferPullbackCompareIso g.hom f.hom (smoothOver_hom_comp e)
  idIso X := transferPullbackIdIso X.obj
  compIso_assoc r s t _ _ _ e₁ e₂ e₃ e₄ Z :=
    transferPullbackCompareIso_assoc r.hom s.hom t.hom (smoothOver_hom_comp e₁)
      (smoothOver_hom_comp e₂) (smoothOver_hom_comp e₃) (smoothOver_hom_comp e₄) Z

end SatakePackage.LanglandsSatake

end
