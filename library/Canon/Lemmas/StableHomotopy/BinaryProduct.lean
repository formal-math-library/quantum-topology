import Canon.Lemmas.StableHomotopy.Products
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.BinaryProducts
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal

/-!
# Binary products of spectra and the point spectrum

The levelwise product `X × Y` of two spectra, with its projections, is a binary product in the
category of spectra and its image is a binary product in the homotopy category `ho S`.  The point
spectrum is terminal in both categories.
-/

universe u

open CategoryTheory Limits
open scoped unitInterval Topology

namespace SequentialSpectrum

variable (X Y : SequentialSpectrum.{u})

/-- The product of two spectra: the levelwise product of the spaces, with the structure maps of
the two factors in the two coordinates. -/
abbrev prod : SequentialSpectrum.{u} where
  space n := X.space n × Y.space n
  base n := (X.base n, Y.base n)
  structMap n := ⟨fun q => (X.structMap n (q.1, q.2.1), Y.structMap n (q.1, q.2.2)),
    ((X.structMap n).continuous.comp
      (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
      ((Y.structMap n).continuous.comp
        (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))⟩
  structMap_zero n x := Prod.ext (X.structMap_zero n x.1) (Y.structMap_zero n x.2)
  structMap_one n x := Prod.ext (X.structMap_one n x.1) (Y.structMap_one n x.2)
  structMap_base n t := Prod.ext (X.structMap_base n t) (Y.structMap_base n t)

/-- The first projection of a product of two spectra. -/
def prodFst : prod X Y ⟶ X where
  app _ := ⟨Prod.fst, continuous_fst⟩
  app_base _ := rfl
  app_structMap _ _ _ := rfl

/-- The second projection of a product of two spectra. -/
def prodSnd : prod X Y ⟶ Y where
  app _ := ⟨Prod.snd, continuous_snd⟩
  app_base _ := rfl
  app_structMap _ _ _ := rfl

variable {X Y}

/-- The map into a product of two spectra with given components. -/
def prodLift {A : SequentialSpectrum.{u}} (f : A ⟶ X) (g : A ⟶ Y) : A ⟶ prod X Y where
  app n := ⟨fun a => (Hom.app f n a, Hom.app g n a),
    (Hom.app f n).continuous.prodMk (Hom.app g n).continuous⟩
  app_base n := Prod.ext (f.app_base n) (g.app_base n)
  app_structMap n t a := Prod.ext (f.app_structMap n t a) (g.app_structMap n t a)

/-- The two coordinates of the map into a product are the values of its components. -/
@[simp]
theorem prodLift_app_apply {A : SequentialSpectrum.{u}} (f : A ⟶ X) (g : A ⟶ Y) (n : ℕ)
    (a : A.space n) : Hom.app (prodLift f g) n a = (Hom.app f n a, Hom.app g n a) := rfl

/-- The first component of the map into a product. -/
@[reassoc (attr := simp)]
theorem prodLift_fst {A : SequentialSpectrum.{u}} (f : A ⟶ X) (g : A ⟶ Y) :
    prodLift f g ≫ prodFst X Y = f := rfl

/-- The second component of the map into a product. -/
@[reassoc (attr := simp)]
theorem prodLift_snd {A : SequentialSpectrum.{u}} (f : A ⟶ X) (g : A ⟶ Y) :
    prodLift f g ≫ prodSnd X Y = g := rfl

/-- A map into a product of two spectra is determined by its two components. -/
theorem prod_hom_ext {A : SequentialSpectrum.{u}} {f g : A ⟶ prod X Y}
    (h₁ : f ≫ prodFst X Y = g ≫ prodFst X Y) (h₂ : f ≫ prodSnd X Y = g ≫ prodSnd X Y) : f = g :=
  hom_ext fun n a => Prod.ext (congrArg (fun φ : A ⟶ X => Hom.app φ n a) h₁)
    (congrArg (fun φ : A ⟶ Y => Hom.app φ n a) h₂)

/-- Composition with a map into a product of two spectra is computed on the components. -/
theorem comp_prodLift {A B : SequentialSpectrum.{u}} (h : B ⟶ A) (f : A ⟶ X) (g : A ⟶ Y) :
    h ≫ prodLift f g = prodLift (h ≫ f) (h ≫ g) := rfl

variable (X Y)

/-- The product of two spectra with its projections is a binary product of spectra. -/
def prodIsLimit : IsLimit (BinaryFan.mk (prodFst X Y) (prodSnd X Y)) :=
  BinaryFan.isLimitMk (fun s => prodLift s.fst s.snd) (fun _ => rfl) (fun _ => rfl)
    (fun _ _ h₁ h₂ => prod_hom_ext h₁ h₂)

/-- The image in the homotopy category of the product of two spectra is a binary product. -/
noncomputable def prodIsLimitHo : IsLimit (BinaryFan.mk (toHomotopyCategory.map (prodFst X Y))
    (toHomotopyCategory.map (prodSnd X Y))) :=
  mapIsLimitOfPreservesOfIsLimit toHomotopyCategory _ _ (prodIsLimit X Y)

/-- The point spectrum: all its spaces are one point. -/
abbrev point : SequentialSpectrum.{u} where
  space _ := PUnit
  base _ := PUnit.unit
  structMap _ := ⟨fun _ => PUnit.unit, continuous_const⟩
  structMap_zero _ _ := rfl
  structMap_one _ _ := rfl
  structMap_base _ _ := rfl

/-- The unique map from a spectrum to the point spectrum. -/
def toPoint : X ⟶ point.{u} where
  app _ := ⟨fun _ => PUnit.unit, continuous_const⟩
  app_base _ := rfl
  app_structMap _ _ _ := rfl

/-- The point spectrum is terminal in the category of spectra. -/
def pointIsTerminal : IsTerminal point.{u} :=
  IsTerminal.ofUniqueHom (fun X => toPoint X) fun _ _ => hom_ext fun _ _ => rfl

/-- The image of the point spectrum is terminal in the homotopy category. -/
noncomputable def pointIsTerminalHo : IsTerminal (toHomotopyCategory.obj point.{u}) :=
  pointIsTerminal.isTerminalObj toHomotopyCategory _

end SequentialSpectrum
