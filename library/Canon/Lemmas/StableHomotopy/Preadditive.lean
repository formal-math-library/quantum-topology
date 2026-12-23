import Canon.AlgebraicTopology.StableHomotopy.Preadditive
import Canon.AlgebraicTopology.StableHomotopy.ZeroMorphisms
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Zero

/-!
# First properties of the preadditive structure of the homotopy category of spectra

The sum, the zero morphisms and the opposites of the preadditive category `ho S`, computed on
the classes of maps of spectra: the class of the zero map is zero, and the sum of the classes of
two maps into a loop spectrum is the class of the concatenation of the loops.
-/

universe u

open CategoryTheory Limits

noncomputable section

namespace SequentialSpectrum

variable {A B : HomotopyCategory.{u}} {X Y Z : SequentialSpectrum.{u}}

/-- The sum of two morphisms of `ho S` in its preadditive structure is the sum given by the
concatenation of loops of the suspension of the target. -/
theorem hom_add_eq_hoAdd (f g : A ⟶ B) : f + g = hoAdd (ofHo B) f g := rfl

/-- The zero morphism of `ho S` into the image of a spectrum factors through the point spectrum
and the constant loops. -/
theorem hom_zero_eq_hoZero (A : HomotopyCategory.{u}) (Y : SequentialSpectrum.{u}) :
    (0 : A ⟶ toHomotopyCategory.obj Y) = hoZero A Y := rfl

/-- The class of a map of spectra that factors through the point spectrum is zero. -/
theorem map_toPoint_comp (g : point.{u} ⟶ Y) :
    toHomotopyCategory.map (toPoint X ≫ g) = 0 := by
  have h : toHomotopyCategory.map (toPoint X) = 0 := pointIsTerminalHo.hom_ext _ _
  rw [Functor.map_comp, h, zero_comp]

/-- The zero map of spectra, constant at the base points, factors through the point spectrum. -/
theorem zero_eq_toPoint_fromPoint (X Y : SequentialSpectrum.{u}) :
    (0 : X ⟶ Y) = toPoint X ≫ fromPoint Y := rfl

/-- The functor to the homotopy category sends the zero maps of spectra to the zero morphisms. -/
instance : toHomotopyCategory.{u}.PreservesZeroMorphisms where
  map_zero X Y := (congrArg toHomotopyCategory.map (zero_eq_toPoint_fromPoint X Y)).trans
    (map_toPoint_comp _)

/-- The sum of the classes of two maps into a loop spectrum is the class of the map that
concatenates the two loops. -/
theorem map_add_map_loop (a b : X ⟶ Z.loop) :
    toHomotopyCategory.map a + toHomotopyCategory.map b =
      toHomotopyCategory.map (prodLift a b ≫ loopMul Z) := by
  have h := loopAdd_comp_map Z (𝟙 (toHomotopyCategory.obj X)) a b
  rw [Category.id_comp, Category.id_comp, Category.id_comp] at h
  exact (hoAdd_eq_loopAdd Z _ _).trans h

/-- The opposite of the class of a map into a loop spectrum is the class of the map that
reverses the loops. -/
theorem neg_map_loop (a : X ⟶ Z.loop) :
    -toHomotopyCategory.map a = toHomotopyCategory.map (a ≫ loopInv Z) := by
  rw [neg_eq_iff_add_eq_zero, map_add_map_loop]
  have h : prodLift a (a ≫ loopInv Z) ≫ loopMul Z =
      a ≫ prodLift (𝟙 Z.loop) (loopInv Z) ≫ loopMul Z := rfl
  rw [h, Functor.map_comp, ← (loopMulInvHomotopy Z).eq_in_ho, ← Functor.map_comp,
    ← Category.assoc]
  exact map_toPoint_comp _

end SequentialSpectrum
