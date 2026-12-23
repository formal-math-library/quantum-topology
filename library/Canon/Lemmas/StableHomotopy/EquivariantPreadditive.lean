import Canon.AlgebraicTopology.StableHomotopy.EquivariantPreadditive
import Canon.AlgebraicTopology.StableHomotopy.ZeroMorphisms
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Zero
import Mathlib.CategoryTheory.Preadditive.Biproducts

/-!
# First properties of the preadditive structure of the homotopy category of `G`-spectra

The preadditive structure of the homotopy category `ho Sh_G` of naive `G`-spectra is the only
one; the class of the zero map of `G`-spectra is the zero morphism, and the sum of the classes of
two maps into a loop spectrum is the class of the concatenation of the loops.
-/

universe u

open CategoryTheory Limits

noncomputable section

namespace GSpectrum

variable {G : Type u} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  {X Y Z : GSpectrum.{u} G}

/-- There is only one structure of preadditive category on the homotopy category of naive
`G`-spectra: a category with binary products has at most one. -/
theorem preadditive_eq_borelPreadditive (P : Preadditive (BorelHomotopyCategory.{u} G)) :
    P = borelPreadditive := by
  have : HasBinaryBiproducts (BorelHomotopyCategory.{u} G) :=
    HasBinaryBiproducts.of_hasBinaryProducts
  exact Subsingleton.elim _ _

/-- The class of a map of naive `G`-spectra that factors through the point `G`-spectrum is
zero. -/
theorem map_toPoint_comp (g : point.{u} G ⟶ Y) :
    (toBorelHomotopyCategory G).map (toPoint X ≫ g) = 0 := by
  have h : (toBorelHomotopyCategory G).map (toPoint X) = 0 := (pointIsTerminalHo G).hom_ext _ _
  rw [Functor.map_comp, h, zero_comp]

omit [LocallyCompactSpace G] in
/-- The zero map of naive `G`-spectra, constant at the base points, factors through the point
`G`-spectrum. -/
theorem zero_eq_toPoint_fromPoint (X Y : GSpectrum.{u} G) :
    (0 : X ⟶ Y) = toPoint X ≫ fromPoint Y := rfl

/-- The functor to the homotopy category sends the zero maps of naive `G`-spectra to the zero
morphisms. -/
instance : (toBorelHomotopyCategory.{u} G).PreservesZeroMorphisms where
  map_zero X Y := (congrArg (toBorelHomotopyCategory G).map (zero_eq_toPoint_fromPoint X Y)).trans
    (map_toPoint_comp _)

/-- The sum of the classes of two maps into a loop spectrum is the class of the map that
concatenates the two loops. -/
theorem map_add_map_loop (a b : X ⟶ Z.loop) :
    (toBorelHomotopyCategory G).map a + (toBorelHomotopyCategory G).map b =
      (toBorelHomotopyCategory G).map (prodLift a b ≫ loopMul Z) := by
  have h := (loopStructure (G := G)).loopAdd_comp_map Z (𝟙 ((toBorelHomotopyCategory G).obj X)) a b
  rw [Category.id_comp, Category.id_comp, Category.id_comp] at h
  exact ((loopStructure (G := G)).homAdd_eq_loopAdd Z _ _).trans h

end GSpectrum
