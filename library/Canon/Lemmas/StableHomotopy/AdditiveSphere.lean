import Canon.Lemmas.StableHomotopy.Additive
import Canon.Lemmas.StableHomotopy.Sphere

/-!
# The identity of the sphere spectrum is not zero

In the homotopy category of spectra the identity of the sphere spectrum does not factor through
the point spectrum; hence it is not the zero morphism, and its sum with itself is not itself.
These facts show that the groups of morphisms of `ho S` are not all trivial.
-/

universe u

open CategoryTheory Limits

noncomputable section

namespace SequentialSpectrum

/-- In `ho S` the identity of the sphere spectrum does not factor through the image of the point
spectrum: otherwise the two would be isomorphic, the latter being terminal. -/
theorem comp_ne_id_sphereSpectrum
    (t : toHomotopyCategory.obj sphereSpectrum.{u} ⟶ toHomotopyCategory.obj point.{u})
    (s : toHomotopyCategory.obj point.{u} ⟶ toHomotopyCategory.obj sphereSpectrum.{u}) :
    t ≫ s ≠ 𝟙 (toHomotopyCategory.obj sphereSpectrum.{u}) := fun h =>
  isEmpty_iso_sphereSpectrum_pointSpectrum.false
    (show toHomotopyCategory.obj sphereSpectrum.{u} ≅ toHomotopyCategory.obj point.{u} from
      ⟨t, s, h, pointIsTerminalHo.hom_ext _ _⟩)

/-- The identity of the sphere spectrum is not the zero morphism of `ho S`. -/
theorem id_sphereSpectrum_ne_hoZero :
    𝟙 (toHomotopyCategory.obj sphereSpectrum.{u}) ≠ hoZero _ sphereSpectrum.{u} := fun h =>
  comp_ne_id_sphereSpectrum (pointIsTerminalHo.from _)
    (toHomotopyCategory.map (fromPoint sphereSpectrum.{u}.suspension.loop) ≫
      inv (toHomotopyCategory.map sphereSpectrum.{u}.loopUnit))
    ((Category.assoc _ _ _).symm.trans h.symm)

/-- In `ho S` the sum of the identity of the sphere spectrum with itself is not the identity. -/
theorem hoAdd_id_sphereSpectrum_ne :
    hoAdd sphereSpectrum.{u} (𝟙 _) (𝟙 _) ≠ 𝟙 (toHomotopyCategory.obj sphereSpectrum.{u}) :=
  fun h =>
    letI := hoAddGroup (toHomotopyCategory.obj sphereSpectrum.{u}) sphereSpectrum.{u}
    id_sphereSpectrum_ne_hoZero (add_eq_left.1 h)

end SequentialSpectrum
