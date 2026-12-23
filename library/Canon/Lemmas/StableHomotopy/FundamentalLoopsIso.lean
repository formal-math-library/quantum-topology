import Canon.Lemmas.StableHomotopy.FundamentalLoops

/-!
# Spectra with fundamental loops are isomorphic in the homotopy category

A spectrum with fundamental loops corepresents `π_0` on the homotopy category of spectra, with
its fundamental class as the universal element.  Hence two such spectra are isomorphic in the
homotopy category, by the isomorphism that takes one fundamental class to the other: up to
isomorphism in `ho S` there is one sphere spectrum.
-/

universe u

open CategoryTheory

namespace SequentialSpectrum

namespace FundamentalLoops

variable {A B : SequentialSpectrum.{u}} (F : FundamentalLoops A) (G : FundamentalLoops B)

/-- The morphism `A ⟶ B` of the homotopy category between two spectra with fundamental loops
that takes the fundamental class of `A` to that of `B`. -/
noncomputable def compare : HomotopyClasses A B :=
  (F.homotopyClassesEquiv B).symm G.unit

/-- The comparison morphism takes the fundamental class to the fundamental class. -/
theorem hoHomotopyGroup_map_compare : (hoHomotopyGroup 0).map (F.compare G) F.unit = G.unit := by
  rw [← F.homotopyClassesEquiv_apply]
  exact Equiv.apply_symm_apply _ _

/-- The comparison morphisms of two spectra with fundamental loops are inverse to each other. -/
theorem compare_comp_compare : F.compare G ≫ G.compare F = 𝟙 _ := by
  apply (F.homotopyClassesEquiv A).injective
  rw [F.homotopyClassesEquiv_apply, F.homotopyClassesEquiv_apply]
  refine (Functor.map_comp_apply (hoHomotopyGroup 0) (F.compare G) (G.compare F) F.unit).trans ?_
  refine (congrArg _ (F.hoHomotopyGroup_map_compare G)).trans ?_
  refine (G.hoHomotopyGroup_map_compare F).trans ?_
  exact (Functor.map_id_apply (hoHomotopyGroup 0) (toHomotopyCategory.obj A) F.unit).symm

/-- Two spectra with fundamental loops are isomorphic in the homotopy category of spectra, by
the isomorphism that takes the fundamental class of one to that of the other. -/
noncomputable def iso : toHomotopyCategory.obj A ≅ toHomotopyCategory.obj B where
  hom := F.compare G
  inv := G.compare F
  hom_inv_id := F.compare_comp_compare G
  inv_hom_id := G.compare_comp_compare F

/-- The isomorphism of two spectra with fundamental loops takes the fundamental class to the
fundamental class. -/
theorem hoHomotopyGroup_map_iso_hom : (hoHomotopyGroup 0).map (F.iso G).hom F.unit = G.unit :=
  F.hoHomotopyGroup_map_compare G

end FundamentalLoops

end SequentialSpectrum
