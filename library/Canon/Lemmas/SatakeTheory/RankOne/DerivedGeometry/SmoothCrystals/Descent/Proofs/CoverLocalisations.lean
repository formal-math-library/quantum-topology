import Canon.DerivedGeometry.SmoothVarieties
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Comparison.Proofs.CochainLocalisation
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Descent.EtaleCharts
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.SmoothCrystals.Descent.OpenSectionsLocalization

/-!
# Derived D-modules on a finite affine cover

For a smooth separated scheme of finite type over a field of characteristic zero, the localisation
of complexes of quasi-coherent D-modules at quasi-isomorphisms is stable and cocomplete, and a
finite cover by affine opens with étale coordinates gives colimit preserving restrictions to the
derived modules over the differential operators of the opens, with fully faithful right adjoints,
which detect zero objects.

## Main results

* `DerivedGeometry.SmoothCrystals.isNoetherian_of_smoothSeparatedFiniteType`;
-/

universe u

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace InfinityCat SSet Simplicial

noncomputable section

namespace SatakeTheory.RankOne.DerivedGeometry.SmoothCrystals

open _root_.DerivedGeometry

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}

/-- A smooth scheme of finite type over a field is Noetherian. -/
theorem isNoetherian_of_smoothSeparatedFiniteType (hX : smoothSeparatedFiniteType k X) :
    AlgebraicGeometry.IsNoetherian X.left :=
  have := hX.1
  have := hX.2.2
  have : CompactSpace X.left := QuasiCompact.compactSpace_of_compactSpace X.hom
  { __ := LocallyOfFiniteType.isLocallyNoetherian X.hom }

/-- A smooth separated scheme over a field is separated. -/
theorem isSeparated_of_smoothSeparatedFiniteType (hX : smoothSeparatedFiniteType k X) :
    X.left.IsSeparated :=
  have := hX.2.1
  ⟨by rw [← terminal.comp_from X.hom]; infer_instance⟩

end SatakeTheory.RankOne.DerivedGeometry.SmoothCrystals

end
