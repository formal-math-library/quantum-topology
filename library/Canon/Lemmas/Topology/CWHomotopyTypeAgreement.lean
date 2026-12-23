import Canon.AlgebraicGeometry.Spectral.ZariskiSpectrum
import Canon.AlgebraicTopology.SimplicialCategory.HomotopyCategory
import Canon.Topology.CWComplex.HomotopyType

/-!
# The homotopy type of a CW complex, in categories of spaces

The property of an object of `TopCat`, or of a compactly generated space, to have the homotopy type
of a CW complex is `Topology.HasCWHomotopyType` of the underlying space.

## Main results

* `TopCat.hasCWHomotopyType_iff`;
* `CompactlyGenerated.hasCWHomotopyType_iff`;
* `Topology.hasCWHomotopyType_iff_exists`.
-/

open scoped ContinuousMap

universe u

/-- A space has the homotopy type of a CW complex exactly if it is homotopy equivalent to a
Hausdorff space with the structure of a CW complex on all of it. -/
theorem Topology.hasCWHomotopyType_iff_exists (X : Type u) [TopologicalSpace X] :
    Topology.HasCWHomotopyType X ↔ ∃ (Y : Type u) (_ : TopologicalSpace Y), T2Space Y ∧
      Nonempty (Topology.CWComplex (Set.univ : Set Y)) ∧ Nonempty (X ≃ₕ Y) := by
  constructor
  · rintro ⟨K, tK, cK, h⟩
    exact ⟨K, tK, cK.toT2Space, ⟨cK.toCWComplex⟩, h⟩
  · rintro ⟨Y, tY, hY, ⟨c⟩, h⟩
    exact ⟨Y, tY, { toT2Space := hY, toCWComplex := c }, h⟩

/-- For an object of `TopCat` the property is that of its space. -/
theorem TopCat.hasCWHomotopyType_iff (X : TopCat.{u}) :
    X.HasCWHomotopyType ↔ Topology.HasCWHomotopyType X :=
  (Topology.hasCWHomotopyType_iff_exists X).symm

/-- For a compactly generated space the property is that of its space. -/
theorem CompactlyGenerated.hasCWHomotopyType_iff (X : CompactlyGenerated.{u, u}) :
    CompactlyGenerated.HasCWHomotopyType X ↔ Topology.HasCWHomotopyType X := by
  rw [Topology.hasCWHomotopyType_iff_exists]
  exact ⟨fun ⟨Y, tY, hY, hc, h⟩ => ⟨Y, tY, hY, hc, h⟩,
    fun ⟨Y, tY, hY, hc, h⟩ => ⟨Y, tY, hY, hc, h⟩⟩
