/-
A listed closed 3-manifold cut along a flat surface, as a computed list of tetrahedra.
-/
import Canon.Lemmas.NormalSurfaces.Haken.Retriangulate.CutGluing
import Canon.Lemmas.NormalSurfaces.Haken.Retriangulate.CutList
import Canon.Lemmas.NormalSurfaces.Haken.Retriangulate.CutSurface
import Canon.Manifold3.SphereRecognition.Proofs.ListedGluing

/-!
# The cut manifold of a listed gluing

For a triangulated closed 3-manifold given by a list and flat coordinates on the gluing computed
from it, the cut list is a list of tetrahedra whose space is the manifold without the open slab
about the flat surface: the manifold cut along the surface, when the sides can be chosen.

## Main results

* `NormalSurfaces.Retriangulate.isTetrahedronList_cutList`.
* `NormalSurfaces.Retriangulate.nonempty_homeomorph_cutList`.
-/

open Set Topology Manifold3 NormalSurface TetrahedralGluing

namespace NormalSurfaces.Retriangulate

variable {d : ℕ × List (List ℕ)} (hd : IsTriangulatedClosedManifold d)
  {g : TetrahedralGluing (Fin (tetraList d).length)} (hg : g.numberList = listedGluing d)
  {y : Fin (tetraList d).length × Fin 10 → ℕ} (hy : IsFlatCoordinates g y)
include hd hg hy

/-- The labels read by corners, on which the coordinates are numbers. -/
private theorem exists_labels :
    ∃ V : Fin (tetraList d).length → Fin 4 → Fin (d.1 + 1),
      (∀ (t : Fin (tetraList d).length) (b : Fin 4), cornerLabel (tetraList d) t b = V t b) ∧
        IsLabelledNumbers V y ∧
          Nonempty (↥(flatSlab g y {r | |r| < 1 / 4})ᶜ ≃ₜ ↥(cutComplement V y)) := by
  obtain ⟨V, hlab, hVi, hset, htwo, hconn, -⟩ := exists_listedTetrahedra hd
  obtain ⟨g', hg'⟩ := exists_isPairingOf hVi htwo
  obtain rfl : g = g' :=
    numberList_injective (hg.trans (hg'.numberList_eq_listedGluing hlab hVi htwo).symm)
  exact ⟨V, fun t b => (hlab t).2 b, hg'.isLabelledNumbers hVi htwo hconn hy hset,
    hg'.nonempty_homeomorph_cutComplement hVi htwo hconn hy⟩

/-- **The cut list is a list of tetrahedra.** -/
theorem isTetrahedronList_cutList : IsTetrahedronList (cutList d (coordinateList y)) := by
  obtain ⟨V, hV, h, -⟩ := exists_labels hd hg hy
  exact IsLabelledNumbers.isTetrahedronList_cutList hV h

/-- **Its space is the manifold outside the open slab about the flat surface.** -/
theorem nonempty_homeomorph_cutList :
    Nonempty (tetrahedraSpace (cutList d (coordinateList y)) ≃ₜ
      ↥(flatSlab g y {r | |r| < 1 / 4})ᶜ) := by
  obtain ⟨V, hV, h, ⟨e⟩⟩ := exists_labels hd hg hy
  obtain ⟨e'⟩ := IsLabelledNumbers.nonempty_homeomorph_cutList hV h
  exact ⟨e'.trans e.symm⟩

end NormalSurfaces.Retriangulate
