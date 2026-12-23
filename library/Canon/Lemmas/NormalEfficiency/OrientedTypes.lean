/-
Closed surfaces with an orientation in homology.
-/
import Canon.Lemmas.Checks.Surface.ClosedSurfaces
import Canon.Lemmas.Manifold.Orientation.Homological
import Canon.Lemmas.Port.Manifold.Surface.Smoothable

/-!
# The types of the closed surfaces with an orientation

A closed connected surface with an orientation in homology has a smooth structure, in which it is
orientable, so it is a sphere with handles.  In particular the projective plane and the Klein
bottle have no orientation.

## Main results

* `ComparisonTheorems.NormalEfficiency.exists_isOfType_of_orientation`
* `ComparisonTheorems.NormalEfficiency.not_isNonorientableOfGenus_of_orientation`
-/

open Set
open scoped Manifold ContDiff

namespace ComparisonTheorems.NormalEfficiency

variable {S : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]

/-- **A closed connected surface with an orientation is a sphere with handles.** -/
theorem exists_isOfType_of_orientation (h : Nonempty (TopManifold.Orientation 2 S)) :
    ∃ g, Surface.IsOfType S g 0 0 := by
  obtain ⟨cs, hcs⟩ := Port.exists_chartedSpace_isManifold_of_surface
    (Port.manifoldInterior_eq_univ_of_chartedSpace (n := 2) (M := S))
  let _ := cs
  have := hcs
  have h' := Manifold.isOrientableB_iff_nonempty_orientation (I := 𝓡 2) (M := S)
  rw [finrank_euclideanSpace_fin] at h'
  obtain ⟨o⟩ := h'.2 h
  obtain ⟨g, ⟨Sg, -⟩, -⟩ := Checks.ClosedSurfaces.existsUnique_closedOriented o
  exact ⟨g, Sg.isOfType⟩

/-- **A surface with crosscaps has no orientation.** -/
theorem not_isNonorientableOfGenus_of_orientation
    (h : Nonempty (TopManifold.Orientation 2 S)) (g : ℕ) : ¬Surface.IsNonorientableOfGenus S g :=
  fun hN => by
    obtain ⟨k, hk⟩ := exists_isOfType_of_orientation h
    exact hN.not_isOfType k hk

end ComparisonTheorems.NormalEfficiency
