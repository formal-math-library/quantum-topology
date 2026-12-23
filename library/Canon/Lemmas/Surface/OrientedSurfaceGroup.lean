/-
The components and fundamental groups of a closed oriented surface.
-/
import Canon.Lemmas.Bordism.ClosedFundamentalGroup
import Canon.Lemmas.CassonGordon.Filling.OrbitSurface
import Canon.Lemmas.Goldman.Symplectic.SurfaceGroupIso

/-!
# The surface groups of a closed oriented surface

A closed oriented surface, not necessarily connected, has finitely many components, and at every
point the opposite of its fundamental group is the surface group of the genus of the component.

## Main results

* `Surface.finite_connectedComponents`: a compact surface has finitely many components.
* `Surface.exists_fundamentalGroup_mulOpposite_mulEquiv`: at every point of a closed oriented
  surface the opposite of the fundamental group is a surface group.
-/

open scoped Manifold ContDiff

namespace Surface

variable {Q : Type} [TopologicalSpace Q] [CompactSpace Q]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Q]

/-- A compact surface has finitely many connected components. -/
theorem finite_connectedComponents : Finite (ConnectedComponents Q) := by
  have : LocallyConnectedSpace Q :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) Q
  exact finite_of_compact_of_discrete

/-- At every point of a closed oriented surface the opposite of the fundamental group is the
surface group of some genus, that of the component of the point. -/
theorem exists_fundamentalGroup_mulOpposite_mulEquiv [T2Space Q] [IsManifold (𝓡 2) ∞ Q]
    (o : Manifold.Orientation (𝓡 2) Q) (x : Q) :
    ∃ g : ℕ, IsOfType (connectedComponent x) g 0 0 ∧
      Nonempty ((FundamentalGroup Q x)ᵐᵒᵖ ≃* SurfaceGroup g) := by
  obtain ⟨g, hg⟩ := Knot.CassonGordon.exists_isOfType_connectedComponent o x
  have : LocallyConnectedSpace Q :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) Q
  obtain ⟨e⟩ :=
    Goldman.nonempty_fundamentalGroup_mulOpposite_mulEquiv hg ⟨x, mem_connectedComponent⟩
  exact ⟨g, hg, ⟨(MulEquiv.op (MulEquiv.ofBijective _
    (FundamentalGroup.map_subtype_bijective_of_isClopen isClopen_connectedComponent
      ⟨x, mem_connectedComponent⟩))).symm.trans e⟩⟩

end Surface
