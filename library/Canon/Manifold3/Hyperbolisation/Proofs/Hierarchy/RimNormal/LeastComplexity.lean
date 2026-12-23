/-
The complexity of a least surface among those that keep a class that is not fibred.
-/
import Canon.Manifold3.Hyperbolisation.Proofs.Hierarchy.Triangulated.NormalMeasure

/-!
# The complexity of surfaces least for the normal measure

A cut surface that is least for the normal measure has least complexity among the cut surfaces
that keep a class that is not fibred if it has one, as surgery does.

## Main results

* `Manifold3.Hyperbolisation.surfaceComplexity_le_of_normalMeasure_le`
-/

noncomputable section

open Set Topology NormalSurfaces.Haken.Hierarchy
open scoped Manifold ContDiff

namespace Manifold3.Hyperbolisation

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X] {Inv : LevelProperty}

/-- A least cut surface for the normal measure has complexity at most that of a cut surface that
has a class that is not fibred if the least surface has one. -/
theorem surfaceComplexity_le_of_normalMeasure_le {d : LevelDatum Inv X} {S U : Set X}
    (hS : IsCutSurface S) (hU : IsTopCutSurface S → IsTopCutSurface U)
    (hle : normalMeasure d S ≤ normalMeasure d U) : surfaceComplexity S ≤ surfaceComplexity U := by
  classical
  have hm : surfaceMeasure d S ≤ surfaceMeasure d U := by
    rcases Prod.Lex.le_iff.1 hle with h | ⟨-, h⟩
    · by_cases hc : setBoundary d.carrier ⊆ d.cusp ∧ HasNonFibredClass S
      · have hT := (isTopCutSurface_iff.1 (hU (isTopCutSurface_iff.2 ⟨hS, hc.2⟩))).2
        exact surfaceMeasure_le_of_normalMeasure_le (fun _ => hT) hle
      · by_cases htop : setBoundary d.carrier ⊆ d.cusp
        · exact absurd h (not_lt.2 (by simp [normalMeasure, htop, show ¬ HasNonFibredClass S from
            fun hh => hc ⟨htop, hh⟩]))
        · exact surfaceMeasure_le_of_normalMeasure_le (fun h' => absurd h' htop) hle
    · exact h
  rcases Prod.Lex.le_iff.1 hm with h | ⟨h, -⟩
  · exact le_of_lt h
  · exact h.le

end Manifold3.Hyperbolisation

end
