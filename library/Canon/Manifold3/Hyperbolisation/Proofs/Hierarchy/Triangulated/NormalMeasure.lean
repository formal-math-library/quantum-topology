/-
The measure of the surfaces of a level that are to be normal.
-/
import Canon.Bridge.Proofs.Manifold3.TopSurface.Existence
import Canon.Manifold3.Hyperbolisation.Proofs.Hierarchy.Triangulated.Copies

/-!
# The measure of cut surfaces

At a level all of whose boundary is cusp a normal surface must be that of a class that is not
fibred, so there the surfaces without such a class come last.  The others are measured by their
complexity and the least weight of their copies.

## Main definitions

* `Manifold3.Hyperbolisation.HasNonFibredClass T`: a class that is not fibred lifts off `T`.
* `Manifold3.Hyperbolisation.normalMeasure`.

## Main results

* `Manifold3.Hyperbolisation.isTopCutSurface_iff`
* `Manifold3.Hyperbolisation.surfaceMeasure_le_of_normalMeasure_le`
* `Manifold3.Hyperbolisation.hasNonFibredClass_of_normalMeasure_le`
-/

noncomputable section

open Set Topology NormalSurfaces.Haken.Hierarchy
open scoped Manifold ContDiff

namespace Manifold3.Hyperbolisation

variable {X : Type} [TopologicalSpace X]

/-- Some map to the circle that is not fibred lifts off `T` and has no lift on the boundary. -/
def HasNonFibredClass (T : Set X) : Prop :=
  ∃ f : C(X, Circle),
    (∃ θ : X → ℝ, ContinuousOn θ Tᶜ ∧ ∀ x ∉ T, Circle.exp (θ x) = f x) ∧
    (¬ ∃ L : X → ℝ, ContinuousOn L (TopManifold.boundary 3 X) ∧
      ∀ x ∈ TopManifold.boundary 3 X, Circle.exp (L x) = f x) ∧ IsNonFibredMap f

/-- Surfaces without a class that is not fibred last, if all the boundary is cusp; then by
complexity and least weight of copies. -/
def normalMeasure {Inv : LevelProperty} (d : LevelDatum Inv X) (T : Set X) :
    Bool ×ₗ ((ℕ ×ₗ ℕ) ×ₗ WithTop (ℕ ×ₗ ℕ)) :=
  open Classical in
  toLex (decide (setBoundary d.carrier ⊆ d.cusp ∧ ¬ HasNonFibredClass T), surfaceMeasure d T)

variable {Inv : LevelProperty} {d : LevelDatum Inv X} {S T : Set X}

/-- Where surfaces of such classes compete, the measure is that of complexity and copies. -/
theorem surfaceMeasure_le_of_normalMeasure_le
    (hT : setBoundary d.carrier ⊆ d.cusp → HasNonFibredClass T)
    (hle : normalMeasure d S ≤ normalMeasure d T) : surfaceMeasure d S ≤ surfaceMeasure d T := by
  classical
  have h0 : decide (setBoundary d.carrier ⊆ d.cusp ∧ ¬ HasNonFibredClass T) = false :=
    decide_eq_false fun h => h.2 (hT h.1)
  rcases Prod.Lex.le_iff.1 hle with h | ⟨-, h⟩
  · exact absurd (lt_of_lt_of_eq h h0) (not_lt.2 (Bool.false_le _))
  · exact h

/-- If all the boundary is cusp, what is least has such a class when anything has. -/
theorem hasNonFibredClass_of_normalMeasure_le (htop : setBoundary d.carrier ⊆ d.cusp)
    (hT : HasNonFibredClass T) (hle : normalMeasure d S ≤ normalMeasure d T) :
    HasNonFibredClass S := by
  classical
  by_contra hS
  have h : ¬ normalMeasure d S ≤ normalMeasure d T := by
    simp [normalMeasure, htop, hS, hT, Prod.Lex.le_iff]
  exact h hle

/-- A cut surface is a top cut surface exactly if it has such a class. -/
theorem isTopCutSurface_iff [T2Space X] [CompactSpace X] [ChartedSpace (EuclideanHalfSpace 3) X]
    [IsManifold (𝓡∂ 3) ∞ X] :
    IsTopCutSurface T ↔ IsCutSurface T ∧ HasNonFibredClass T := by
  simp only [HasNonFibredClass, TopManifold.boundary_eq_other_of_chartedSpace]
  exact ⟨fun h => ⟨h.isCutSurface, h.2.2.2.2⟩,
    fun ⟨⟨h1, h2, h3, h4, _⟩, h5⟩ => ⟨h1, h2, h3, h4, h5⟩⟩

end Manifold3.Hyperbolisation

end
