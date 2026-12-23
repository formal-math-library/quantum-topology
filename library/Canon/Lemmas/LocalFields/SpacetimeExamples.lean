/-
Examples of classes of spacetimes: oriented manifolds, and manifolds with a volume.
-/
import Canon.Bordism.Glue
import Canon.Bordism.Unoriented.Forget
import Canon.Bordism.Unoriented.Glue
import Canon.Manifold.OrientedManifold
import Canon.FurtherNotions.LocalFields.SpacetimeClass
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# Examples of classes of spacetimes

The oriented manifolds with boundary, compact or not, are a class of spacetimes.  So are the
compact manifolds with a finite measure, such as the volume of a metric; under gluing the volumes
add up.

## Main definitions

* `FurtherNotions.SpacetimeClass.oriented m`: the class of the oriented manifolds of dimension `m + 1`.
* `FurtherNotions.SpacetimeClass.weighted m`: the class of the bordisms with a finite measure.
-/

open MeasureTheory
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions

variable {m : ℕ}

section Unoriented

variable {M N : Unoriented.BordismB.ClosedManifold m} (X : Unoriented.BordismB M N)

/-- A compact manifold with boundary has a countable basis. -/
instance : SecondCountableTopology X.carrier :=
  have : SecondCountableTopology (EuclideanHalfSpace (m + 1)) :=
    inferInstanceAs (SecondCountableTopology {x : EuclideanSpace ℝ (Fin (m + 1)) // 0 ≤ x 0})
  ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace (m + 1)) X.carrier

instance : MeasurableSpace X.carrier := borel _

instance : BorelSpace X.carrier := ⟨rfl⟩

end Unoriented

/-- A bordism with a finite measure, such as the volume of a metric. -/
structure WeightedBordism (M N : Unoriented.BordismB.ClosedManifold m) where
  /-- The bordism. -/
  bordism : Unoriented.BordismB M N
  /-- The measure. -/
  volume : Measure bordism.carrier
  /-- The total volume is finite. -/
  isFiniteMeasure : IsFiniteMeasure volume

/-- An oriented bordism as an oriented manifold with boundary. -/
abbrev toOrientedManifold {M N : BordismB.ClosedOrientedManifold m} (X : BordismB M N) :
    Manifold.OrientedManifold.{0} (𝓡∂ (m + 1)) :=
  have : SecondCountableTopology X.carrier :=
    inferInstanceAs (SecondCountableTopology X.forget.carrier)
  ⟨X.carrier, X.orientation⟩

namespace SpacetimeClass

/-- The class whose spacetimes are all oriented manifolds of dimension `m + 1` with boundary, with
the oriented bordisms. -/
abbrev oriented (m : ℕ) : SpacetimeClass.{1} m where
  Spacetime := Manifold.OrientedManifold.{0} (𝓡∂ (m + 1))
  carrier X := X.carrier
  Boundary := BordismB.ClosedOrientedManifold m
  manifold := BordismB.ClosedOrientedManifold.forget
  Bordism := BordismB
  spacetime := toOrientedManifold
  bordism := BordismB.forget
  diffeomorph _ := Diffeomorph.refl _ _ _
  Gluing X X' Z :=
    {j : (X.carrier → Z.carrier) × (X'.carrier → Z.carrier) // BordismB.IsGluing X X' Z j.1 j.2}
  left g := g.1.1
  right g := g.1.2
  isGluing g := g.2.forget
  exists_gluing X X' := by
    obtain ⟨Z, j₁, j₂, h⟩ := BordismB.exists_isGluing X X'
    exact ⟨Z, ⟨⟨(j₁, j₂), h⟩⟩⟩

/-- The class whose spacetimes are the bordisms with a finite measure.  The measure of a glued
bordism is the sum of those of its two pieces. -/
abbrev weighted (m : ℕ) : SpacetimeClass.{1} m where
  Spacetime := Σ M N : Unoriented.BordismB.ClosedManifold m, WeightedBordism M N
  carrier X := X.2.2.bordism.carrier
  Boundary := Unoriented.BordismB.ClosedManifold m
  manifold := id
  Bordism := WeightedBordism
  spacetime X := ⟨_, _, X⟩
  bordism X := X.bordism
  diffeomorph _ := Diffeomorph.refl _ _ _
  Gluing X X' Z := {j : (X.bordism.carrier → Z.bordism.carrier) ×
    (X'.bordism.carrier → Z.bordism.carrier) //
      Unoriented.BordismB.IsGluing X.bordism X'.bordism Z.bordism j.1 j.2 ∧
        Z.volume = X.volume.map j.1 + X'.volume.map j.2}
  left g := g.1.1
  right g := g.1.2
  isGluing g := g.2.1
  exists_gluing X X' := by
    obtain ⟨Z, j₁, j₂, h⟩ := Unoriented.BordismB.exists_isGluing X.bordism X'.bordism
    have := X.isFiniteMeasure
    have := X'.isFiniteMeasure
    exact ⟨⟨Z, X.volume.map j₁ + X'.volume.map j₂, inferInstance⟩, ⟨⟨(j₁, j₂), h, rfl⟩⟩⟩

end SpacetimeClass

end FurtherNotions
