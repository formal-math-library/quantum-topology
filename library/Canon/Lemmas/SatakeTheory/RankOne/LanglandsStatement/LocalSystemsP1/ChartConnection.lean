import Canon.DerivedGeometry.ClassicalPoints
import Canon.DerivedGeometry.QuotientPrestack
import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.DeRhamOpens
import Canon.Lemmas.DerivedGeometry.ToDeRham
import Canon.Lemmas.InfinityCat.NerveElementsPullback
import Canon.Lemmas.RingTheory.Nilpotent.Log

/-!
# The universal connection over animated algebras

Let `F` be a functor of points with a natural unit on reduced algebras, such as a chart of the
projective line on which the coordinate is invertible.  A point of the product of `[g/G]` and the
de Rham prestack of `F` over animated algebras lies over a discrete algebra `R`, so it is a tangent
vector with values in `R` and a unit of the reduced algebra of `R`, and the universal connection
takes it to a point of `pt/G`.  At the origin this is the projection.

## Main results

* `LanglandsStatement.ProjectiveLine.exists_reducedPiZero_functor`
-/

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory DerivedGeometry InfinityCat
open Simplicial

noncomputable section

namespace SatakeTheory.RankOne.LanglandsStatement.ProjectiveLine

variable {k : Type u} [CommRing k]

variable (k) in
/-- On discrete algebras the reduced components are a functor isomorphic to the reduced quotient,
so a natural unit on reduced algebras is a natural unit on them. -/
theorem exists_reducedPiZero_functor :
    ∃ Ψ : CommAlgCat.{u} k ⥤ CommAlgCat.{u} k,
      animatedAlgebras.ofAlgebraFunctor k ≫ animatedAlgebras.reducedPiZero k = nerveMap Ψ ∧
        Nonempty (Ψ ≅ CommAlgCat.nilradicalReduction k) := by
  obtain ⟨Φ, ⟨η⟩, hΦ⟩ := exists_functor_ofAlgebraFunctor_piZero k
  refine ⟨Φ ⋙ CommAlgCat.nilradicalReduction k, ?_,
    ⟨Functor.isoWhiskerRight η (CommAlgCat.nilradicalReduction k)⟩⟩
  rw [animatedAlgebras.reducedPiZero, reassoc_of% hΦ]
  rfl

end SatakeTheory.RankOne.LanglandsStatement.ProjectiveLine
