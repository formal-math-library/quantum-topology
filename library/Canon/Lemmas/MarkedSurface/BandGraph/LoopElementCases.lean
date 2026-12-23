/-
The cases of the element of a closed loop.
-/
import Canon.Lemmas.MarkedSurface.BandGraph.CrossingCount
import Canon.Lemmas.MarkedSurface.BandGraph.Parametrisation
import Canon.MarkedSurface.BandGraph.LoopElement
import Mathlib.Tactic.LinearCombination

/-!
# The cases of loop elements

A contractible closed loop has no crossing sequence, so the two cases of its element exclude each
other, and a kink changes the sign of the element.

## Main results

* `MarkedSurface.isLoopElement_iff_of_nullhomotopic`: a contractible loop.
* `MarkedSurface.isLoopElement_succ_iff`: a kink changes the sign.
* `MarkedSurface.EssentialLoop.IsParametrisation.isLoopElement_iff`: an essential loop.
-/

open scoped Manifold Classical

noncomputable section

namespace MarkedSurface

open ClusterAlgebra Cluster

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) 1 S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
  {o : Manifold.Orientation (𝓡∂ 2) S} {M : Finset S} {ι : Type*} {T : ι → Arc (𝓡∂ 2) M}
  {P : Type*} [CoefficientSemifield P] {F : Type*} [Field F] [Algebra (MonoidAlgebra ℤ P) F]
  {R : Realisation o T} {S₀ : SemifieldSeed P F ι} {ζ : C(Circle, {x : S // x ∉ (↑M : Set S)})}

/-- A contractible loop with `k` kinks has the element `(-1) ^ k * (-2)` and no other, on a surface
without punctures. -/
theorem isLoopElement_iff_of_nullhomotopic (hbd : ∀ p ∈ M, p ∈ (𝓡∂ 2).boundary S)
    (h : ζ.Nullhomotopic) (k : ℕ) (z : F) :
    IsLoopElement R S₀ ζ k z ↔ z = (-1) ^ k * (-2) := by
  refine ⟨?_, fun e => ⟨hbd, Or.inl ⟨h, e⟩⟩⟩
  rintro ⟨-, ⟨-, e⟩ | ⟨d, c, Pmin, J, s, ⟨⟨η, hη, hc⟩, -⟩, -⟩⟩
  · exact e
  · obtain ⟨x, hx⟩ := h
    exact absurd ⟨x, hη.symm.trans hx⟩ hc.not_nullhomotopic

/-- One more kink changes the sign. -/
theorem isLoopElement_succ_iff (k : ℕ) (z : F) :
    IsLoopElement R S₀ ζ (k + 1) z ↔ IsLoopElement R S₀ ζ k (-z) := by
  have key : ∀ a b : F, a * z = (-1) ^ (k + 1) * b ↔ a * -z = (-1) ^ k * b := fun a b => by
    rw [pow_succ]
    constructor <;> intro e <;> linear_combination -e
  unfold IsLoopElement
  refine and_congr_right fun _ => or_congr (and_congr_right fun _ => ?_) ?_
  · simpa using key 1 (-2)
  · exact exists₅_congr fun d c Pmin J s => exists_congr fun hc => and_congr_right fun _ =>
      and_congr_right fun _ => and_congr_right fun _ => key _ _

/-- The element of an essential loop is given by the good matchings of its band graph. -/
theorem EssentialLoop.IsParametrisation.isLoopElement_iff {ℓ : EssentialLoop (𝓡∂ 2) M}
    (h : ℓ.IsParametrisation ζ) (hbd : ∀ p ∈ M, p ∈ (𝓡∂ 2).boundary S) (z : F) :
    IsLoopElement R S₀ ζ 0 z ↔
      ∃ (d : ℕ) (c : CrossingPath R.triangulation.side d) (Pmin : Finset c.SnakeEdge)
        (J : Finset c.SnakeEdge → Finset (Fin d)) (s : P)
        (hc : c.IsLoopCrossingSequence ζ), c.IsMinimalMatching Pmin ∧
          (∀ Q ∈ c.goodMatchings, c.IsHeightSet Pmin Q (J Q)) ∧
          (s : WithZero P) =
            ∑ Q ∈ c.goodMatchings, ((∏ j ∈ J Q, S₀.y (c.label j) : P) : WithZero P) ∧
          SemifieldSeed.coeff s * (∏ j, S₀.x (c.label j)) * z =
            ∑ Q ∈ c.goodMatchings,
              SemifieldSeed.coeff (∏ j ∈ J Q, S₀.y (c.label j)) * c.goodWeight hc.isClosed S₀.x Q := by
  rw [IsLoopElement, and_iff_right hbd, or_iff_right fun e => h.not_nullhomotopic e.1]
  simp only [pow_zero, one_mul]

end MarkedSurface

end
