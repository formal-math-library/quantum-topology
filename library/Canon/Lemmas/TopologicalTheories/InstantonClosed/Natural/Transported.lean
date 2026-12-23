/-
Admissible data on a frame homotopic to a given one, from a pointwise rotation.
-/
import Canon.InstantonFloer.Closed.Continuation
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Natural.HomotopicFrame

/-!
# Comparable data in a given class of frames

A pointwise rotation carries admissible data on any frame to a frame homotopic to a given frame
`e`, so they compare with every choice on `e` by interpolating data.

* `FarTopology.InstantonClosed.exists_comparable_of`: the comparable data, from the rotation.
-/

open scoped Manifold ContDiff

namespace FarTopology.InstantonClosed

open InstantonFloer.Closed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M}

/-- **Comparable data in the class of a frame.**  If admissible data go to every rotated frame
with the same graded homology, then for admissible data on any frame there are such data on a
frame which interpolating data join to `e`. -/
theorem exists_comparable_of
    (rotation : ∀ (e₁ e₂ : OrientedFrame o), IsRotation e₁ e₂ →
      ∀ (P₁ : PerturbationSpace e₁) (π₁ : P₁.Element)
        (d₁ : OrientationData P₁.toPerturbationFamily π₁),
        IsAdmissible P₁.toPerturbationFamily π₁ →
        ∃ (P₂ : PerturbationSpace e₂) (π₂ : P₂.Element)
          (d₂ : OrientationData P₂.toPerturbationFamily π₂),
          IsAdmissible P₂.toPerturbationFamily π₂ ∧
            ∀ j : ZMod 8, Nonempty (gradedHomology d₂ j ≃+ gradedHomology d₁ j))
    (e e₀ : OrientedFrame o) (P₀ : PerturbationSpace e₀) (π₀ : P₀.Element)
    (d₀ : OrientationData P₀.toPerturbationFamily π₀)
    (h₀ : IsAdmissible P₀.toPerturbationFamily π₀) :
    ∃ (e₁ : OrientedFrame o) (P₁ : PerturbationSpace e₁) (π₁ : P₁.Element)
      (d₁ : OrientationData P₁.toPerturbationFamily π₁),
      IsAdmissible P₁.toPerturbationFamily π₁ ∧
      (∀ j : ZMod 8, Nonempty (gradedHomology d₁ j ≃+ gradedHomology d₀ j)) ∧
      ∀ (P : PerturbationSpace e) (π : P.Element),
        Nonempty (Homotopy P.toPerturbationFamily π P₁.toPerturbationFamily π₁) := by
  obtain ⟨e₁, hrot, hhom⟩ := exists_rotated_frame_nonempty_homotopy e e₀
  obtain ⟨P₁, π₁, d₁, h₁, hiso⟩ := rotation e₀ e₁ hrot P₀ π₀ d₀ h₀
  exact ⟨e₁, P₁, π₁, d₁, h₁, hiso,
    fun P π => hhom P.toPerturbationFamily π P₁.toPerturbationFamily π₁⟩

end FarTopology.InstantonClosed
