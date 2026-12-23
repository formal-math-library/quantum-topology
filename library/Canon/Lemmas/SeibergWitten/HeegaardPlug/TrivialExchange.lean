/-
The exchange of each handle with itself.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FineScale
import Canon.Lemmas.SeibergWitten.HeegaardPlug.HandleExchange

/-!
# The exchange of each handle with itself

Two copies of a plug can exchange the fields in their handles, with a matrix that mixes the handles.
The conditions on this matrix hold if it is the identity.

## Main result

* `SeibergWitten.HeegaardPlug.holdsWithScale_isFrameIdentification_one`
-/

open Manifold Metric Set
open scoped ContDiff Manifold

namespace SeibergWitten.HeegaardPlug

variable {M : Type} {S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {T L w : ℝ} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {thin : ℕ → Set (S × ℝ)}
  {F : ∀ n, PlugField o ι a b c (thin n) T L} {A : ℕ → Set M} {ε δ : ℕ → ℝ}

/-- **The identity exchanges each handle with itself**: for fine fields it respects their frames,
and all functions `m`. -/
theorem holdsWithScale_isFrameIdentification_one {α : Type*} (m : M → α) :
    HoldsWithScale F w A P ν ε δ fun {_ _ H _ B} _ _ N => ∀ i j,
      (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℝ) i j ≠ 0 → i.isLeft = j.isLeft ∧
        IsFrameIdentification N.frame N.frame (N.exchange i j (H.radius 0)) ∧
          ∀ p ∈ ball 0 B, m (N.handle j p) = m (N.handle i p) := by
  refine .of_isFlat ⟨0, 0, 1, one_pos, fun _ _ _ _ _ _ _ _ _ _ _ => .of_forall fun _ =>
    .of_forall fun _ => .of_forall fun _ _ _ _ => .of_forall fun _ => .of_forall fun _ =>
      eventually_nhdsWithin_of_forall fun μ hμ N _ i j hij => ?_⟩
  obtain rfl : i = j := by
    by_contra h
    exact hij (Matrix.one_apply_ne h)
  exact ⟨rfl, N.isFrameIdentification_exchange (ne_of_gt hμ) fun _ _ => rfl, fun _ _ => rfl⟩

end SeibergWitten.HeegaardPlug
