/-
Lifts of the points of the curves that differ by one turn.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FineFields

/-!
# One turn more

The collars of the curves are periodic. So a lift of the points of a tuple remains one if we add a
period to one of its coordinates.

## Main result

* `SeibergWitten.HeegaardPlug.IsAligning.mem_points_update`
-/

open HeegaardFloer Manifold SymmetricProductSpace
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : ℕ → Set (S × ℝ)} {T L w : ℝ}
  {F : ∀ n, PlugField o ι a b c (thin n) T L} {A : ℕ → Set M} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ : ℕ → ℝ} {δ₀ : ℝ}

/-- **One turn more** about a curve leads to the same points. -/
theorem IsAligning.mem_points_update (hA : IsAligning F w A P ν ε δ δ₀)
    {y : SymmetricProductSpace S g} {x : Fin g ⊕ Fin g → ℝ} (hx : ∀ i, P i (x i) ∈ points y)
    (j i : Fin g ⊕ Fin g) : P i (Function.update x j (x j + w) i : ℝ) ∈ points y := by
  obtain rfl | hij := eq_or_ne i j
  · rw [Function.update_self, ← ((hA.isCollar i).eq_iff (x i) _ (by simpa using hA.pos)
      (by simpa using hA.pos)).2 ⟨1, by simp⟩]
    exact hx i
  · rw [Function.update_of_ne hij]
    exact hx i

end SeibergWitten.HeegaardPlug
