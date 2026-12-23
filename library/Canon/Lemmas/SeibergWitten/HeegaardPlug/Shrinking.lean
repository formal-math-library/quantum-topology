/-
Neighbourhoods of the handles of a plug that become thin.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PlugSequence

/-!
# Neighbourhoods of thin handles

The handles of a thinning sequence of fields lie in closed sets that shrink with them.

## Main definition

* `SeibergWitten.HeegaardPlug.IsShrinking F A`: these sets.
-/

open Complex Filter Manifold Set Topology
open scoped ContDiff Manifold Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : ℕ → Set (S × ℝ)} {T L : ℝ}

/-- The closed sets `A n` are neighbourhoods of the handles of the fields `F n`, and shrink with
them: they leave each visible point, and their times tend to `1` and `2`. -/
structure IsShrinking (F : ∀ n, PlugField o ι a b c (thin n) T L) (A : ℕ → Set M) : Prop where
  isClosed (n : ℕ) : IsClosed (A n)
  handles_subset (n : ℕ) : (F n).handles ⊆ interior (A n)
  eventually_notMem (x : M) (hx : x ∈ (F 0).visible) : ∀ᶠ p in atTop ×ˢ 𝓝 x, p.2 ∉ A p.1
  eventually_time (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n in atTop, ∀ x ∈ A n, ∃ t : ℝ,
    (|t - 1| < ε ∨ |t - 2| < ε) ∧ (F 0).winding x = exp (2 * π / T * (t * I))

end SeibergWitten.HeegaardPlug
