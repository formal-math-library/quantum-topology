/-
Data whose solutions of non-positive index are rigid.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.ContractionData

/-!
# Good paths of frames and gradients

For a potential `f` of the spectral flow the index of a solution from `p` to `q` is its value
`f p - f q` plus eight times the drop of the functional.  A path of frames and a path of gradients
are good when no solution between critical points has negative value and those of value zero
between irreducible points have no kernel.  Their rigid solutions are then the solutions of index
zero, and this persists under small changes of the frames.

* `FarTopology.InstantonClosed.pathValue`: the value.
* `FarTopology.InstantonClosed.IsGoodPath`: good data.
-/

open scoped Manifold ContDiff Quaternion
open Set InstantonFloer.Closed

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}

/-- The value of a pair of connections: the difference of the potential plus eight times the drop
of the functional. -/
def pathValue (P : PerturbationFamily e) (π : P.Element) (f : Form M → ℝ) (p q : Form M) : ℝ :=
  f p - f q + 8 * (perturbedChernSimons P π p - perturbedChernSimons P π q)

/-- No solution between critical points has negative value, and those of value zero between
irreducible points have no kernel. -/
structure IsGoodPath (P : PerturbationFamily e) (π : P.Element) (f : Form M → ℝ)
    (F : ℝ → OrientedFrame o) (G : ℝ → Form M → Form M) : Prop where
  /-- No value is negative. -/
  nonneg : ∀ p ∈ criticalSet P π, ∀ q ∈ criticalSet P π, ∀ A, IsPathSolution e F G p q A →
    0 ≤ pathValue P π f p q
  /-- The solutions of value zero are rigid. -/
  rigid : ∀ p ∈ criticalSet P π, IsIrreducible e p → ∀ q ∈ criticalSet P π, IsIrreducible e q →
    ∀ A, IsPathSolution e F G p q A → pathValue P π f p q = 0 →
      ∀ u ∈ sections e, pathLinearization e F G A u = 0 → u = 0

end FarTopology.InstantonClosed

end
