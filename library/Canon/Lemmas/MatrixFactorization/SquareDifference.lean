import Canon.Algebra.Homology.MatrixFactorization.Category
import Canon.Algebra.Homology.MatrixFactorization.KoszulFactorization
import Mathlib.RingTheory.MvPowerSeries.Rename

/-!
# The factorization `{x - y, x + y}` of `x² - y²` over a ring of power series

For two sets of variables `x`, `y`, a variable `x_i` and a variable `y_j`, the rank-one
factorization `{x_i - y_j, x_i + y_j}` is a matrix factorization of `x_i² - y_j²` over
`K[[x, y]]`.  It serves as an example of a factorization of a difference `w₁(x) - w₂(y)` of
potentials in separate sets of variables.
-/

universe u

namespace MatrixFactorization

/-- In `K[[x, y]]` the product `(x_i - y_j) (x_i + y_j)` is the difference `x_i² - y_j²` of the
images of `x_i² ∈ K[[x]]` and `y_j² ∈ K[[y]]`. -/
theorem squareDifference_mul (K : Type u) [CommRing K] {X Y : Type u} (i : X) (j : Y) :
    ((MvPowerSeries.X (Sum.inl i) - MvPowerSeries.X (Sum.inr j) : MvPowerSeries (X ⊕ Y) K) *
        (MvPowerSeries.X (Sum.inl i) + MvPowerSeries.X (Sum.inr j))) =
      MvPowerSeries.rename (Function.Embedding.inl : X ↪ X ⊕ Y) (MvPowerSeries.X i ^ 2) -
        MvPowerSeries.rename (Function.Embedding.inr : Y ↪ X ⊕ Y) (MvPowerSeries.X j ^ 2) := by
  rw [map_pow, map_pow, MvPowerSeries.rename_X, MvPowerSeries.rename_X,
    Function.Embedding.inl_apply, Function.Embedding.inr_apply]
  ring

/-- The rank-one factorization `{x_i - y_j, x_i + y_j}` of `x_i² - y_j²` over `K[[x, y]]`: both
modules are `K[[x, y]]`, the map `M⁰ → M¹` is the multiplication by `x_i - y_j` and the map
`M¹ → M⁰` is the multiplication by `x_i + y_j`. -/
noncomputable def squareDifference (K : Type u) [CommRing K] {X Y : Type u} (i : X) (j : Y) :
    MatrixFactorization.{u} (MvPowerSeries (X ⊕ Y) K)
      (MvPowerSeries.rename (Function.Embedding.inl : X ↪ X ⊕ Y) (MvPowerSeries.X i ^ 2) -
        MvPowerSeries.rename (Function.Embedding.inr : Y ↪ X ⊕ Y) (MvPowerSeries.X j ^ 2)) :=
  ⟨Duplex.rankOne _ _ (squareDifference_mul K i j), Module.Free.self _, Module.Free.self _⟩

end MatrixFactorization
