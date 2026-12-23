/-
The ruled map between two arcs of the plane which start on a line.
-/
import Canon.Lemmas.QuantumTrace.Lead.SwapSquare

/-!
# The ruled map between two arcs of the plane

Two arcs `s ↦ (u₀ s, u₁ s)` and `s ↦ (v₀ s, v₁ s)` of the plane which start on the line of the
points with second coordinate `0` are joined by a ruled surface: the point with the coordinates
`(x₀, x₁)` lies on the segment from the point of the first arc with the parameter `ca * x₀` to
the point of the second arc with the parameter `cb * x₀`, with the weights `(1 - x₁) / 2` and
`(1 + x₁) / 2`, moved along the line so that the points with `x₀ = 0` are the points
`(φ x₁, 0)`.  The lines `x₁ = -1` and `x₁ = 1` go onto the two arcs when `φ (-1) = u₀ 0` and
`φ 1 = v₀ 0`.  The swap charts of a triangle (`Skein.IsSwapChart`) are built from this map.

## Main definitions

* `Skein.ruledMap φ u₀ u₁ v₀ v₁ ca cb`: the ruled map.
-/

noncomputable section

namespace Skein

/-- The *ruled map* between the arcs `s ↦ (u₀ s, u₁ s)` and `s ↦ (v₀ s, v₁ s)` of the plane,
read with the speeds `ca` and `cb`: the point `(x₀, x₁)` goes to the combination, with the
weights `(1 - x₁) / 2` and `(1 + x₁) / 2`, of the points of the two arcs with the parameters
`ca * x₀` and `cb * x₀`, moved in the first coordinate so that `(0, x₁)` goes to
`(φ x₁, (1 - x₁) / 2 * u₁ 0 + (1 + x₁) / 2 * v₁ 0)`. -/
def ruledMap (φ u₀ u₁ v₀ v₁ : ℝ → ℝ) (ca cb : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  !₂[φ (x 1) + (1 - x 1) / 2 * (u₀ (ca * x 0) - u₀ 0) + (1 + x 1) / 2 * (v₀ (cb * x 0) - v₀ 0),
    (1 - x 1) / 2 * u₁ (ca * x 0) + (1 + x 1) / 2 * v₁ (cb * x 0)]

/-- The first coordinate of the ruled map. -/
theorem ruledMap_apply_zero (φ u₀ u₁ v₀ v₁ : ℝ → ℝ) (ca cb : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    ruledMap φ u₀ u₁ v₀ v₁ ca cb x 0 =
      φ (x 1) + (1 - x 1) / 2 * (u₀ (ca * x 0) - u₀ 0) + (1 + x 1) / 2 * (v₀ (cb * x 0) - v₀ 0) :=
  rfl

/-- The second coordinate of the ruled map. -/
theorem ruledMap_apply_one (φ u₀ u₁ v₀ v₁ : ℝ → ℝ) (ca cb : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    ruledMap φ u₀ u₁ v₀ v₁ ca cb x 1 =
      (1 - x 1) / 2 * u₁ (ca * x 0) + (1 + x 1) / 2 * v₁ (cb * x 0) :=
  rfl

/-- On the line `x₁ = -1` the ruled map is the first arc, when `φ (-1)` is its starting
abscissa. -/
theorem ruledMap_of_apply_one_eq_neg_one {φ u₀ u₁ v₀ v₁ : ℝ → ℝ} (ca cb : ℝ)
    (hφ : φ (-1) = u₀ 0) {x : EuclideanSpace ℝ (Fin 2)} (hx : x 1 = -1) :
    ruledMap φ u₀ u₁ v₀ v₁ ca cb x = !₂[u₀ (ca * x 0), u₁ (ca * x 0)] := by
  ext i
  fin_cases i
  · change ruledMap φ u₀ u₁ v₀ v₁ ca cb x 0 = u₀ (ca * x 0)
    rw [ruledMap_apply_zero, hx, hφ]
    ring
  · change ruledMap φ u₀ u₁ v₀ v₁ ca cb x 1 = u₁ (ca * x 0)
    rw [ruledMap_apply_one, hx]
    ring

/-- On the line `x₁ = 1` the ruled map is the second arc, when `φ 1` is its starting
abscissa. -/
theorem ruledMap_of_apply_one_eq_one {φ u₀ u₁ v₀ v₁ : ℝ → ℝ} (ca cb : ℝ)
    (hφ : φ 1 = v₀ 0) {x : EuclideanSpace ℝ (Fin 2)} (hx : x 1 = 1) :
    ruledMap φ u₀ u₁ v₀ v₁ ca cb x = !₂[v₀ (cb * x 0), v₁ (cb * x 0)] := by
  ext i
  fin_cases i
  · change ruledMap φ u₀ u₁ v₀ v₁ ca cb x 0 = v₀ (cb * x 0)
    rw [ruledMap_apply_zero, hx, hφ]
    ring
  · change ruledMap φ u₀ u₁ v₀ v₁ ca cb x 1 = v₁ (cb * x 0)
    rw [ruledMap_apply_one, hx]
    ring

end Skein
