/-
Maps between segments of the real line.
-/
import Canon.Lemmas.PiecewiseLinear.WeakTopology
import Canon.Lemmas.SimplicialComplex.Points

/-!
# Maps of segments of the real line

The unit interval `realSegment 0 1` and the unit interval broken at its midpoint,
`realBrokenSegment 0 (1/2) 1`, are mapped to each other by the identity, by the hat map
`x ↦ 1 - |2 * x - 1|`, by the map `x ↦ max (x / 2) (3 * x / 2 - 1 / 2)` and by the squaring map,
and the identity maps the unit interval to the complex of its points,
`Geometry.SimplicialComplex.ofPoints`: the statements `mapsTo_*` say which of these maps take
which underlying space into which.
-/

namespace Geometry.SimplicialComplex

open Set

/-- Every face of a segment lies in its edge. -/
theorem convexHull_subset_Icc_of_mem_faces_realSegment {a b : ℝ} {hab : a < b} {s : Finset ℝ}
    (hs : s ∈ (realSegment a b hab).faces) : convexHull ℝ (s : Set ℝ) ⊆ Icc a b :=
  convexHull_subset_Icc_of_subset_pair hab.le hs.2

/-- The identity takes the unit interval into the unit interval broken at its midpoint. -/
theorem mapsTo_id_realSegment_realBrokenSegment :
    MapsTo (fun x : ℝ => x) (realSegment 0 1 zero_lt_one).space
      (realBrokenSegment 0 (1 / 2) 1 one_half_pos one_half_lt_one).space := fun x hx => by
  rw [space_realBrokenSegment]
  rwa [space_realSegment] at hx

/-- The identity takes the unit interval into the complex of its points. -/
theorem mapsTo_id_realSegment_ofPoints :
    MapsTo (fun x : ℝ => x) (realSegment 0 1 zero_lt_one).space
      (ofPoints (Icc (0 : ℝ) 1)).space := fun x hx => by
  rw [space_ofPoints]
  rwa [space_realSegment] at hx

/-- The hat map `x ↦ 1 - |2 * x - 1|`, with the values `0`, `1`, `0` at `0`, `1/2`, `1`, takes
the unit interval broken at its midpoint into the unit interval. -/
theorem mapsTo_hat_realBrokenSegment :
    MapsTo (fun x : ℝ => 1 - |2 * x - 1|)
      (realBrokenSegment 0 (1 / 2) 1 one_half_pos one_half_lt_one).space
      (realSegment 0 1 zero_lt_one).space := fun x hx => by
  rw [space_realBrokenSegment] at hx
  rw [space_realSegment]
  rcases abs_cases (2 * x - 1) with h | h <;> constructor <;> linarith [hx.1, hx.2, h.1, h.2]

/-- The hat map `x ↦ 1 - |2 * x - 1|` takes the unit interval into itself. -/
theorem mapsTo_hat_realSegment :
    MapsTo (fun x : ℝ => 1 - |2 * x - 1|) (realSegment 0 1 zero_lt_one).space
      (realSegment 0 1 zero_lt_one).space := fun x hx => by
  rw [space_realSegment] at hx ⊢
  rcases abs_cases (2 * x - 1) with h | h <;> constructor <;> linarith [hx.1, hx.2, h.1, h.2]

/-- The map `x ↦ max (x / 2) (3 * x / 2 - 1 / 2)`, which is `x / 2` up to `1/2` and
`3 * x / 2 - 1 / 2` from there on, takes the unit interval into itself. -/
theorem mapsTo_secant_realSegment :
    MapsTo (fun x : ℝ => max (x / 2) (3 * x / 2 - 1 / 2)) (realSegment 0 1 zero_lt_one).space
      (realSegment 0 1 zero_lt_one).space := fun x hx => by
  rw [space_realSegment] at hx ⊢
  exact ⟨le_max_of_le_left (by linarith [hx.1]), max_le (by linarith [hx.2]) (by linarith [hx.2])⟩

/-- The squaring map takes the unit interval into itself. -/
theorem mapsTo_sq_realSegment :
    MapsTo (fun x : ℝ => x ^ 2) (realSegment 0 1 zero_lt_one).space
      (realSegment 0 1 zero_lt_one).space := fun x hx => by
  rw [space_realSegment] at hx ⊢
  exact ⟨sq_nonneg x, pow_le_one₀ hx.1 hx.2⟩

end Geometry.SimplicialComplex
