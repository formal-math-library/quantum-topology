/-
The standard flat annulus as a band around a circle.
-/
import Canon.Lemmas.Skein.Pictures

/-!
# The standard flat annulus as a band around a circle

The standard flat annulus of `ℝ³`, the ring between the circles of radius `1` and `2` in the
plane `z = 0`, is swept out by a band of half-width `1/2` around the circle of radius `3/2`: the
point at the angle `θ` of the circle of radius `3/2 + s/2`, for `s ∈ [-1, 1]`.  This is the
parametrisation by which the Kauffman skein module describes the trivial framed knot.

## Main results

* `Skein.image_ring_eq_standardAnnulus`: the band sweeps out the standard flat annulus.
-/

open Set

namespace Skein

/-- The band of half-width `1/2` around the circle of radius `3/2` about the origin in the plane
`z = 0` of `ℝ³`, swept out by the angle `θ` along the circle and the parameter `s ∈ [-1, 1]`
across the band, is the standard flat annulus. -/
theorem image_ring_eq_standardAnnulus :
    (fun q : ℝ × ℝ => (!₂[(3 / 2 + q.2 / 2) * Real.cos q.1, (3 / 2 + q.2 / 2) * Real.sin q.1, 0] :
        EuclideanSpace ℝ (Fin 3))) '' {q | |q.2| ≤ 1} = standardAnnulus := by
  ext p
  constructor
  · rintro ⟨⟨θ, s⟩, hs, rfl⟩
    have hs' : |s| ≤ 1 := hs
    obtain ⟨h1, h2⟩ := abs_le.1 hs'
    have e : (3 / 2 + s / 2) * Real.cos θ * ((3 / 2 + s / 2) * Real.cos θ) +
        (3 / 2 + s / 2) * Real.sin θ * ((3 / 2 + s / 2) * Real.sin θ) =
        (3 / 2 + s / 2) * (3 / 2 + s / 2) := by
      linear_combination ((3 / 2 + s / 2) * (3 / 2 + s / 2)) * Real.cos_sq_add_sin_sq θ
    refine ⟨by simp, ?_, ?_⟩
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [e]; nlinarith
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [e]; nlinarith
  · intro hp
    rw [standardAnnulus_eq_image] at hp
    obtain ⟨⟨r, θ⟩, ⟨⟨hr1, hr2⟩, -⟩, rfl⟩ := hp
    simp only at hr1 hr2
    refine ⟨(θ, 2 * r - 3), ?_, ?_⟩
    · show |2 * r - 3| ≤ 1
      rw [abs_le]
      constructor <;> linarith
    · have hr : 3 / 2 + (2 * r - 3) / 2 = r := by ring
      simp only [polarParam, hr]

end Skein
