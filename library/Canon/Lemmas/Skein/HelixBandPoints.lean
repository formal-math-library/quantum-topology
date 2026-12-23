/-
The points of the helix band, by equations.
-/
import Canon.Lemmas.Skein.HelixBand

/-!
# The points of the helix band

The helix band `Skein.helix` runs across the thickened strip `([0, 1] × ℝ) × ℝ` and makes one
full turn on the way.  This file describes the set of its points by equations in the coordinates
of the thickened strip, for statements that do not name the band.

## Main statement

* `Skein.image_helix_bandRect`: a point `((x, y), h)` lies on the helix band exactly when
  `y = s sin 2πx` and `h = s cos 2πx` for some `s` in `[-1, 1]`.
-/

open Set

namespace Skein

/-- The points of the helix band, by equations: a point of the thickened strip over `(x, y)` at
the height `h` lies on the band exactly when `y = s sin 2πx` and `h = s cos 2πx` for some `s` in
`[-1, 1]`. -/
theorem image_helix_bandRect :
    helix '' bandRect = {q : (Icc (0 : ℝ) 1 × ℝ) × ℝ | ∃ s ∈ Icc (-1 : ℝ) 1,
      q.1.2 = s * Real.sin (2 * Real.pi * (q.1.1 : ℝ)) ∧
      q.2 = s * Real.cos (2 * Real.pi * (q.1.1 : ℝ))} := by
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    refine ⟨p.2, hp.2, ?_, ?_⟩
    · rw [helix_fst_fst_coe hp]
      rfl
    · rw [helix_fst_fst_coe hp]
      rfl
  · rintro ⟨s, hs, e₁, e₂⟩
    refine ⟨((q.1.1 : ℝ), s), ⟨q.1.1.2, hs⟩, ?_⟩
    refine Prod.ext (Prod.ext ?_ e₁.symm) e₂.symm
    exact projIcc_val zero_le_one q.1.1

end Skein
