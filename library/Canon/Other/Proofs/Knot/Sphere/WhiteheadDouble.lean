import Canon.Other.Proofs.Knot.Sphere.Satellite

/-!
# Whitehead doubles

The Whitehead pattern runs out and back once around the solid torus and clasps itself. Since
tubes of every framing and of both orientations are allowed, this one pattern gives all twists
and both clasps.
-/

noncomputable section

namespace Canon

/-- The disc coordinate of the Whitehead pattern at parameter `t`, a narrow ellipse-like loop. -/
def whiteheadDisc (t : ℝ) : ClosedDisc :=
  ⟨⟨Real.sin (2 * Real.pi * t) * Real.cos (2 * Real.pi * t) / 4,
      Real.cos (2 * Real.pi * t) / 2⟩, by
    rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_def, Real.sqrt_le_one,
      Complex.normSq_mk]
    have h := Real.sin_sq_add_cos_sq (2 * Real.pi * t)
    nlinarith [sq_nonneg (Real.sin (2 * Real.pi * t)), sq_nonneg (Real.cos (2 * Real.pi * t))]⟩

/-- The Whitehead pattern: the angle swings over `[-4π/3, 4π/3]`, so that the knot doubles the
core with winding number zero and its two turning points clasp.

-/
def whiteheadPattern : Set SolidTorus :=
  Set.range fun t : ℝ =>
    (Circle.exp (4 * Real.pi / 3 * Real.sin (2 * Real.pi * t)), whiteheadDisc t)

/-- `K` is a twisted Whitehead double of the knot `C`, for some number of twists, zero included:
the image of the Whitehead pattern under some tube about `C`, up to ambient isotopy.

-/
def IsTwistedWhiteheadDouble (C K : Set SphereThree) : Prop :=
  ∃ K₀ : Set SphereThree, IsTubeImageOf whiteheadPattern C K₀ ∧ AreAmbientIsotopic K₀ K

end Canon
