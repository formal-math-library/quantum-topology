import Canon.Other.Proofs.Lemmas.Analysis.TrigInterpolation
import Canon.Other.Proofs.Lemmas.Knot.Reidemeister.Family

/-!
# Perturbing the projection of a moving link

The projection is perturbed by trigonometric polynomials whose coefficients depend on the time
and vanish at the two ends; the heights stay as they are.
-/

noncomputable section

namespace Canon

/-- The data of a map of the plane at a point that the three events depend on: the value, the
first three derivatives in the parameter, the derivative in time and that of the velocity. -/
def planeJet (f : ℝ × ℝ → ℝ × ℝ) (z : ℝ × ℝ) : Fin 6 → ℝ × ℝ :=
  ![f z, partialParam f z, partialParam (partialParam f) z,
    partialParam (partialParam (partialParam f)) z, partialTime f z,
    partialTime (partialParam f) z]

/-- The coefficients of a perturbation of `m` moving plane curves. -/
abbrev PerturbCoefficients (m : ℕ) : Type :=
  (Fin m → TrigIndex → ℝ × ℝ) × (Fin m → TrigIndex → ℝ × ℝ)

/-- The derivative of order `r` in the parameter of a perturbation, which vanishes at the times
`0` and `1`. -/
def perturbDeriv {m : ℕ} (r : ℕ) (p : PerturbCoefficients m) (i : Fin m) (z : ℝ × ℝ) : ℝ × ℝ :=
  (z.1 * (1 - z.1)) • (trigDeriv r p.1 i z.2 + z.1 • trigDeriv r p.2 i z.2)

/-- Moving plane curves with a perturbation added, equal to the given ones at the times `0` and
`1`. -/
def perturbPlane {m : ℕ} (f : Fin m → ℝ × ℝ → ℝ × ℝ) (p : PerturbCoefficients m) (i : Fin m)
    (z : ℝ × ℝ) : ℝ × ℝ :=
  f i z + perturbDeriv 0 p i z

namespace CurveFamily

variable (F : CurveFamily)

/-- The coefficients of a perturbation. -/
abbrev Coefficients : Type := PerturbCoefficients F.numComponents

/-- The perturbed projection of a moving link. -/
abbrev perturbedPlane (p : F.Coefficients) : Fin F.numComponents → ℝ × ℝ → ℝ × ℝ :=
  perturbPlane F.plane p

end CurveFamily

end Canon
