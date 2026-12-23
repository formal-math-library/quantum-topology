/-
Fields near ends with many sheets, in a linear tube about the closed orbit.
-/
import Canon.Lemmas.SeibergWitten.VortexEnd.Basic
import Canon.Lemmas.SeibergWitten.VortexSurface.Basic

/-!
# Ends with many sheets in linear tubes

A linear tube about an elliptic orbit turns with a constant speed `ν`. The product of the line with
the tube has the flat coordinates `b = s + i t` and `w = ρ exp (-i ν t) z`. We read the section
`P exp g` of `VortexEnd.Basic` as a field of the Seiberg-Witten equations there, and pairs of fields
as variations of it. The sections have a phase that turns with a speed `k`, so they are periodic.

## Main definitions

* `SeibergWitten.VortexEnd.flatPoint`: the flat coordinates.
* `SeibergWitten.VortexEnd.tubeForm`, `SeibergWitten.VortexEnd.tubeSpinor`: the field.
* `SeibergWitten.VortexEnd.tubeField`: its variations.
-/

open Complex Polynomial FurtherProofs.MonopoleKnot SeibergWitten.PlaneVortex
open SeibergWitten.VortexLine SeibergWitten.VortexSurface
open scoped Quaternion

noncomputable section

namespace SeibergWitten.VortexEnd

/-- The flat coordinates of a point of the tube, at the time `s`. -/
def flatPoint (ν ρ s : ℝ) (p : ℝ × ℂ) : ℂ × ℂ := (⟨s, p.1⟩, ρ * exp (-(ν * p.1 * I)) * p.2)

/-- The one-form of the connection of `P exp g`, for any `P`. -/
def tubeForm (ν k ρ : ℝ) (g : ℂ → ℂ → ℝ) (s : ℝ) (p : ℝ × ℂ) : ℍ[ℝ] :=
  let c := flatPoint ν ρ s p
  let q := realConnection (fun b => g b c.2) c.1
  let q' := exp (ν * p.1 * I) * realConnection (g c.1) c.2
  ⟨-(2 * q.re), -(2 * (q.im + k) + ν), -(2 * ρ * q'.re), -(2 * ρ * q'.im)⟩

/-- The spinor of `P exp g`. -/
def tubeSpinor (κ ν k ρ : ℝ) (P : ℂ → ℂ[X]) (g : ℂ → ℂ → ℝ) (s : ℝ) (p : ℝ × ℂ) : ℍ[ℝ] :=
  let c := flatPoint ν ρ s p
  (ρ * √(2 * κ)) • orbitSpinor (exp (k * p.1 * I) * endSection P g c.1 c.2)

/-- The variation of the field by the pair `(x, y)`. -/
def tubeField (ν k ρ : ℝ) (x y : ℂ → ℂ → EuclideanSpace ℂ (Fin 2)) (s : ℝ) (p : ℝ × ℂ) :
    SpinorPair :=
  let c := flatPoint ν ρ s p
  pairValue !₂[exp (ν * p.1 * I) * x c.1 c.2 0, exp (k * p.1 * I) * x c.1 c.2 1]
    !₂[y c.1 c.2 0, exp ((k + ν) * p.1 * I) * y c.1 c.2 1]

end SeibergWitten.VortexEnd
