/-
Planes that follow the sheets of a curve near an end with many sheets.
-/
import Canon.Lemmas.SeibergWitten.VortexEnd.Tube

/-!
# Planes along the sheets

Near an end with many sheets we need complex lines at all points of the tube that are tangent to the
sheets and change slowly. Their slope is a mean of the slopes of the sheets, with weights that are
large near the sheets. The exact solutions `P exp g` change slowly along these lines.

## Main definitions

* `SeibergWitten.VortexEnd.sheetWeight`, `SeibergWitten.VortexEnd.sheetDistance`: the weights, and a
  smooth function that is comparable with the distance to the sheets.
* `SeibergWitten.VortexEnd.sheetSlope`: the slope of the complex lines.
* `SeibergWitten.VortexEnd.tubePlane`: the complex lines as unit quaternions.
* `SeibergWitten.VortexEnd.IsEndSolution`: the exact solutions.
-/

open Complex InnerProductSpace Laplacian SeibergWitten.VortexLine
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.VortexEnd

variable (ρ : ℝ) {m : ℕ} (a : Fin m → ℂ → ℂ)

/-- The weight of a sheet: it is large near the sheet. -/
def sheetWeight (b z : ℂ) (i : Fin m) : ℝ := (‖z - a i b‖ ^ 2 + (ρ ^ 2)⁻¹)⁻¹

/-- A smooth function that is comparable with the distance to the sheets where this is larger than
`ρ⁻¹`. -/
def sheetDistance (b z : ℂ) : ℝ := (√(∑ i, sheetWeight ρ a b z i))⁻¹

/-- The mean of the slopes of the sheets. -/
def sheetSlope (b z : ℂ) : ℂ :=
  (∑ i, (sheetWeight ρ a b z i : ℂ) * deriv (a i) b) / ∑ i, (sheetWeight ρ a b z i : ℂ)

/-- The unit quaternion `m` with `i h = - h m` for the vectors `h` in the complex line with the
slope `w`. -/
def slopePlane (w : ℂ) : Fin 3 → ℝ :=
  (1 + ‖w‖ ^ 2)⁻¹ • ![‖w‖ ^ 2 - 1, 2 * w.im, -(2 * w.re)]

/-- The complex lines along the sheets, in a tube that turns with the speed `ν`. -/
def tubePlane (ν s : ℝ) (p : ℝ × ℂ) : Fin 3 → ℝ :=
  slopePlane (exp (ν * p.1 * I) * sheetSlope ρ a ⟨s, p.1⟩ (exp (-(ν * p.1 * I)) * p.2))

/-- In the part of radius `d` of a tube the connection with the one-form `A` and the spinor `φ` are
the exact solution `P exp g` from the time `S` on, at the end `ς` of the product. -/
structure IsEndSolution {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} (T : LinearTube e)
    (κ ν ς k S ε d : ℝ) (g : ℂ → ℂ → ℝ) (A φ : ℝ → Y → ℍ[ℝ]) : Prop where
  isNearPotential : IsNearPotential κ ρ T.period (ς * ν * T.period) S ε (sheetPolynomial ρ a) g
  laplacian_eq (b w : ℂ) (hb : S < b.re) : Δ (fun c => g c w) b + ρ ^ 2 * Δ (g b) w =
    κ * ρ ^ 2 * (‖endSection (sheetPolynomial ρ a) g b w‖ ^ 2 - 1)
  eq_tubeForm (s : ℝ) (p : ℝ × ℂ) (hs : S < ς * s) (hp : ‖p.2‖ < d) :
    A s (T p) = tubeForm ν k ρ (fun b => g (ς * b)) s p
  eq_tubeSpinor (s : ℝ) (p : ℝ × ℂ) (hs : S < ς * s) (hp : ‖p.2‖ < d) :
    φ s (T p) = tubeSpinor κ ν k ρ (fun b => sheetPolynomial ρ a (ς * b)) (fun b => g (ς * b)) s p

end SeibergWitten.VortexEnd
