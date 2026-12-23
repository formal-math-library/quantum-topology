/-
The ellipsoid into which the plug of a Heegaard diagram is put.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Field

/-!
# The ellipsoid

The Reeb flow of an ellipsoid in `ℂ²` has two closed orbits if the quotient of their lengths is
irrational. We take the lengths `1` and `T`. The other lines fill the product of the plane and the
real line, whose time-`T` translation is a rotation of the plane. The long orbit is the line of `0`,
and the short one lies at infinity.

## Main definitions

* `SeibergWitten.HeegaardPlug.Ellipsoid`: the sphere with this flow and a flat box.
* `SeibergWitten.HeegaardPlug.Ellipsoid.IsBox`: thin boxes about the line of `1 / 2`.
-/

open Complex Filter HeegaardFloer Manifold Metric Set Topology
open SeibergWitten.VortexLine
open scoped ComplexConjugate ContDiff Manifold Matrix Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X]
  [IsManifold (𝓡 3) ∞ X]

/-- A unit field without divergence on `X` with one closed orbit of length one and one of length
`T`; the lines off the first one are those of the points of the plane. In a box about the line of `1
/ 2` the one-form is `dt` plus a primitive of the area. -/
structure Ellipsoid (o : Manifold.Orientation (𝓡 3) X) (T : ℝ) extends ExactField o where
  /-- The point of the line of `q` at the time `t`. -/
  line : ℂ × ℝ → X
  /-- The function `h` of the lines. -/
  height : ℂ → ℝ
  /-- The exponential of the complex time. -/
  winding : X → ℂ
  /-- The tube about the short orbit. -/
  short : LinearTube frame
  /-- The tube about the long orbit. -/
  long : LinearTube frame
  dotProduct_self (x : X) : field x ⬝ᵥ field x = 1
  density_ge (x : X) : 1 / 2 ≤ toExactField.density x
  contMDiff_line : ContMDiff (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ line
  injective_mfderiv (p : ℂ × ℝ) :
    Function.Injective (mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) line p)
  line_eq_iff (p q : ℂ × ℝ) :
    line p = line q ↔ ∃ k : ℤ, q = (exp (-(2 * π * k * T * I)) * p.1, p.2 + k * T)
  isProductAt (p : ℂ × ℝ) : toExactField.IsProductAt height line p
  height_eq_zero (q : ℂ) (hq : ‖q‖ < 1) : height q = 0
  tendsto_height : Tendsto height (cocompact ℂ) atBot
  form_line (z : ℂ) (hz : ‖z‖ < 1 / 4) (t : ℝ) (ht : t ∈ Ioo (-1) 4) (v : ℂ × ℝ) :
    form (line (1 / 2 + z, t))
      (fun _ => mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) line (1 / 2 + z, t) v) =
        v.2 + (conj z * v.1).im / (8 * π)
  contMDiff_winding : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ winding
  winding_line (p : ℂ × ℝ) : winding (line p) = exp (2 * π / T * (height p.1 + p.2 * I))
  mem_range_line (x : X) (hx : winding x ≠ 0) : x ∈ range line
  winding_eq_zero_iff (x : X) : winding x = 0 ↔ ∃ t, x = short (t, 0)
  mfderiv_winding (x : X) (v : Fin 3 → ℝ) :
    (show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) winding x (toExactField.vector (field x ⨯₃ v) x)) =
      I * (show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) winding x (toExactField.vector v x)) +
        2 * π / T * (field x ⬝ᵥ v) * winding x
  long_eq (t : ℝ) : long (t, 0) = line (0, t)
  field_short (p : ℝ × ℂ) (hp : ‖p.2‖ < short.radius) : field (short p) = ![1, 0, 0]
  field_long (p : ℝ × ℂ) (hp : ‖p.2‖ < long.radius) : field (long p) = ![1, 0, 0]
  short_period : short.period = 1
  long_period : long.period = T
  short_shear (t : ℝ) : short.shear t = 0
  long_shear (t : ℝ) : long.shear t = 0
  short_rotation : ∃ k : ℤ, ∀ t, short.rotation t = 2 * π * (1 / T + k)
  long_rotation : ∃ k : ℤ, ∀ t, long.rotation t = 2 * π * (1 + k / T)

/-- The coordinates `β` fill a box about the line of `1 / 2`, for the times between `-1` and `4`.
The lengths in the plane are `s` times those of the coordinates. -/
structure Ellipsoid.IsBox {o : Manifold.Orientation (𝓡 3) X} {T : ℝ} (E : Ellipsoid o T) (s : ℝ)
    (β : OpenPartialHomeomorph (ℂ × ℝ) X) : Prop where
  isSmoothChart : IsSmoothChart 𝓘(ℝ, ℂ × ℝ) (𝓡 3) β
  source_eq : β.source = ball 0 (1 / (4 * s)) ×ˢ Ioo (-1) 4
  apply (p : ℂ × ℝ) (hp : p ∈ β.source) : β p = E.line (1 / 2 + s * p.1, p.2)

end SeibergWitten.HeegaardPlug
