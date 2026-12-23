/-
Solutions near elliptic orbits, in flat coordinates.
-/
import Canon.Lemmas.EmbeddedContact.Ends.Strands
import Canon.Lemmas.EmbeddedContact.ThickCurve.VortexSection
import Canon.Lemmas.SeibergWitten.VortexLine.Tube

/-!
# Solutions in flat tubes

In a linear tube that turns with a constant speed the product with the line has flat complex
coordinates. There a solution of the Seiberg-Witten equations with a large perturbation `r` is a
holomorphic section of a holomorphic line bundle, up to errors of size `exp (-c √r)`.

## Main definitions

* `SeibergWitten.VortexLine.LinearTube.flatBox`: these coordinates.
* `SeibergWitten.VortexPosition.IsFlatSection`: these sections.
-/

open Complex EmbeddedContact EmbeddedContact.Ends Manifold Metric
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten

/-- The point of the tube with the given flat coordinates, if the tube turns with the speed `ν`. -/
def VortexLine.LinearTube.flatBox {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} (T : LinearTube e) (ν : ℝ) (c : ℂ × ℂ) : ℝ × Y :=
  (c.1.re, T (c.1.im, exp (ν * c.1.im * I) * c.2))

namespace VortexPosition

/-- Over `D`, on discs of radius `d`, the section `w` of a line bundle with the connection `d + i A`
is holomorphic, and so is the bundle, up to `η`. The curvature is nearly negative. On the outer half
of each disc there are no zeros, and the section turns `m` times. -/
structure IsFlatSection (K r η d : ℝ) (m : ℕ) (D : Set ℂ) (w : ℂ × ℂ → ℂ)
    (A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ) : Prop where
  contDiffOn : ContDiffOn ℝ ∞ w (D ×ˢ ball 0 d)
  contDiffOn_form : ContDiffOn ℝ ∞ A (D ×ˢ ball 0 d)
  norm_le (p : ℂ × ℂ) (hp : p ∈ D ×ˢ ball 0 d) : ‖w p‖ ≤ 2
  norm_sub_le (p : ℂ × ℂ) (hp : p ∈ D ×ˢ ball 0 d) (x : ℂ × ℂ) :
    ‖covariantDeriv A w p (I • x) - I * covariantDeriv A w p x‖ ≤ η * ‖x‖
  abs_curvature_le (p : ℂ × ℂ) (hp : p ∈ D ×ˢ ball 0 d) (x y : ℂ × ℂ) :
    |connectionCurvature A p x y| ≤ K * r * ‖x‖ * ‖y‖
  curvature_le (p : ℂ × ℂ) (hp : p ∈ D ×ˢ ball 0 d) (x : ℂ × ℂ) :
    connectionCurvature A p x (I • x) ≤ K * ‖x‖ ^ 2
  abs_curvature_sub_le (p : ℂ × ℂ) (hp : p ∈ D ×ˢ ball 0 d) (x y : ℂ × ℂ) :
    |connectionCurvature A p (I • x) (I • y) - connectionCurvature A p x y| ≤ η * ‖x‖ * ‖y‖
  le_norm_sq (p : ℂ × ℂ) (hp : p ∈ D ×ˢ ball 0 d) (hd : d / 2 ≤ ‖p.2‖) : 3 / 4 ≤ ‖w p‖ ^ 2
  norm_covariantDeriv_le (p : ℂ × ℂ) (hp : p ∈ D ×ˢ ball 0 d) (hd : d / 2 ≤ ‖p.2‖) (x : ℂ × ℂ) :
    ‖covariantDeriv A w p x‖ ≤ K * ‖x‖
  hasWinding (b : ℂ) (hb : b ∈ D) :
    HasWinding (fun t => w (b, 3 / 4 * d * exp (2 * Real.pi * t * I))) 1 m

end VortexPosition

end SeibergWitten
