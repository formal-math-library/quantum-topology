/-
Tubes about closed orbits with linear flow in a three-manifold.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Slice.Operator
import Canon.Lemmas.SeibergWitten.LargeField.Setting
import Canon.Lemmas.SeibergWitten.VortexLine.Basic

/-!
# Tubes with linear flow

A tube about a closed orbit of the first field `e 0` of an orthonormal frame is linear if it has
coordinates in which the frame is `∂ₜ + A(t) z`, `1` and `i`, as in `VortexLine.Basic`. Fields on the
product of a line and the plane that are periodic and vanish for large `z` extend to the manifold.

The extended Hessian of the functional of Chern, Simons and Dirac acts on pairs of quaternions, which
we read as the pairs `(x, y)` of `VortexLine.Basic`.

## Main definitions

* `SeibergWitten.VortexLine.LinearTube`: the tubes.
* `SeibergWitten.VortexLine.LinearTube.IsAdapted`: the equations are those of `VortexLine.Basic`.
* `SeibergWitten.VortexLine.LinearTube.extend`: the extension of fields.
* `SeibergWitten.VortexLine.LinearTube.firstField`: fields `(x, 0)` in a tube.
* `SeibergWitten.VortexLine.LinearTube.mode`: the variation of the vortex under translations.
* `SeibergWitten.VortexLine.pairValue`, `SeibergWitten.VortexLine.firstPart`: pairs `(x, y)` as
  pairs of quaternions.
* `SeibergWitten.VortexLine.vortexSection`: the vortex along the orbit.
* `SeibergWitten.VortexLine.operatorFirst`, `SeibergWitten.VortexLine.operatorSecond`: the extended
  Hessian.
-/

open Complex Manifold MonopoleFloer FurtherProofs.MonopoleKnot SeibergWitten.PlaneVortex
open scoped ComplexConjugate ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.VortexLine

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y]

/-- A tube about a closed orbit of `e 0` in which the frame `e` is `∂ₜ + A(t) z`, `1` and `i`, with
`A(t) z = i ν(t) z + μ(t) z̄`. -/
structure LinearTube (e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y) where
  /-- The period of the orbit. -/
  period : ℝ
  /-- The radius of the tube. -/
  radius : ℝ
  /-- The function `ν`. -/
  rotation : ℝ → ℝ
  /-- The function `μ`. -/
  shear : ℝ → ℂ
  /-- The coordinates. -/
  toFun : ℝ × ℂ → Y
  period_pos : 0 < period
  radius_pos : 0 < radius
  contDiff_rotation : ContDiff ℝ ∞ rotation
  contDiff_shear : ContDiff ℝ ∞ shear
  rotation_add : ∀ t, rotation (t + period) = rotation t
  shear_add : ∀ t, shear (t + period) = shear t
  contMDiffOn : ContMDiffOn 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ toFun {p | ‖p.2‖ < radius}
  eq_iff : ∀ p p' : ℝ × ℂ, ‖p.2‖ < radius → ‖p'.2‖ < radius →
    (toFun p = toFun p' ↔ p.2 = p'.2 ∧ ∃ k : ℤ, p'.1 = p.1 + k * period)
  mfderiv_line : ∀ p : ℝ × ℂ, ‖p.2‖ < radius →
    mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) toFun p (1, flow (rotation p.1) (shear p.1) p.2) = e 0 (toFun p)
  mfderiv_one : ∀ p : ℝ × ℂ, ‖p.2‖ < radius →
    mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) toFun p (0, 1) = e 1 (toFun p)
  mfderiv_I : ∀ p : ℝ × ℂ, ‖p.2‖ < radius →
    mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) toFun p (0, I) = e 2 (toFun p)

namespace LinearTube

variable {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} (T : LinearTube e)

instance : CoeFun (LinearTube e) fun _ => ℝ × ℂ → Y := ⟨toFun⟩

/-- The part of the tube at distance less than `d` from the orbit. -/
def image (d : ℝ) : Set Y := T '' {p | ‖p.2‖ < d}

/-- The flow along the orbit has no periodic solution but zero. -/
def IsNondegenerate : Prop :=
  ∀ w : ℝ → ℂ, (∀ t, HasDerivAt w (flow (T.rotation t) (T.shear t) (w t)) t) →
    (∀ t, w (t + T.period) = w t) → w = 0

/-- In the tube the spinors have constant type and the perturbation is the one along `e 0`. -/
structure IsAdapted (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ)
    (u : (y : Y) → TangentSpace (𝓡 3) y) (v b : Y → Fin 3 → ℝ) : Prop where
  direction_eq (p : ℝ × ℂ) (hp : ‖p.2‖ < T.radius) : direction he u (T p) = ![-1, 0, 0]
  field_eq (p : ℝ × ℂ) (hp : ‖p.2‖ < T.radius) : v (T p) = ![1, 0, 0]
  perturbation_eq (p : ℝ × ℂ) (hp : ‖p.2‖ < T.radius) : b (T p) = 0

open Classical in
/-- The function on the manifold with the given values in the tube, and zero outside. -/
def extend {W : Type*} [Zero W] (f : ℝ × ℂ → W) (y : Y) : W :=
  if h : ∃ p : ℝ × ℂ, ‖p.2‖ < T.radius ∧ T p = y then f h.choose else 0

/-- A function equal to one near the orbit that vanishes near the boundary of the tube. -/
def cutoff (z : ℂ) : ℝ := Real.smoothTransition (2 - 3 * ‖z‖ / T.radius)

end LinearTube

/-- A pair `(x, y)` as a pair of quaternions. -/
def pairValue (x y : EuclideanSpace ℂ (Fin 2)) : SpinorPair :=
  WithLp.toLp 2 (⟨(y 0).re, -(y 0).im, -(x 0).re, -(x 0).im⟩,
    ⟨(y 1).re, (y 1).im, (x 1).re, -(x 1).im⟩)

/-- The part `x` of a pair of quaternions. -/
def firstPart (V : SpinorPair) : EuclideanSpace ℂ (Fin 2) :=
  !₂[⟨-V.fst.imJ, -V.fst.imK⟩, ⟨V.snd.imJ, -V.snd.imK⟩]

/-- The pair `(x, 0)` in lengths `ρ⁻¹`, cut off in the tube. -/
def LinearTube.firstField {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} (T : LinearTube e) (ρ : ℝ)
    (x : ℝ → ℂ → EuclideanSpace ℂ (Fin 2)) (p : ℝ × ℂ) : SpinorPair :=
  (ρ * T.cutoff p.2) • pairValue (x p.1 (ρ * p.2)) 0

/-- The variation of the vortex under the translations `s t`, cut off in the tube. -/
def LinearTube.mode {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} (T : LinearTube e) (κ : ℝ)
    (q α : ℂ → ℂ) (ρ : ℝ) (s : ℝ → ℂ) : ℝ × ℂ → SpinorPair :=
  T.firstField ρ fun t => s t • translationMode κ q α

/-- The vortex along the orbit at the point `z`, in lengths `ρ⁻¹`. -/
def vortexSection (κ : ℝ) (q α : ℂ → ℂ) (ρ ν : ℝ) (μ z : ℂ) : SpinorPair :=
  pairValue !₂[ρ * q (ρ * z), ρ * √(2 * κ) * α (ρ * z)]
    !₂[I * ((conj (ρ * q (ρ * z)) * flow ν μ z).re + ν / 2 : ℝ), 0]

/-- The first part of the extended Hessian at the vortex plus `(x, y)`. -/
def operatorFirst (κ : ℝ) (q α : ℂ → ℂ) (ρ : ℝ) (ν : ℝ → ℝ) (μ : ℝ → ℂ)
    (x y x' y' : ℝ → ℂ → EuclideanSpace ℂ (Fin 2)) (t : ℝ) (z : ℂ) : EuclideanSpace ℂ (Fin 2) :=
  I • (deriv (fun s => x' s z) t + transport q (ν t) (μ t) (x' t) z) +
    (ρ : ℂ) • (adjointLinearised κ q α (y' t) z + bracketFirst κ (x t z) (y' t z) +
      bracketFirst κ (x' t z) (y t z))

/-- The second part of the extended Hessian at the vortex plus `(x, y)`. -/
def operatorSecond (κ : ℝ) (q α : ℂ → ℂ) (ρ : ℝ) (ν : ℝ → ℝ) (μ : ℝ → ℂ)
    (x y x' y' : ℝ → ℂ → EuclideanSpace ℂ (Fin 2)) (t : ℝ) (z : ℂ) : EuclideanSpace ℂ (Fin 2) :=
  (ρ : ℂ) • (linearised κ q α (x' t) z +
      (√(2 * κ) : ℂ) • !₂[I * (conj (x t z 1) * x' t z 1 - y t z 1 * conj (y' t z 1)),
        -(I * (x t z 0 * x' t z 1 + x' t z 0 * x t z 1 + conj (y t z 0) * y' t z 1 +
          conj (y' t z 0) * y t z 1))]) -
    I • (deriv (fun s => y' s z) t + cotransport q (ν t) (μ t) (y' t) z)

end SeibergWitten.VortexLine
