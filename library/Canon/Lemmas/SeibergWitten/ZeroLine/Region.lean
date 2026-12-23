/-
Regions of a three-manifold near a line of zeros of the perturbation.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.FlatRegion
import Canon.Lemmas.SeibergWitten.ZeroLine.Static

/-!
# Regions near a line of zeros

Near a line on which the component of the perturbation across the line has a zero, a solution of the
Seiberg-Witten equations on a three-manifold is near the solutions of `ZeroLine.Basic` on the planes
across the line.

## Main definitions

* `SeibergWitten.ZeroLine.baseHessian`: the linearised equations in dimension four.
* `SeibergWitten.ZeroLine.IsNearSlices`: fields near the solutions on the planes.
-/

open Complex Manifold MonopoleFloer FurtherProofs.MonopoleKnot SeibergWitten.VortexLine
open SeibergWitten.PlaneVortex SeibergWitten.VortexSurface
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.ZeroLine

/-- The linearised equations on the product of two planes, at the solution on the second plane with
the potential `g b`. -/
def baseHessian (κ : ℝ) (μ : ℂ) (g : ℂ → ℂ → ℝ) (x y : ℂ → ℂ → EuclideanSpace ℂ (Fin 2))
    (b z : ℂ) : WithLp 2 (EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2)) :=
  WithLp.toLp 2
    (fderiv ℝ (fun b => x b z) b 1 + I • fderiv ℝ (fun b => x b z) b I,
      fderiv ℝ (fun b => y b z) b 1 - I • fderiv ℝ (fun b => y b z) b I) +
    hessian κ μ (g b) (x b) (y b) z

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}

/-- Over the flat region `D` the pair `(A, φ)` is near the solutions on the planes `{t} × ℂ` with
the potentials `g t`, whose constants `c t` change slowly. The distance is at most `ε` times the
part `β` of these solutions. -/
structure IsNearSlices (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ)
    (u : (y : Y) → TangentSpace (𝓡 3) y) (v m n : Fin 3 → ℝ) (w : ℍ[ℝ]) (D : Set (ℝ × ℂ))
    (f : ℝ × ℂ → Y) (κ ε : ℝ) (μ : ℂ) (c : ℝ → ℝ) (g : ℝ → ℂ → ℝ) (A φ : ℝ → Y → ℍ[ℝ]) :
    Prop where
  isFlatRegion : IsFlatRegion e v m D f
  injOn : Set.InjOn f D
  isFlatFrame : IsFlatFrame v n 1 (imQ m) w
  direction_eq (p : ℝ × ℂ) (hp : p ∈ D) : direction he u (f p) = n
  rate_ne_zero : μ ≠ 0
  contDiff : ContDiff ℝ ∞ c
  abs_deriv_le (t : ℝ) : |deriv c t| ≤ ε * ‖μ‖
  isPotential (t : ℝ) : IsPotential κ (c t) μ (g t)
  exists_pair (t : ℝ) (p : ℝ × ℂ) (hp : p ∈ D) : ∃ x y : EuclideanSpace ℂ (Fin 2),
    WithLp.toLp 2 (-(1 / 2 : ℝ) • star (A t (f p)), φ t (f p)) = flatPair v n 1 (imQ m) w x y ∧
      ‖x - !₂[realConnection (g p.1) p.2, √(2 * κ) * profileSection (g p.1) p.2]‖ ≤
        ε * ‖betaSection μ (g p.1) p.2‖ ∧
      ‖y - !₂[0, √(2 * κ) * betaSection μ (g p.1) p.2]‖ ≤ ε * ‖betaSection μ (g p.1) p.2‖

end SeibergWitten.ZeroLine
