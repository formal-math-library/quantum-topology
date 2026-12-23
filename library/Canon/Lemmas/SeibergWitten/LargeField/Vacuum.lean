/-
The solutions of the Seiberg-Witten equations without zeros, to leading order.
-/
import Canon.Lemmas.SeibergWitten.LargeField.Setting

/-!
# Vacua

For a large perturbation along a unit field `v` a solution of the Seiberg-Witten equations is near a
spinor `φ` of length one with `v φ = φ n`, off the zeros of `φ`. The connection is then the one for
which `φ` solves the Dirac equation.

## Main definitions

* `SeibergWitten.LargeField.IsVacuum`: these pairs, on the complement of a set.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold

noncomputable section

namespace SeibergWitten.LargeField

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}

/-- A connection and a unit spinor with `v φ = φ n` that solves the Dirac equation off `S`. -/
structure IsVacuum (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (u : (x : Y) → TangentSpace (𝓡 3) x) (v : Y → Fin 3 → ℝ) (S : Set Y)
    (x : MonopoleFloer.Field Y) : Prop where
  contMDiffOn_form : ContMDiffOn (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ x.1 Sᶜ
  contMDiffOn_spinor : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ x.2 Sᶜ
  norm_eq_one (y : Y) (hy : y ∉ S) : ‖x.2 y‖ = 1
  imQ_mul (y : Y) (hy : y ∉ S) : imQ (v y) * x.2 y = x.2 y * imQ (direction he u y)
  dirac_eq_zero (y : Y) (hy : y ∉ S) :
    dirac he u y (x.1 y) (x.2 y) (fun i => frameDeriv e i x.2 y) = 0

end SeibergWitten.LargeField
