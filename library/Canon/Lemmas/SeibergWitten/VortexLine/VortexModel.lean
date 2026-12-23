/-
Orbit sets with multiplicities in a spin-c structure, and vortices along them.
-/
import Canon.Lemmas.MonopoleFloer.ConjugateField
import Canon.Lemmas.SeibergWitten.SpinorFlow.VortexSet
import Canon.Lemmas.SeibergWitten.VortexSurface.OrbitSection

/-!
# Vortices along orbit sets

A set of closed orbits with multiplicities belongs to a spin-c structure if it is the set of zeros
of a section of a line bundle.  Then, for a conjugate field, which gives the same structure, there
is a vacuum with the phases of radial vortices along the orbits.  For a large perturbation the
monopoles of bounded energy are near such vortices.

## Main definitions

* `SeibergWitten.VortexLine.IsRadialVortex κ d g`: radial vortices of degree `d`.
* `SeibergWitten.VortexLine.HasVortexNorm T g d δ ρ α`: spinors with the length of such vortices.
* `SeibergWitten.VortexLine.energy he u l W x`: the energy of a connection.
* `SeibergWitten.VortexLine.IsOrbitMultiplicity he u v T E m`: the orbit sets.
* `SeibergWitten.VortexLine.VortexModel he u v T κ g m`: the conjugate field and the vacuum.
-/

open Manifold MeasureTheory MonopoleFloer Set
open SeibergWitten.PlaneVortex SeibergWitten.SpinorFlow SeibergWitten.VortexSurface
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.VortexLine

/-- The function `g` gives the radial vortex of degree `d`. -/
structure IsRadialVortex (κ : ℝ) (d : ℕ) (g : ℂ → ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ g
  eq_of_norm_eq (z w : ℂ) : ‖z‖ = ‖w‖ → g z = g w
  isVortex : IsVortex κ (realConnection g) fun z => z ^ d * Real.exp (g z)

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}

/-- In the tubes the length of `α` is that of radial vortices of the degrees `d`, up to `δ`. -/
def HasVortexNorm {ι : Type*} (T : ι → LinearTube e) (g : ℕ → ℂ → ℝ) (d : ι → ℕ) (δ ρ : ℝ)
    (α : Y → ℍ[ℝ]) : Prop :=
  ∀ i, ∀ p : ℝ × ℂ, ‖p.2‖ < (T i).radius →
    |‖α (T i p)‖ - (ρ * ‖p.2‖) ^ d i * Real.exp (g (d i) (ρ * p.2))| ≤ δ

variable [IsManifold (𝓡 3) ∞ Y] (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  (u : (y : Y) → TangentSpace (𝓡 3) y) (v : Y → Fin 3 → ℝ)

/-- The energy of the connection of `x`: the integral of the one-form `l` over its curvature, less
the curvature `W` of the vacua, divided by `4 π`. -/
def energy [MeasurableSpace Y] [BorelSpace Y] (l W : Y → Fin 3 → ℝ) (x : MonopoleFloer.Field Y) :
    ℝ :=
  (4 * Real.pi)⁻¹ * ∫ y, l y ⬝ᵥ (W y - starCurvature he u x.1 y) ∂frameVolume e

/-- The multiplicities `m` of an orbit set that belongs to the spin-c structure of `u`: simple on
hyperbolic orbits, and of action less than `E`. -/
structure IsOrbitMultiplicity {ι : Type*} [Fintype ι] (T : ι → LinearTube e) (E : ℝ) (m : ι → ℕ) :
    Prop where
  exists_isOrbitSection : ∃ σ, IsOrbitSection he u v T m σ
  le_one (i : ι) : (T i).shear ≠ 0 → m i ≤ 1
  sum_lt : ∑ i, m i * (T i).period < E

/-- A field conjugate to `u` with radial vortices of the degrees `m` and a vacuum with their
phases. -/
structure VortexModel {ι : Type*} (T : ι → LinearTube e) (κ : ℝ) (g : ℕ → ℂ → ℝ) (m : ι → ℕ) where
  /-- The map that conjugates the fields. -/
  turn : Y → ℍ[ℝ]
  /-- The conjugate field. -/
  field : (y : Y) → TangentSpace (𝓡 3) y
  /-- The corrections of the vortices. -/
  correction : ι → ℝ → ℂ → EuclideanSpace ℂ (Fin 2)
  /-- The vacuum. -/
  vacuum : MonopoleFloer.Field Y
  contMDiff_turn : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ turn
  normSq_turn (y : Y) : Quaternion.normSq (turn y) = 1
  contMDiff_field : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun y => (⟨y, field y⟩ : TangentBundle (𝓡 3) Y)
  field_ne_zero (y : Y) : field y ≠ 0
  imQ_direction (y : Y) :
    imQ (direction he field y) = star (turn y) * imQ (direction he u y) * turn y
  isVortexSet : IsVortexSet he field v T κ m (fun i => g (m i)) correction vacuum

end SeibergWitten.VortexLine
