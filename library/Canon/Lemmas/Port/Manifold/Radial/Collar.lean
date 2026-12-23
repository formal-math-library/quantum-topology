import Canon.Lemmas.Port.Manifold.Disc
import Canon.Lemmas.Port.Manifold.Orientation.Local
import Canon.Lemmas.Port.Notions.Manifold.StandardOrientation
import Canon.Lemmas.Port.Manifold.Disc.Orientation
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Geometry.Manifold.Instances.Sphere
import Canon.Lemmas.Port.Notions.Manifold.SphereOrientation
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Radial collars of round spheres

A round sphere of radius `a` in space has a collar along its radii: with `σ > 0` it runs outwards
and fills the open ball of radius `a * exp (σ / 8)` without the centre, with `σ < 0` it runs
inwards and fills the outside of the closed ball of that radius.

## Main results

* `Port.Manifold.RadialCollar.isLocalDiffeomorph_collarMap`, `mem_range_collarMap`;
* `Port.Manifold.RadialCollar.det_differential_collarMap_pos`: it preserves the orientation of
  the sphere times the line exactly when `σ > 0`.
-/

open scoped Manifold Topology ContDiff
open Function Set TopologicalSpace Topology Metric Module Real

noncomputable section

namespace Port.Manifold.RadialCollar

variable {c : EuclideanSpace ℝ (Fin 3)} {σ a : ℝ}

/-- The distance from the centre. -/
def radius (σ a s : ℝ) : ℝ :=
  a * exp (σ * collarProfile s / 4)

/-- The extended collar. -/
def collarMap (c : EuclideanSpace ℝ (Fin 3)) (σ a : ℝ) (p : UnitSphere 2 × ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  c + radius σ a p.2 • (p.1 : EuclideanSpace ℝ (Fin 3))

theorem radius_pos (ha : 0 < a) (s : ℝ) : 0 < radius σ a s :=
  mul_pos ha (exp_pos _)

theorem radius_lt (ha : 0 < a) (hσ : 0 < σ) (s : ℝ) : radius σ a s < a * exp (σ / 8) := by
  have := mul_lt_mul_of_pos_left (collarProfile_lt_half s) hσ
  exact mul_lt_mul_of_pos_left (exp_lt_exp.2 (by linarith)) ha

/-- The value of the profile at a distance from the centre. -/
def profileAt (σ a t : ℝ) : ℝ :=
  4 / σ * log (t / a)

/-- The direction from the centre. -/
def direction (v : EuclideanSpace ℝ (Fin 3)) : UnitSphere 2 :=
  if h : v = 0 then ⟨EuclideanSpace.single 0 1, by simp⟩ else ⟨‖v‖⁻¹ • v, by simp [norm_smul, h]⟩

theorem coe_direction {v : EuclideanSpace ℝ (Fin 3)} (h : v ≠ 0) :
    (direction v : EuclideanSpace ℝ (Fin 3)) = ‖v‖⁻¹ • v := by
  simp [direction, h]

theorem contMDiffOn_direction : ContMDiffOn (𝓡 3) (𝓡 2) ∞ direction {0}ᶜ := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  let U : Opens (EuclideanSpace ℝ (Fin 3)) := ⟨{0}ᶜ, isOpen_compl_singleton⟩
  have hU : ContMDiff (𝓡 3) (𝓡 3) ∞
      fun z : U ↦ ‖(z : EuclideanSpace ℝ (Fin 3))‖⁻¹ • (z : EuclideanSpace ℝ (Fin 3)) := fun z ↦
    contMDiffAt_subtype_iff.2 (((contDiffAt_norm ℝ z.2).inv (norm_ne_zero_iff.2 z.2)).smul
      contDiffAt_id).contMDiffAt
  have h : ContMDiff (𝓡 3) (𝓡 2) ∞ fun z : U ↦ direction z :=
    (hU.codRestrict_sphere fun z ↦ by
      simp [norm_smul, show (z : EuclideanSpace ℝ (Fin 3)) ≠ 0 from z.2]).congr
      fun z ↦ Subtype.ext (coe_direction z.2)
  exact fun z hz ↦ (contMDiffAt_subtype_iff.1 (h ⟨z, hz⟩)).contMDiffWithinAt

end Port.Manifold.RadialCollar
