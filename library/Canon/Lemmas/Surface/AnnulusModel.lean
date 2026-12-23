/-
The annulus `1 ≤ |z| ≤ 2` as an oriented surface with a marked point on each boundary circle.
-/
import Canon.Lemmas.Surface.CircleDomain
import Canon.Lemmas.Surface.Curve
import Canon.Surface.ESurface

/-!
# The annulus as an e-surface

The annulus `1 ≤ |z| ≤ 2` is a circle domain; with the points `-i` and `-2i` marked it is an
e-surface, whose interior is the union of the circles `|z| = r`, `1 < r < 2`.

## Main results

* `Surface.AnnulusModel.eSurface`: the e-surface.
* `Surface.AnnulusModel.isSimpleClosedCurve_circle`: the concentric circles.
-/

open scoped Manifold ContDiff
open Metric Set

noncomputable section

namespace Surface.AnnulusModel

/-- The circles of the annulus. -/
def annulus : CircleDomain 2 where
  centre := ![0, 0]
  radius := ![2, 1]
  side := ![1, -1]
  radius_pos k := by fin_cases k <;> simp
  side_eq k := by fin_cases k <;> simp
  separated k j hkj z hz := by
    fin_cases k <;> fin_cases j <;> (try exact absurd rfl hkj) <;>
      simp at hz ⊢ <;> nlinarith [norm_nonneg z]

/-- The annulus. -/
abbrev Annulus : Type := annulus.carrier

/-- Membership in the annulus. -/
theorem mem_carrier {z : ℂ} : z ∈ annulus.carrier ↔ 1 ≤ ‖z‖ ∧ ‖z‖ ≤ 2 := by
  simp [CircleDomain.carrier, CircleDomain.defining, annulus, Fin.forall_fin_succ, norm_nonneg,
    sq_le_sq₀, and_comm]

/-- Boundary points are those of norm `1` or `2`. -/
theorem mem_boundary {p : Annulus} :
    p ∈ (𝓡∂ 2).boundary Annulus ↔ ‖(p : ℂ)‖ = 1 ∨ ‖(p : ℂ)‖ = 2 := by
  rw [annulus.mem_boundary]
  simp [annulus, Fin.exists_fin_succ, or_comm]

/-- The annulus with the lowest point of each circle marked. -/
def eSurface : ESurface (𝓡∂ 2) Annulus where
  orientation := annulus.orientation
  finrank_eq_two := finrank_euclideanSpace_fin
  t2Space := inferInstance
  compactSpace := annulus.compactSpace (by simp [annulus])
  markedPoints := {p | (p : ℂ) = -Complex.I ∨ (p : ℂ) = -2 * Complex.I}
  markedPoints_subset p hp := by
    rw [mem_boundary]
    rcases hp with h | h <;> simp [h]
  existsUnique_markedPoint p hp := by
    obtain ⟨k, hk⟩ := annulus.mem_boundary.1 hp
    rw [annulus.connectedComponentIn_boundary hk]
    have hs : ∀ (k : Fin 2) (q : Annulus),
        q ∈ (Subtype.val ⁻¹' sphere (annulus.centre k) (annulus.radius k) : Set Annulus) ↔
          ‖(q : ℂ) - annulus.centre k‖ = annulus.radius k := fun _ _ => mem_sphere_iff_norm
    simp only [hs]
    fin_cases k
    · refine ⟨⟨-2 * Complex.I, mem_carrier.2 (by simp)⟩, ⟨Or.inr rfl, by simp [annulus]⟩, ?_⟩
      rintro q ⟨h | h, hq⟩
      · simp [annulus, h] at hq
      · exact Subtype.ext h
    · refine ⟨⟨-Complex.I, mem_carrier.2 (by simp)⟩, ⟨Or.inl rfl, by simp [annulus]⟩, ?_⟩
      rintro q ⟨h | h, hq⟩
      · exact Subtype.ext h
      · simp [annulus, h] at hq

/-- The circle of radius `r` in the annulus. -/
def circle (r : ℝ) : Set Annulus :=
  Subtype.val ⁻¹' sphere 0 r

/-- Membership in a circle. -/
theorem mem_circle {r : ℝ} {p : Annulus} : p ∈ circle r ↔ ‖(p : ℂ)‖ = r := by
  simp [circle]

/-- A circle between the boundary circles is a simple closed curve. -/
theorem isSimpleClosedCurve_circle {r : ℝ} (hr : r ∈ Ioo (1 : ℝ) 2) :
    IsSimpleClosedCurve (circle r) := by
  obtain ⟨γ, hγ, hrange⟩ := isSimpleClosedCurve_sphere (0 : ℂ) (show 0 < r by linarith [hr.1])
  have hmem : ∀ w, γ w ∈ annulus.carrier := fun w => by
    have h : γ w ∈ sphere (0 : ℂ) r := hrange ▸ mem_range_self w
    rw [mem_sphere_zero_iff_norm] at h
    exact mem_carrier.2 ⟨h ▸ hr.1.le, h ▸ hr.2.le⟩
  refine ⟨fun w => ⟨γ w, hmem w⟩, hγ.codRestrict _ hmem, ?_⟩
  ext p
  rw [circle, mem_preimage, ← hrange]
  exact ⟨fun ⟨w, h⟩ => ⟨w, congrArg Subtype.val h⟩, fun ⟨w, h⟩ => ⟨w, Subtype.ext h⟩⟩

end Surface.AnnulusModel
