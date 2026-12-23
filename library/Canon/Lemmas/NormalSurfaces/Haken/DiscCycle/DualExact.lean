/-
Points and polygons exchanged in an exact surface.
-/
import Canon.Lemmas.Combinatorics.FlagSurface
import Canon.Lemmas.NormalSurfaces.Haken.ExactSurface
import Mathlib.Tactic.Group

/-!
# The dual of an exact surface

Exchanging points and polygons keeps a flag surface exact.  For a cocycle `F` of the dual the
inverse `F⁻¹` is a cocycle of the surface, and a potential of it times `F` is a potential of `F`.
So it makes no difference whether values are given along the sides or across them.

## Main results

* `NormalSurfaces.Haken.IsExactSurface.dual`: the dual of an exact surface is exact.
-/

open Equiv FlagSurface

namespace NormalSurfaces.Haken

variable {Φ : Type} {r₀ r₁ r₂ : Perm Φ}

/-- **The dual of an exact surface is exact.** -/
theorem IsExactSurface.dual (hex : IsExactSurface r₀ r₁ r₂) (h : IsFlagSurface r₀ r₁ r₂) :
    IsExactSurface r₂ r₁ r₀ := by
  intro H _ F hF₁ hF₀
  obtain ⟨P, hP₁, hP₂, hP⟩ := hex H (fun φ => (F φ)⁻¹) (fun φ => by simp only [hF₁]) fun φ => by
    have e := hF₀ φ
    rw [inv_mul_eq_iff_eq_mul] at e
    simp only [inv_inv, h.comm φ, e]
    group
  refine ⟨fun φ => P φ * F φ, fun φ => by simp only [hP₁, hF₁], fun φ => ?_, fun φ => ?_⟩
  · have e := hP φ
    rw [inv_mul_eq_iff_eq_mul, inv_inv] at e
    simp only [e, mul_assoc, inv_mul_cancel, mul_one]
  · simp only [hP₂, mul_inv_rev, mul_assoc, inv_mul_cancel_left]

end NormalSurfaces.Haken
