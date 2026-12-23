/-
Flag surfaces on which every cocycle has a potential.
-/
import Mathlib.Algebra.Group.Basic
import Mathlib.GroupTheory.Perm.Basic

/-!
# Exact flag surfaces

A flag surface is exact when every edge cocycle with values in a group, given by its values at
the corners of the polygons, is the difference of a function of the points: every component is
then simply connected.  For the flags of a covering gluing this says that the surface develops.

This file contains lemmas and auxiliary definitions only.
-/

open Equiv

namespace NormalSurfaces.Haken

/-- Every cocycle on the corners is the difference of a function of the points. -/
def IsExactSurface {Φ : Type*} (r₀ r₁ r₂ : Perm Φ) : Prop :=
  ∀ (H : Type) [Group H] (F : Φ → H), (∀ φ, F (r₁ φ) = F φ) →
    (∀ φ, (F (r₂ φ))⁻¹ * F (r₀ (r₂ φ)) = (F φ)⁻¹ * F (r₀ φ)) →
      ∃ P : Φ → H, (∀ φ, P (r₁ φ) = P φ) ∧ (∀ φ, P (r₂ φ) = P φ) ∧
        ∀ φ, (P φ)⁻¹ * P (r₀ φ) = (F φ)⁻¹ * F (r₀ φ)

end NormalSurfaces.Haken
