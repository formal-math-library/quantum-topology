/-
Deformations of the shifted conormal of a knot for any two-form.
-/
import Canon.Homfly.FramedAnnulus.SkeinCount.KnotLagrangian

/-!
# Deformations of the shifted conormal for any two-form

The Lagrangians of a knot in the resolved conifold come from deformations of its shifted conormal
that follow the forms between `ω₀` and the Kähler form.  Estimates for them do not need that the
form is a Kähler form, and they are also used for forms that are blended together from several.

## Main definition

* `Supplements.IsTorusDeformation`: the deformations for any field of two-forms.

## Main result

* `Supplements.isConormalDeformation_iff`: these are the deformations of `SkeinCount`.
-/

open ConifoldTransition Real SkeinCount
open scoped ContDiff

namespace Supplements

/-- The solid tori `F u`, `0 ≤ u ≤ 1`, in `T^*S³` deform the shifted conormal of the knot `γ` along
the forms `ω₀ + u β`, where `ω₀ + β` is the pullback of the field `η` of two-forms: `F 0` is the
shifted conormal, each `F u` avoids the sphere and is Lagrangian for `ω₀ + u β`, and its difference
from `F 0` decays exponentially with all derivatives. -/
structure IsTorusDeformation
    (η : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ) →
      ((Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) [⋀^Fin 2]→L[ℝ] ℝ)
    (γ : ℝ → EuclideanSpace ℝ (Fin 4)) (δ : ℝ) (C : ℕ → ℝ)
    (F : ℝ → ℝ × ℂ → EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) : Prop where
  rate_pos : 0 < δ
  contDiff : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℂ => F p.1 p.2
  isShiftedConormal : IsShiftedConormal γ (F 0)
  isProperSolidTorus : ∀ u ∈ Set.Icc (0 : ℝ) 1, IsProperSolidTorus (F u)
  mem_cotangentSphere : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ x, F u x ∈ cotangentSphere ∧ (F u x).2 ≠ 0
  isLagrangianImmersion : ∀ u ∈ Set.Icc (0 : ℝ) 1, IsLagrangianImmersion cotangentSphereTangent
    (canonicalForm + u • conifoldDiscrepancy η) (F u)
  norm_le : ∀ k, ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ θ φ s : ℝ, 0 ≤ s →
    ‖iteratedFDeriv ℝ k (fun x : ℝ × ℝ × ℝ =>
        liouvilleFlow (-x.2.2) (F u (x.1, Complex.exp (x.2.2 + x.2.1 * Complex.I)) -
          F 0 (x.1, Complex.exp (x.2.2 + x.2.1 * Complex.I)))) (θ, φ, s)‖ ≤ C k * exp (-δ * s)

variable {η : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ) →
    ((Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) [⋀^Fin 2]→L[ℝ] ℝ}
  {γ : ℝ → EuclideanSpace ℝ (Fin 4)} {δ : ℝ} {C : ℕ → ℝ}
  {F : ℝ → ℝ × ℂ → EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)}

/-- The deformations of the shifted conormal in the sense of the counts of curves are those for any
field of two-forms; that the field is a Kähler form is asked where the Lagrangians of a knot are
formed. -/
theorem isConormalDeformation_iff :
    IsConormalDeformation η γ δ C F ↔ IsTorusDeformation η γ δ C F :=
  ⟨fun h => ⟨h.rate_pos, h.contDiff, h.isShiftedConormal, h.isProperSolidTorus,
    h.mem_cotangentSphere, h.isLagrangianImmersion, h.norm_le⟩,
  fun h => ⟨h.rate_pos, h.contDiff, h.isShiftedConormal, h.isProperSolidTorus,
    h.mem_cotangentSphere, h.isLagrangianImmersion, h.norm_le⟩⟩

/-- Deformations in the sense of the counts of curves are deformations for a two-form. -/
theorem IsTorusDeformation.of_isConormalDeformation (h : IsConormalDeformation η γ δ C F) :
    IsTorusDeformation η γ δ C F :=
  isConormalDeformation_iff.1 h

end Supplements
