/-
Normal sections with a retraction to their zeros, for a moving unit field.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.Mode

/-!
# Sections with a retraction to their zeros

## Main definition

* `SeibergWitten.VortexSurface.IsCurveSetting`: a moving unit field with a normal section and a
  retraction of a tube to its zeros.
-/

open Manifold SeibergWitten.LargeField Set
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}

/-- The field `u` has no zeros, `v` is a moving unit field with bounded derivatives, and `foot` is a
retraction of a tube to the zeros of the normal section `σ`, with the differential `R`. -/
structure IsCurveSetting (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (u : (y : Y) → TangentSpace (𝓡 3) y) (v : ℝ → Y → Fin 3 → ℝ) (Ω : Set (ℝ × Y))
    (σ P B : ℝ → Y → ℍ[ℝ]) (d : ℝ) (foot : ℝ × Y → ℝ × Y) (R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]) :
    Prop where
  contMDiff_field : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))
  field_ne_zero (x : Y) : u x ≠ 0
  contMDiff : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => v p.1 p.2
  dotProduct_self (t : ℝ) (y : Y) : v t y ⬝ᵥ v t y = 1
  exists_norm_pathDerivs_le (l : List (Fin 4)) : ∃ C, ∀ t y, ‖pathDerivs e v l t y‖ ≤ C
  isNormalSection : IsNormalSection he u v Ω σ P B
  isRetraction : IsRetraction e σ d foot R
  exists_norm_le : ∃ C, ∀ t y, ‖σ t y‖ < d → ∀ h : ℍ[ℝ],
    ‖h‖ ≤ C * (‖R t y h‖ + ‖alphaPart (v t y) (direction he u y) (pathDeriv e σ t y h)‖)

end SeibergWitten.VortexSurface
