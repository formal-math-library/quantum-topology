/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Homfly.TorusSkein

/-!
# Mapping classes and decoration on classes of links

## Main statements

* `SkeinStructure.mappingClassMap_mk`: a matrix sends a link to its image.
* `SkeinStructure.decorate_mk`: decoration sends a link to its image along the slope.
-/

noncomputable section

namespace SkeinStructure

open scoped Manifold ContDiff
open Matrix Homfly Homfly.TorusAlgebra Homfly.TorusPlacement Skein

variable {R : Type*} [CommRing R] (a z δ : R)

/-- A matrix sends the class of a link to the class of its image. -/
theorem mappingClassMap_mk (γ : SpecialLinearGroup (Fin 2) ℤ) {n : ℕ}
    (b : Fin n → ℝ × ℝ → (Circle × Circle) × ℝ)
    (hb : IsBandFamily (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) b) :
    mappingClassMap a z δ γ (FramedSkein.mk _ a z δ b hb) =
      FramedSkein.mk _ a z δ (fun i p => thickMatrix γ (b i p))
        (hb.comp_of_preserves (contMDiff_thickMatrix γ) (injective_thickMatrix γ)
          (preserves_thickMatrix γ)) :=
  FramedSkein.map_mk a z δ (contMDiff_thickMatrix γ) (injective_thickMatrix γ)
    (preserves_thickMatrix γ) b hb

/-- Decoration sends a link to its image along the slope. -/
theorem decorate_mk (γ : SpecialLinearGroup (Fin 2) ℤ) {n : ℕ}
    (b : Fin n → ℝ × ℝ → (Circle × ℝ) × ℝ)
    (hb : IsBandFamily (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) b) :
    decorate a z δ γ (FramedSkein.mk _ a z δ b hb) =
      FramedSkein.mk _ a z δ (fun i p => slopeEmbedding γ (b i p))
        (hb.comp_of_preserves (contMDiff_slopeEmbedding γ) (injective_slopeEmbedding γ)
          (preserves_slopeEmbedding γ)) :=
  FramedSkein.map_mk a z δ (contMDiff_slopeEmbedding γ) (injective_slopeEmbedding γ)
    (preserves_slopeEmbedding γ) b hb

end SkeinStructure

end
