/-
The bicollar of the seam of a gluing of two-dimensional bordisms is a band.
-/
import Canon.Lemmas.CGP.GluingExists.Seam
import Canon.Lemmas.Skein.FiniteGeneration.TruncCut

/-!
# The seam of a gluing as a band

In a gluing `X` of two bordisms `W₁ : M → N` and `W₂ : N → P` of dimension two, the out-collar of
`W₁` and the in-collar of `W₂` make up the bicollar `ℝ × N → X` of the seam.  It is a band over
all levels: injective and a local diffeomorphism everywhere.  The truncated cuts of `W₁` and `W₂`
are joined across the seam by cutting this band as a product.

## Main results

* `BordismB.IsGluing.isBand_bicollar`: the bicollar of a gluing is a band over all levels.
-/

open scoped Manifold ContDiff Topology
open Set Function Manifold

noncomputable section

namespace BordismB

variable {M N P : ClosedOrientedManifold 1} {W₁ : BordismB M N} {W₂ : BordismB N P}
  {X : BordismB M P} {j₁ : W₁.carrier → X.carrier} {j₂ : W₂.carrier → X.carrier}

/-- **The seam of a gluing is a band**: the bicollar of a gluing of two-dimensional bordisms is
a band over all levels. -/
theorem IsGluing.isBand_bicollar (h : IsGluing W₁ W₂ X j₁ j₂) :
    Skein.IsBand (𝓡∂ 2) (bicollar W₁ W₂ j₁ j₂) univ where
  isOpen := isOpen_univ
  injOn := h.injective_bicollar.injOn
  isLocalDiffeomorphAt := fun p _ => h.isLocalDiffeomorph_bicollar p

end BordismB
