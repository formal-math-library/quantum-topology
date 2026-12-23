/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.PushForward.SurfaceTube
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# The normal spaces of a surface as products

The normal space of the source of a surface and the thickening of its target are products of
matrices, copies of the Lie algebra and Euclidean spaces.

## Main definitions

* `QuantisationTheory.SurfaceCorrespondence.sourceNormalEquiv`: the normal space of the source.
* `QuantisationTheory.SurfaceCorrespondence.targetNormalEquiv`: the thickening of the target.
-/

noncomputable section

open Module KTheory KTheory.ConjugationTwisting

namespace QuantisationTheory.SurfaceCorrespondence

variable {n : Type*} [Fintype n] [DecidableEq n] (G : Subgroup (Matrix.unitaryGroup n ℂ))
  (g p m d : ℕ)

instance : FiniteDimensional ℝ (MatrixConj G) :=
  inferInstanceAs (FiniteDimensional ℝ (Matrix n n ℂ))

instance : FiniteDimensional ℝ (AdjointSpace G) :=
  inferInstanceAs (FiniteDimensional ℝ ↥(adjointSubspace G))

/-- The normal space of the source, as a product. -/
def sourceNormalEquiv : SourceNormal G g p m d ≃ₗ[ℝ]
    (SurfaceSlot g p m → MatrixConj G) × AdjointSpace G ×
      ((Fin g ⊕ Fin g) ⊕ Fin (m + 1) ⊕ Fin m → EuclideanSpace ℝ (Fin d)) where
  toFun v := v
  invFun v := v
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The thickening of the target, as a product. -/
def targetNormalEquiv : TargetNormal G g p m d ≃ₗ[ℝ]
    (SurfaceSlot g p m → MatrixConj G) ×
      (SurfaceSlot g p m → AdjointSpace G) × (SurfaceSlot g p m → EuclideanSpace ℝ (Fin d)) where
  toFun v := v
  invFun v := v
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end QuantisationTheory.SurfaceCorrespondence

end
