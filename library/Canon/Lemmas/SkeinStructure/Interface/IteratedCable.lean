/-
The defining properties of the cabling maps and of the evaluation at the unknot.
-/
import Canon.Homfly.IteratedCable

/-!
# Cabling and evaluation by their defining properties

The cabling map and the predicate of an evaluation at the unknot are read off and built through
the lemmas of this file alone.

## Main results

* `SkeinStructure.cableMap_apply`.
* `SkeinStructure.exists_of_isUnknotEvaluation`, `SkeinStructure.isUnknotEvaluation_of`.
-/

noncomputable section

namespace SkeinStructure

open scoped Manifold ContDiff
open Homfly Homfly.FramedAnnulus Skein

variable {K : Type*} [Field K] {v s : Kˣ}

/-- The cabling map decorates the curve of the slope and glues it to the empty link. -/
theorem cableMap_apply (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) (f : AnnulusAlgebra v s) :
    cableMap v s γ f = boundaryAction v s (TorusAlgebra.decorate _ _ _ γ f) 1 :=
  rfl

/-- An evaluation at the unknot comes from a functional of the skein of space. -/
theorem exists_of_isUnknotEvaluation {ev : AnnulusAlgebra v s →ₗ[K] K}
    (h : IsUnknotEvaluation v s ev) :
    ∃ e : StandardSkein (Manifold.Orientation.euclidean 3) v s →ₗ[K] K,
      e (FramedSkein.mk _ _ _ _ Fin.elim0 (IsBandFamily.of_fin_zero _)) = 1 ∧
        ev = e.comp (FramedSkein.map _ _ _ contMDiff_unknotTube injective_unknotTube
          preserves_unknotTube) :=
  h.2

/-- A functional of the skein of space, `1` on the empty link, gives an evaluation where
`s - s⁻¹` is invertible. -/
theorem isUnknotEvaluation_of (hs : (s : K) ^ 2 ≠ 1)
    (e : StandardSkein (Manifold.Orientation.euclidean 3) v s →ₗ[K] K)
    (he : e (FramedSkein.mk _ _ _ _ Fin.elim0 (IsBandFamily.of_fin_zero _)) = 1) :
    IsUnknotEvaluation v s (e.comp (FramedSkein.map _ _ _ contMDiff_unknotTube
      injective_unknotTube preserves_unknotTube)) :=
  ⟨hs, e, he, rfl⟩

end SkeinStructure

end
