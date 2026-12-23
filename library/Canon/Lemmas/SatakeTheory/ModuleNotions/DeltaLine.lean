import Canon.Lemmas.ClassicalLanglands.DModule.PuncturedLineExtension
import Canon.Lemmas.SatakeTheory.ModuleNotions.TranslationSupport

/-!
# Delta functions on the line are not translation invariant

A D-module on the affine line which vanishes off the origin and is invariant under the translations
of a structure of an algebraic monoid on the line is zero. There are such modules other than zero,
so they are not translation invariant.

## Main results

* `SatakeTheory.isZero_of_isInvariantAlong_of_isZeroOn_puncturedLine`
* `SatakeTheory.exists_isZeroOn_puncturedLine_not_isInvariantAlong`
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory ClassicalLanglands DerivedGeometry
open MonoidalCategory CartesianMonoidalCategory MonObj

namespace SatakeTheory

attribute [local instance] sectionsAlgebra smooth_affineLineOver

/-- A translation invariant D-module on the line which vanishes off the origin is zero. -/
theorem isZero_of_isInvariantAlong_of_isZeroOn_puncturedLine {k : Type u} [Field k] [CharZero k]
    [MonObj (affineLineOver k)]
    {M : SheafOfModules.{u} (differentialOperatorSheaf (affineLineOver k))}
    (hM : isQuasicoherentDModule _ M) (h0 : IsZeroOn M (puncturedLine k))
    (h : IsInvariantAlong μ[affineLineOver k] (snd _ _) M) : Limits.IsZero M := by
  have : IsAffine (affineLineOver k).left :=
    isAffine_Spec (CommRingCat.of (MvPolynomial (Fin 1) k))
  have : AlgebraicGeometry.IsIntegral (affineLineOver k).left :=
    inferInstanceAs (AlgebraicGeometry.IsIntegral (Spec (CommRingCat.of (MvPolynomial (Fin 1) k))))
  refine isZero_of_isInvariantAlong_of_isZeroOn hM h (fun hW => ?_) h0
  exact (affineLineCoordinate k).basis.ne_zero 0 (by
    rw [(affineLineCoordinate k).basis_apply, (basicOpen_eq_bot_iff _).1 hW, map_zero])

/-- **A D-module supported at the origin of the line which is not translation invariant**, for any
structure of an algebraic monoid on the line. -/
theorem exists_isZeroOn_puncturedLine_not_isInvariantAlong (k : Type u) [Field k] [CharZero k] :
    ∃ M : SheafOfModules.{u} (differentialOperatorSheaf (affineLineOver k)),
      isQuasicoherentDModule _ M ∧ IsZeroOn M (puncturedLine k) ∧
        ∀ [MonObj (affineLineOver k)],
          ¬ IsInvariantAlong μ[affineLineOver k] (snd _ _) M := by
  obtain ⟨M, g, hM, h0, hg⟩ := exists_ne_zero_map_extendFromOpen k
  exact ⟨M, hM, h0, fun h =>
    hg ((isZero_of_isInvariantAlong_of_isZeroOn_puncturedLine hM h0 h).eq_zero_of_tgt g)⟩

end SatakeTheory

end
