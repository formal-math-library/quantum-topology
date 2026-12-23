import Canon.Lemmas.FurtherNotions.TheorySpaces.SpaceInvariance
import Canon.Lemmas.StableHomotopy.SuspensionToShift

/-!
# Positive definite theories and the suspended spectrum of positive lines

Definition 8.3 of Freed–Hopkins takes the positive definite theories to be the maps from `Σᵏ MTG` to
the suspension `Σ^{n+1} Iℤ(1)_pos` of the spectrum of positive definite super lines.

## Main results

* `Supplements.positiveDefiniteTheories.exists_isWeakEquivalence`: the space of positive definite
  theories is the space of these maps.
-/

open CategoryTheory Opposite HigherCat CobordismProgram FurtherNotions.TheorySpaces StiefelThom

namespace Supplements

/-- The iterated suspension of `A_pos` is that of `A`. -/
theorem nonempty_iterate_suspension_iso (A : SequentialSpectrum.{0}) (n : ℕ) :
    Nonempty (SequentialSpectrum.suspension^[n] (positiveLines A) ≅
      SequentialSpectrum.suspension^[n] A) := by
  induction n with
  | zero => exact ⟨positiveLines.iso A⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact ih.map SequentialSpectrum.suspensionFunctor.mapIso

variable (n : ℕ) {k : ℕ} {G : Type} [Group G] [TopologicalSpace G]
  (ρ : G →ₜ* Matrix.orthogonalGroup (Fin k) ℝ)

/-- **Positive definite theories are the maps from `Σᵏ MTG` to `Σ^{n+1} Iℤ(1)_pos`**, as in
Definition 8.3 of Freed–Hopkins: the two spaces are weakly equivalent. -/
theorem positiveDefiniteTheories.exists_isWeakEquivalence :
    ∃ f : positiveDefiniteTheories n ρ ⟶
      spectrumMaps (SequentialSpectrum.madsenTillmannSuspension ρ)
        (dimensionTarget n (positiveLines andersonDual)), IsWeakEquivalence f := by
  obtain ⟨e⟩ := nonempty_iterate_suspension_iso andersonDual (n + 1)
  let M := SequentialSpectrum.madsenTillmannSuspension ρ
  let u : M ⟶ M.shiftOne.loop := M.loopUnit ≫
    SequentialSpectrum.loopMap (suspensionToShift (MilnorJoin G) true ρ.toMonoidHom)
  have hu : SequentialSpectrum.weakEquivalences u := SequentialSpectrum.weakEquivalences.comp_mem
    _ _ (SequentialSpectrum.weakEquivalences_loopUnit _)
      ((SequentialSpectrum.weakEquivalences_loopMap_iff _).2 (weakEquivalences_suspensionToShift _))
  let v : positiveLines (dimensionTarget n andersonDual) ≅
    dimensionTarget n (positiveLines andersonDual) := positiveLines.iso _ ≪≫ e.symm
  let w := (spectrumMapsFunctor.obj (op M)).mapIso v
  have hw : IsWeakEquivalence w.hom := isWeakEquivalence_of_isIso _
  exact ⟨restriction u _ ≫ w.hom, (isWeakEquivalence_restriction u hu _).comp hw⟩

end Supplements
