import Canon.Bridge.Proofs.StableHomotopy.SpanSoftComparison
import Canon.Bridge.Proofs.StableHomotopy.StageLineHomotopy
import Canon.Lemmas.FurtherNotions.RotationSymmetry.Proofs.NotBijective

/-!
# The comparison with stable theories for every lift and every Anderson dual

The space of reflection positive theories is defined with the lift of the reflection of the
stabilization, which is the only one, and with a chosen spectrum `Iℤ(1)`. Freed–Hopkins, Remark
8.39, holds for every lift and every spectrum with the universal property of `Iℤ(1)`. In dimension
one it holds exactly when `ρ_1` is onto `O(1)`.

## Main results

* `SymmetryType.Stabilization.ReflectionLift.bijective_restrict_toStableSpan`: Theorem 8.20 on
  classes of maps of spans.
* `Supplements.exists_bijective_comparisonInto_iff`: the comparison with any Anderson dual.
* `Supplements.exists_bijective_isComparisonClass_iff`: the comparison with the chosen one.
-/

open CategoryTheory SymmetryType FurtherNotions.TheorySpaces FurtherNotions.RotationSymmetry
open SequentialSpectrum (HomotopyClasses)

variable {m : ℕ} {H : Type} [Group H] [TopologicalSpace H] {S : SymmetryType (m + 1) H}
  {T : S.Stabilization}

/-- Restriction from the stable span to the span in dimension `n` is bijective on classes into the
span of `Σ^{n+1} J`, for `J` an `Iℤ(1)`. -/
theorem SymmetryType.Stabilization.ReflectionLift.bijective_restrict_toStableSpan
    (L : T.ReflectionLift) (hS : m = 0 → Function.Surjective S.ρ)
    {J : SequentialSpectrum.{0}} (hJ : J.IsAndersonDual 0) :
    Function.Bijective (PositivitySpan.restrict L.stageToStableSpan :
      PositivitySpan.Classes (GSpectrum.borelWeakEquivalences ℤˣ)
        SequentialSpectrum.weakEquivalences L.stableSpan
        (Stabilization.targetSpan (SequentialSpectrum.suspension^[m + 1 + 1] J)) → _) :=
  L.bijective_restrict_toStableSpan_of_homotopies L.lineHomotopy L.lineHomotopy_pathEval_zero
    L.lineHomotopy_pathEval_one L.splitMap_lineHomotopy hS hJ

namespace Supplements

/-- The comparison of the stable classes with the classes of maps of spans is bijective exactly when
`n ≥ 2` or `ρ_n` is onto. -/
theorem bijective_comparisonMap_iff (L : T.ReflectionLift) {J : SequentialSpectrum.{0}}
    (hJ : J.IsAndersonDual 0) :
    Function.Bijective (L.comparisonMap : HomotopyClasses T.madsenTillmann (theoryTarget m J) → _) ↔
      1 ≤ m ∨ Function.Surjective S.ρ := by
  refine ⟨fun h => or_iff_not_imp_left.2 fun hm => ?_, fun hS =>
    (L.bijective_restrict_toStableSpan (fun hm => hS.resolve_left (by omega)) hJ).comp
      (Equiv.bijective _)⟩
  obtain rfl : m = 0 := by omega
  by_contra hS
  exact not_bijective_comparisonMap L (det_eq_one_of_not_surjective hS) hJ h

/-- **The comparison with stable theories for every lift and every Anderson dual.** For every lift of
the reflection and every spectrum `J` with the universal property of `Iℤ(1)`, the map (8.18) into the
space of reflection positive theories with target `Σ^{n+1} J` gives a map from `[MTH, Σ^{n+1} J]` to
its components, which is bijective exactly when `n ≥ 2` or `ρ_n` is onto. -/
theorem exists_bijective_comparisonInto_iff (L : T.ReflectionLift) {J : SequentialSpectrum.{0}}
    (hJ : J.IsAndersonDual 0) :
    ∃ c : HomotopyClasses T.madsenTillmann (theoryTarget m J) → SSet.π₀ (theoriesInto L J),
      (∀ u x, c u = x ↔ IsImageUnder (comparisonInto L J) u x) ∧
        (Function.Bijective c ↔ 1 ≤ m ∨ Function.Surjective S.ρ) :=
  ⟨fun u => (theoryClass _ _).symm (L.comparisonMap u), fun u x => (Equiv.symm_apply_eq _).trans
    (isImageUnder_comparisonInto_iff_comparisonMap_eq L J u x).symm,
    ((Function.Bijective.of_comp_iff' (Equiv.bijective _) _).trans
      (bijective_comparisonMap_iff L hJ))⟩

/-- The map (8.18) classifies the reflection positive theories exactly when `n ≥ 2` or `ρ_n` is
onto. -/
theorem exists_bijective_isComparisonClass_iff (T : S.Stabilization) :
    ∃ c : HomotopyClasses T.madsenTillmann (theoryTarget m andersonDual) →
        SSet.π₀ (reflectionPositiveTheories T),
      (∀ u x, c u = x ↔ Stabilization.ReflectionLift.IsComparisonClass u x) ∧
        (Function.Bijective c ↔ 1 ≤ m ∨ Function.Surjective S.ρ) :=
  exists_bijective_comparisonInto_iff T.reflectionLift isAndersonDual_andersonDual

end Supplements
