/-
The BV pushforward over one even coordinate.
-/
import Canon.Lemmas.Supplements.BVBFV.SeriesPushforward.EvenLine
import Canon.FieldTheoryResults.BVBFV.SeriesPushforward

/-!
# A pushforward with a square root of `ħ`

The Gaussian integral over one even coordinate has the factor `√ħ`, so the pushforward over its line
is a series times `√ħ`.

## Main results

* `Supplements.EvenLine.isSeriesPushforward_weight`: the pushforward of `exp ((i/ħ) a t²/2)`.
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Supplements.EvenLine

open BVBFV FieldTheoryResults.BVBFV

variable {n : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] {aPart : Set N} {ρ' : Type} [Fintype ρ'] [IsEmpty ρ'] {deg' : ρ' → ℕ}

/-- **The pushforward over one even coordinate** of `exp ((i/ħ) a t²/2)` is `√(2πħ/|a|)` times a
phase, and the factor `1 + λ (i/ħ) b t²/2` gives `1 - λ b / (2 a)`. -/
theorem isSeriesPushforward_weight {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    IsSeriesPushforward n aPart deg deg' noImage (Submodule.span ℝ (Set.range e)) (weight a b)
      (PowerSeries.C (hbarMonomial (Real.sqrt (2 * Real.pi / |a|) *
          Complex.exp (Complex.I * Real.pi / 4 * (SignType.sign a : ℤ))) 0) •
        (1 + PowerSeries.X * PowerSeries.C (hbarMonomial (-(b / (2 * a)) : ℝ) 0) : StateRing) •
          one) 1 := by
  refine ⟨weight_mem a b, ⟨fun x => isEmptyElim x.2.2, fun v w => by simp [coordinatePairing]⟩, 1,
    lineDegree, e, f, frame, unitMatrix ha, lineFactor b, _, 0, _, isLagrangianFrame n,
    even_frame deg', matrix_spec a, lineFactor_mem b, coeff_lineFactor b, comap_weight a b,
    fun ħ hħ => ?_, isValueAtHbar_factor ha b, rfl⟩
  rw [frameBerezinian_eq_one, Real.sqrt_one, Complex.ofReal_one, mul_one, zpow_zero, mul_one,
    pow_one]
  refine (gaussianIntegral_line ha hħ).trans ?_
  rw [mul_div_right_comm, Real.sqrt_mul (by positivity)]
  push_cast
  ring

end Supplements.EvenLine
