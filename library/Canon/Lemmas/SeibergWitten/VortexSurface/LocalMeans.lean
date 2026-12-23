/-
Square means on a part of the product of the line with a three-manifold.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.Estimates
import Canon.Lemmas.SeibergWitten.VortexSurface.Norms

/-!
# Square means on a part of the product

Solutions of the Seiberg-Witten equations change on lengths that depend on the place. So we estimate
small variations on pieces of different size, by square means on these pieces.

## Main definitions

* `SeibergWitten.VortexSurface.meanOn`: the square mean on a set.
* `SeibergWitten.VortexSurface.HasLocalSquares`: estimates on a piece.

## Main results

* `SeibergWitten.VortexSurface.IsCompactPath.meanOn_le_pathMean`: smaller sets.
* `SeibergWitten.VortexSurface.IsCompactPath.meanOn_le_add`: the inequality of Minkowski.
-/

open Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot Set
open SeibergWitten.LargeField
open scoped ContDiff Manifold Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y]

/-- The square mean of a path on the set `T`. -/
def meanOn (e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y) {F : Type*} [NormedAddCommGroup F]
    (T : Set (ℝ × Y)) (V : ℝ → Y → F) : ℝ :=
  √(∫ p in T, ‖V p.1 p.2‖ ^ 2 ∂(volume.prod (frameVolume e)))

variable {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}

/-- The estimates `HasSmallSquares` near the support of the function `ξ`, where everything but
`(A, φ)` changes on the length `l`. The constants for the norms with exponent four are `B` and `B'`.
-/
def HasLocalSquares (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (u : (y : Y) → TangentSpace (𝓡 3) y) (v m : ℝ → Y → Fin 3 → ℝ) (K B B' l : ℝ)
    (χ ξ Λ : ℝ → Y → ℝ) (A φ : ℝ → Y → ℍ[ℝ]) : Prop :=
  let T := tsupport fun p : ℝ × Y => ξ p.1 p.2
  ∀ (b : ℝ → ℝ) (V : ℝ → Y → SpinorPair) (δ R : ℝ), ContDiff ℝ ∞ b → HasCompactSupport b →
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair) ∞ (fun p : ℝ × Y => V p.1 p.2) → 0 ≤ δ →
    K * δ ≤ 1 → (∀ t y, ‖V t y‖ ≤ δ * Λ t y) →
    meanOn e T (fun t y => b t • V t y) ≤ l * R → meanOn e T (fun t y => deriv b t • V t y) ≤ R →
    meanOn e T (fun t y => b t • (pathHessian he u 1 A φ V t y +
      pathQuadratic (direction he u y) (V t y) (V t y))) ≤ R →
    pathFour e (fun t y => (ξ t y * b t) • V t y) ≤ B * R ∧
    pathFour e (fun t y => (ξ t y * b t) • fastVariation he u v m χ V t y) ≤ B' * R ∧
    ∀ U : ℝ → Y → SpinorPair, IsTestField univ U →
      |∫ p : ℝ × Y, ξ p.1 p.2 ^ 2 * b p.1 *
        ⟪pathQuadratic (direction he u p.2) (V p.1 p.2) (V p.1 p.2), U p.1 p.2⟫
          ∂(volume.prod (frameVolume e))| ≤
        K * δ * R * (meanOn e T U + l * meanOn e T (pathHessian he u (-1) A φ U))

/-! ### Rules for square means -/

variable {E F G : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G]
  {T : Set (ℝ × Y)} {f : ℝ → Y → E} {g : ℝ → Y → F} {h : ℝ → Y → G}

theorem meanOn_nonneg (f : ℝ → Y → E) : 0 ≤ meanOn e T f :=
  Real.sqrt_nonneg _

/-- The square mean of a function that is zero off the set. -/
theorem meanOn_eq_pathMean (hf : ∀ t y, (t, y) ∉ T → f t y = 0) : meanOn e T f = pathMean e f :=
  congrArg Real.sqrt (setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp => by
    rw [hf p.1 p.2 hp, norm_zero, zero_pow two_ne_zero])

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y] in
/-- Continuous functions that are cut off in time have compact support. -/
theorem _root_.HasCompactSupport.isCompactPath_smul [CompactSpace Y] [T2Space Y] [NormedSpace ℝ E]
    {b : ℝ → ℝ} (hb0 : HasCompactSupport b) (hb : Continuous b)
    (hf : Continuous fun p : ℝ × Y => f p.1 p.2) : IsCompactPath fun t y => b t • f t y :=
  ⟨(hb.comp continuous_fst).smul hf, HasCompactSupport.of_support_subset_isCompact
    (hb0.isCompact.prod isCompact_univ) fun _ hp =>
      ⟨subset_tsupport _ (left_ne_zero_of_smul hp), trivial⟩⟩

namespace IsCompactPath

variable [CompactSpace Y] (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)

include he

/-- The square mean on a set is at most that on the whole product. -/
theorem meanOn_le_pathMean (hf : IsCompactPath f) : meanOn e T f ≤ pathMean e f :=
  Real.sqrt_le_sqrt (setIntegral_le_integral ((hf.memLp he 2).integrable_norm_pow two_ne_zero)
    (.of_forall fun _ => sq_nonneg _))

/-- Functions that are bounded by another one. -/
theorem meanOn_le_mul (hg : IsCompactPath g) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ t y, ‖f t y‖ ≤ c * ‖g t y‖) : meanOn e T f ≤ c * meanOn e T g := by
  rw [meanOn, meanOn, ← Real.sqrt_sq hc, ← Real.sqrt_mul (sq_nonneg c), ← integral_const_mul]
  refine Real.sqrt_le_sqrt (integral_mono_of_nonneg (.of_forall fun p => by positivity)
    ((((hg.memLp he 2).restrict T).integrable_norm_pow two_ne_zero).const_mul _)
    (.of_forall fun p => ?_))
  exact (pow_le_pow_left₀ (norm_nonneg _) (h p.1 p.2) 2).trans_eq (mul_pow _ _ _)

/-- The square mean on a set is a norm of a Lebesgue space. -/
theorem meanOn_eq_lpNorm (hf : IsCompactPath f) : meanOn e T f =
    lpNorm (fun p : ℝ × Y => f p.1 p.2) 2 ((volume.prod (frameVolume e)).restrict T) := by
  rw [lpNorm_eq_integral_norm_rpow_toReal two_ne_zero ENNReal.ofNat_ne_top
    ((hf.memLp he 2).restrict T).aestronglyMeasurable, meanOn, Real.sqrt_eq_rpow]
  norm_num

/-- **The inequality of Minkowski** on a set, for functions that are bounded by a sum. -/
theorem meanOn_le_add (hf : IsCompactPath f) (hg : IsCompactPath g) {b c : ℝ} (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hh : ∀ t y, ‖h t y‖ ≤ b * ‖f t y‖ + c * ‖g t y‖) :
    meanOn e T h ≤ b * meanOn e T f + c * meanOn e T g := by
  have h1 : IsCompactPath fun t y => b * ‖f t y‖ :=
    hf.of_eq_zero (continuous_const.mul hf.1.norm) fun t y h => by rw [h, norm_zero, mul_zero]
  have h2 : IsCompactPath fun t y => c * ‖g t y‖ :=
    hg.of_eq_zero (continuous_const.mul hg.1.norm) fun t y h => by rw [h, norm_zero, mul_zero]
  have h3 : meanOn e T h ≤ 1 * meanOn e T fun t y => b * ‖f t y‖ + c * ‖g t y‖ :=
    (h1.add h2).meanOn_le_mul he zero_le_one fun t y => by
      rw [one_mul]
      exact (hh t y).trans (le_abs_self _)
  rw [one_mul, (h1.add h2).meanOn_eq_lpNorm he] at h3
  refine h3.trans ((lpNorm_add_le ((h1.memLp he 2).restrict T) one_le_two).trans ?_)
  rw [← h1.meanOn_eq_lpNorm he, ← h2.meanOn_eq_lpNorm he]
  exact add_le_add
    (hf.meanOn_le_mul he hb fun t y => by rw [norm_mul, norm_norm, Real.norm_of_nonneg hb])
    (hg.meanOn_le_mul he hc fun t y => by rw [norm_mul, norm_norm, Real.norm_of_nonneg hc])

end IsCompactPath

end SeibergWitten.VortexSurface
