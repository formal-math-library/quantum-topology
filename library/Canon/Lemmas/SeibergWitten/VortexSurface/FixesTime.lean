/-
Fields that fix the time of solutions of the Seiberg-Witten equations.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.Norms

/-!
# Fields that fix the time

Translations in the time act on the solutions of the Seiberg-Witten equations on the product of the
line with a closed three-manifold. At a solution of index one they span the kernel of the linearised
equations, so this kernel is controlled by the product with one field. If the index is greater, one
needs more fields.

## Main definition

* `SeibergWitten.VortexSurface.FixesTime`: such fields.

## Main result

* `SeibergWitten.VortexSurface.abs_integral_inner_le_of_clock`: two variations `V` of a spinor `φ`
  with the same integral of `b |φ + V|²`.
-/

open Manifold MeasureTheory FurtherProofs.MonopoleKnot
open scoped ContDiff Manifold Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}

/-- The linearised equations at the connection with the one-form `A` and the spinor `φ` are onto,
and a variation that solves them is bounded by its products with the fields `W i`, up to the factor
`K`. These fields vanish after the time `K` and before `-K`. -/
structure FixesTime (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ)
    (u : (y : Y) → TangentSpace (𝓡 3) y) (K : ℝ) (A φ : ℝ → Y → ℍ[ℝ]) {m : ℕ}
    (W : Fin m → ℝ → Y → SpinorPair) : Prop where
  nonneg : 0 ≤ K
  isTestField (i : Fin m) : IsTestField Set.univ (W i)
  pathMean_pos (i : Fin m) : 0 < pathMean e (W i)
  eq_zero (i : Fin m) (t : ℝ) (y : Y) (ht : K ≤ |t|) : W i t y = 0
  pathMean_le (U : ℝ → Y → SpinorPair) (hU : IsTestField Set.univ U) :
    pathMean e U ≤ K * pathMean e (pathHessian he u (-1) A φ U)
  pathMean_le_of_forall (F : ℝ → Y → SpinorPair) (B : ℝ) (hF : IsTestField Set.univ F) (hB : 0 ≤ B)
    (h : ∀ U : ℝ → Y → SpinorPair, IsTestField Set.univ U →
      |∫ p : ℝ × Y, ⟪F p.1 p.2, pathHessian he u (-1) A φ U p.1 p.2⟫
        ∂(volume.prod (frameVolume e))| ≤ B * pathMean e (pathHessian he u (-1) A φ U)) :
    pathMean e F ≤ K * (B + ‖fun i => (∫ p : ℝ × Y, ⟪W i p.1 p.2, F p.1 p.2⟫
      ∂(volume.prod (frameVolume e))) / pathMean e (W i)‖)

variable [CompactSpace Y]

/-- Products with a function that is zero outside an interval. -/
theorem IsCompactPath.integral_norm_mul_norm_le_of_eq_zero
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ) {E F : Type*}
    [NormedAddCommGroup E] [NormedAddCommGroup F] {f : ℝ → Y → E} {g : ℝ → Y → F} {K : ℝ}
    (hf : IsCompactPath f) (h0 : ∀ t y, K ≤ |t| → f t y = 0)
    (hg : Continuous fun p : ℝ × Y => g p.1 p.2) :
    ∫ p : ℝ × Y, ‖f p.1 p.2‖ * ‖g p.1 p.2‖ ∂(volume.prod (frameVolume e)) ≤ pathMean e f *
      √(∫ p in Set.Icc (-K) K ×ˢ Set.univ, ‖g p.1 p.2‖ ^ 2 ∂(volume.prod (frameVolume e))) := by
  have := isFiniteMeasure_frameVolume he
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) Y
  set S : Set (ℝ × Y) := Set.Icc (-K) K ×ˢ Set.univ with hS
  have h1 : IsFiniteMeasure ((volume.prod (frameVolume e)).restrict S) := by
    rw [hS, ← Measure.prod_restrict, Measure.restrict_univ]
    infer_instance
  have h2 : MemLp (fun p : ℝ × Y => g p.1 p.2) 2 ((volume.prod (frameVolume e)).restrict S) := by
    obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_univ).exists_bound_of_continuousOn
      (s := S) hg.continuousOn
    exact .of_bound hg.aestronglyMeasurable C
      (ae_restrict_of_forall_mem (measurableSet_Icc.prod .univ) hC)
  have h3 := integral_mul_norm_le_Lp_mul_Lq (μ := (volume.prod (frameVolume e)).restrict S)
    Real.HolderConjugate.two_two (f := fun p : ℝ × Y => ‖f p.1 p.2‖)
    (g := fun p : ℝ × Y => ‖g p.1 p.2‖) (by simpa using ((hf.memLp he 2).restrict S).norm)
    (by simpa using h2.norm)
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := S) fun p hp => ?_]
  · have h4 : √(∫ p in S, ‖f p.1 p.2‖ ^ 2 ∂(volume.prod (frameVolume e))) ≤ pathMean e f :=
      Real.sqrt_le_sqrt (setIntegral_le_integral ((hf.memLp he 2).integrable_norm_pow two_ne_zero)
        (.of_forall fun p => by positivity))
    refine le_trans ?_ (mul_le_mul_of_nonneg_right h4 (Real.sqrt_nonneg _))
    simpa [Real.sqrt_eq_rpow] using h3
  · rw [h0 p.1 p.2 (not_lt.1 fun h => hp ⟨abs_le.1 h.le, trivial⟩), norm_zero, zero_mul]

/-- **The time of two variations.** If `V` and `V'` change the integral of `b |φ|²` by the same
amount, then their difference is nearly orthogonal to `b φ`. -/
theorem abs_integral_inner_le_of_clock
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ) {b : ℝ → Y → ℝ}
    {φ : ℝ → Y → ℍ[ℝ]} {V V' : ℝ → Y → SpinorPair} {K c : ℝ} (hb : IsCompactPath b)
    (h0 : ∀ t y, K ≤ |t| → b t y = 0) (hφ : Continuous fun p : ℝ × Y => φ p.1 p.2)
    (hV : Continuous fun p : ℝ × Y => V p.1 p.2) (hV' : Continuous fun p : ℝ × Y => V' p.1 p.2)
    (hc : ∀ t y, ‖V t y‖ ≤ c ∧ ‖V' t y‖ ≤ c)
    (h : ∫ p : ℝ × Y, b p.1 p.2 * ‖φ p.1 p.2 + (V p.1 p.2).snd‖ ^ 2 ∂(volume.prod (frameVolume e)) =
      ∫ p : ℝ × Y, b p.1 p.2 * ‖φ p.1 p.2 + (V' p.1 p.2).snd‖ ^ 2
        ∂(volume.prod (frameVolume e))) :
    |∫ p : ℝ × Y, ⟪(WithLp.toLp 2 (0, b p.1 p.2 • φ p.1 p.2) : SpinorPair),
      V p.1 p.2 - V' p.1 p.2⟫ ∂(volume.prod (frameVolume e))| ≤ c * pathMean e b *
        √(∫ p in Set.Icc (-K) K ×ˢ Set.univ, ‖V p.1 p.2 - V' p.1 p.2‖ ^ 2
          ∂(volume.prod (frameVolume e))) := by
  have := isFiniteMeasure_frameVolume he
  rcases isEmpty_or_nonempty Y with hY | ⟨⟨y₀⟩⟩
  · simp [pathMean, Measure.eq_zero_of_isEmpty (volume.prod (frameVolume e))]
  have hc0 : 0 ≤ c := (norm_nonneg _).trans (hc 0 y₀).1
  have hs {W : ℝ → Y → SpinorPair} (hW : Continuous fun p : ℝ × Y => W p.1 p.2) :
      Continuous fun p : ℝ × Y => (W p.1 p.2).snd :=
    (WithLp.sndL 2 ℝ ℍ[ℝ] ℍ[ℝ]).continuous.comp hW
  have hi {f : ℝ × Y → ℝ} (hf : Continuous f) :
      Integrable (fun p : ℝ × Y => b p.1 p.2 * f p) (volume.prod (frameVolume e)) :=
    (hb.1.mul hf).integrable_of_hasCompactSupport hb.2.mul_right
  have h1 (p : ℝ × Y) : ⟪(WithLp.toLp 2 (0, b p.1 p.2 • φ p.1 p.2) : SpinorPair),
      V p.1 p.2 - V' p.1 p.2⟫ = (1 / 2 : ℝ) * (b p.1 p.2 * ‖φ p.1 p.2 + (V p.1 p.2).snd‖ ^ 2 -
        b p.1 p.2 * ‖φ p.1 p.2 + (V' p.1 p.2).snd‖ ^ 2) - (1 / 2 : ℝ) * (b p.1 p.2 *
          ⟪(V p.1 p.2).snd + (V' p.1 p.2).snd, (V p.1 p.2).snd - (V' p.1 p.2).snd⟫) := by
    rw [WithLp.prod_inner_apply, norm_add_sq_real, norm_add_sq_real, inner_add_left,
      inner_sub_right, inner_sub_right, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      real_inner_comm (V p.1 p.2).snd (V' p.1 p.2).snd]
    change ⟪(0 : ℍ[ℝ]), _⟫ + ⟪b p.1 p.2 • φ p.1 p.2, (V p.1 p.2).snd - (V' p.1 p.2).snd⟫ = _
    rw [inner_zero_left, real_inner_smul_left, inner_sub_right]
    ring
  have h2 (p : ℝ × Y) : |b p.1 p.2 * ⟪(V p.1 p.2).snd + (V' p.1 p.2).snd,
      (V p.1 p.2).snd - (V' p.1 p.2).snd⟫| ≤
        2 * c * (‖b p.1 p.2‖ * ‖V p.1 p.2 - V' p.1 p.2‖) := by
    rw [abs_mul, ← Real.norm_eq_abs (b _ _), mul_left_comm]
    refine mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans (mul_le_mul ?_
      (WithLp.norm_snd_le _ (V p.1 p.2 - V' p.1 p.2)) (norm_nonneg _) ?_)) (norm_nonneg _)
    · refine (norm_add_le _ _).trans ?_
      linarith [WithLp.norm_snd_le _ (V p.1 p.2), WithLp.norm_snd_le _ (V' p.1 p.2), hc p.1 p.2]
    · linarith [norm_nonneg (V p.1 p.2), hc p.1 p.2]
  have hD : Continuous fun p : ℝ × Y => V p.1 p.2 - V' p.1 p.2 := hV.sub hV'
  have h3 := hb.integral_norm_mul_norm_le_of_eq_zero he h0
    (g := fun t y => V t y - V' t y) hD
  have i0 {W : ℝ → Y → SpinorPair} (hW : Continuous fun p : ℝ × Y => W p.1 p.2) :=
    hi (f := fun p => ‖φ p.1 p.2 + (W p.1 p.2).snd‖ ^ 2) ((hφ.add (hs hW)).norm.pow 2)
  have i3 := hi (f := fun p => ⟪(V p.1 p.2).snd + (V' p.1 p.2).snd, (V p.1 p.2).snd -
    (V' p.1 p.2).snd⟫) (((hs hV).add (hs hV')).inner ((hs hV).sub (hs hV')))
  have i4 : Integrable (fun p : ℝ × Y => ‖b p.1 p.2‖ * ‖V p.1 p.2 - V' p.1 p.2‖)
      (volume.prod (frameVolume e)) :=
    (hb.1.norm.mul hD.norm).integrable_of_hasCompactSupport hb.2.norm.mul_right
  have i5 : Integrable (fun p : ℝ × Y => (1 / 2 : ℝ) * (b p.1 p.2 *
      ‖φ p.1 p.2 + (V p.1 p.2).snd‖ ^ 2 - b p.1 p.2 * ‖φ p.1 p.2 + (V' p.1 p.2).snd‖ ^ 2))
      (volume.prod (frameVolume e)) := ((i0 hV).sub (i0 hV')).const_mul _
  simp only [h1]
  rw [integral_sub i5 (i3.const_mul _), integral_const_mul, integral_const_mul,
    integral_sub (i0 hV) (i0 hV'), h, sub_self, mul_zero, zero_sub, abs_neg, abs_mul,
    abs_of_pos one_half_pos]
  have h4 := (abs_integral_le_integral_abs.trans (integral_mono i3.abs (i4.const_mul (2 * c)) h2))
  rw [integral_const_mul] at h4
  have h5 := mul_le_mul_of_nonneg_left h3 hc0
  linarith

end SeibergWitten.VortexSurface
