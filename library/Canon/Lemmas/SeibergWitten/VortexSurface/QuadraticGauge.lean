/-
The quadratic part of the Seiberg-Witten equations in the gauge of a region.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.LocalMeans
import Canon.Lemmas.SeibergWitten.VortexSurface.QuadraticRegion
import Canon.Lemmas.SeibergWitten.VortexSurface.SlowGauge

/-!
# The quadratic part in another gauge

Changes of gauge are isometries that commute with the quadratic part of the Seiberg-Witten
equations. So products with cut-off functions are bounded in the gauge of a region if they are
bounded in another gauge.

## Main results

* `SeibergWitten.VortexSurface.pathQuadratic_turnVariation`,
  `SeibergWitten.VortexSurface.inner_turnVariation`: changes of gauge.
* `SeibergWitten.VortexSurface.norm_pathHessian_smul_turnVariation_sub_le`: the linearised
  equations.
* `SeibergWitten.VortexSurface.pathMean_cutoff_le`,
  `SeibergWitten.VortexSurface.pathMean_pathHessian_cutoff_le`: bounds in the gauge of a region.
* `SeibergWitten.VortexSurface.abs_integral_quadratic_le`: products with the quadratic part.
-/

open Complex Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot
open SeibergWitten.LargeField SeibergWitten.VortexLine
open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace

set_option maxSynthPendingDepth 3

noncomputable section

namespace SeibergWitten.VortexSurface

section Gauge

variable {Y : Type*} [TopologicalSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {θ : ℝ → Y → ℝ} {V W : ℝ → Y → SpinorPair} {t : ℝ} {y : Y}
  (hu0 : ∀ x, u x ≠ 0)

include hu0

/-- The quadratic part of the equations in another gauge. -/
theorem pathQuadratic_turnVariation :
    pathQuadratic (direction he u y) (turnVariation he u θ V t y) (turnVariation he u θ W t y) =
      turnVariation he u θ (fun t y => pathQuadratic (direction he u y) (V t y) (W t y)) t y := by
  have hn := dotProduct_direction_self he u (hu0 y)
  obtain ⟨q, h1, h2, h3⟩ : ∃ q : ℍ[ℝ], imQ (direction he u y) * q = q * imQ (direction he u y) ∧
      q * star q = 1 ∧
      ∀ ψ, spinorSMul (direction he u y) (exp (θ t y * I)) ψ = ψ * q := by
    refine ⟨_, ?_, ?_, fun ψ => rfl⟩
    · rw [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, Quaternion.coe_commutes]
    · have h1 := norm_spinorSMul (direction_sq_add_sq_add_sq he u (hu0 y))
        (norm_exp_ofReal_mul_I (θ t y)) 1
      rw [spinorSMul, one_mul, norm_one] at h1
      rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, h1]
      norm_num
  have h4 (a b : ℍ[ℝ]) : a * q * imQ (direction he u y) * star (b * q) =
      a * imQ (direction he u y) * star b := by
    rw [mul_assoc a, ← h1, star_mul, ← mul_assoc, ← mul_assoc, mul_assoc _ q, h2, mul_one]
  refine (WithLp.ofLp_injective 2) (Prod.ext ?_ ?_)
  · simp only [pathQuadratic, turnVariation, h3]
    exact congrArg _ (congrArg₂ _ (h4 _ _) (h4 _ _))
  · simp only [pathQuadratic, turnVariation, h3]
    change (1 / 2 : ℝ) • (((V t y).fst * ((W t y).snd * q) + (W t y).fst * ((V t y).snd * q)) *
      imQ (direction he u y)) = (1 / 2 : ℝ) • (((V t y).fst * (W t y).snd + (W t y).fst *
        (V t y).snd) * imQ (direction he u y)) * q
    rw [smul_mul_assoc, ← mul_assoc, ← mul_assoc, ← add_mul, mul_assoc _ q, ← h1, mul_assoc _ _ q]

variable (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y)))
  (hθ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => θ p.1 p.2)
  (hV : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair) ∞ fun p : ℝ × Y => V p.1 p.2)

include hu hθ hV

/-- The linearised equations at a nearby field in another gauge, on the product of a variation with
a function. -/
theorem norm_pathHessian_smul_turnVariation_sub_le {s K : ℝ} (hs : s = 1 ∨ s = -1)
    {A φ A' φ' : ℝ → Y → ℍ[ℝ]} {f : ℝ → Y → ℝ}
    (hf : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => f p.1 p.2)
    (hA : ‖A t y - 2 * pathGradient e θ t y - A' t y‖ ≤ K)
    (hφ : ‖spinorSMul (direction he u y) (exp (θ t y * I)) (φ t y) - φ' t y‖ ≤ K) :
    ‖pathHessian he u s A' φ' (fun t y => f t y • turnVariation he u θ V t y) t y -
      f t y • turnVariation he u θ (pathHessian he u s A φ V) t y‖ ≤
        ‖pathGradient e f t y‖ * ‖V t y‖ + 2 * K * ‖f t y • V t y‖ := by
  have h1 := contMDiff_turnVariation (he := he) hu0 hu hθ hV
  have h2 := pathHessian_smul (he := he) (u := u) (s := s) (A := A') (φ := φ')
    (hf.mdifferentiableAt (x := (t, y)) (by simp)) (h1.mdifferentiableAt (x := (t, y)) (by simp))
  have h3 : pathHessian he u s (fun t y => A t y - 2 * pathGradient e θ t y)
      (fun t y => spinorSMul (direction he u y) (exp (θ t y * I)) (φ t y))
      (turnVariation he u θ V) t y = turnVariation he u θ (pathHessian he u s A φ V) t y :=
    pathHessian_gauge hu hu0 (hθ.mdifferentiable (by simp) _) (hV.mdifferentiable (by simp) _)
  have h4 := pathHessian_eq_add (he := he) (u := u) (V := turnVariation he u θ V) (s := s) (t := t)
    (y := y) (fun t y => A t y - 2 * pathGradient e θ t y)
    (fun t y => spinorSMul (direction he u y) (exp (θ t y * I)) (φ t y)) A' φ'
  rw [h3] at h4
  rw [h2, h4, smul_add, add_assoc, add_sub_cancel_left]
  have h5 := norm_fieldTerm_le hs (dotProduct_direction_self he u (hu0 y))
    (A' t y - (A t y - 2 * pathGradient e θ t y))
    (φ' t y - spinorSMul (direction he u y) (exp (θ t y * I)) (φ t y)) (turnVariation he u θ V t y)
  rw [norm_turnVariation hu0, norm_sub_rev, norm_sub_rev (A' t y)] at h5
  refine (norm_add_le _ _).trans ((add_comm _ _).trans_le (add_le_add ?_ ?_))
  · rw [norm_pathSymbol hs, norm_turnVariation hu0]
  · rw [norm_smul, norm_smul, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (h5.trans (mul_le_mul_of_nonneg_right (by linarith)
      (norm_nonneg _))) (norm_nonneg _)

omit [IsManifold (𝓡 3) ∞ Y] hu hθ hu0 hV in
/-- The derivatives of the product of a function with a function of the time. -/
theorem abs_pathDeriv_mul_time_le {χ : ℝ → Y → ℝ} {b : ℝ → ℝ}
    (hχ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => χ p.1 p.2)
    (hb : Differentiable ℝ b) (k : Fin 4) :
    |pathDeriv e (fun t y => χ t y * b t) t y (unit k)| ≤
      |pathDeriv e χ t y (unit k)| * |b t| + |χ t y| * |deriv b t| := by
  have h1 := pathDeriv_bilin (e := e) (ContinuousLinearMap.mul ℝ ℝ) (g := fun t _ => b t)
    (hχ.mdifferentiableAt (x := (t, y)) (by simp))
    ((hb t).mdifferentiableAt.comp (t, y) mdifferentiableAt_fst) (unit k)
  have h2 : |pathDeriv e (fun t _ => b t) t y (unit k)| ≤ |deriv b t| := by
    have h3 (i : Fin 3) : frameDeriv e i (fun _ : Y => b t) y = 0 := frameDeriv_fun_const e i _ _
    fin_cases k <;> simp [pathDeriv, unit, h3]
  refine (congrArg abs h1).trans_le ((abs_add_le _ _).trans ?_)
  simp only [ContinuousLinearMap.mul_apply', abs_mul]
  gcongr

end Gauge

variable {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)

include hu hu0

/-- A variation that is cut off in space and time, in the gauge of a region. -/
theorem pathMean_cutoff_le {K R : ℝ} {Ω : Set (ℝ × Y)} {A φ A' φ' : ℝ → Y → ℍ[ℝ]}
    {χ θ f : ℝ → Y → ℝ} {b : ℝ → ℝ} {V V' : ℝ → Y → SpinorPair} (hK : 1 ≤ K)
    (hA : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => A p.1 p.2)
    (hφ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => φ p.1 p.2)
    (hA' : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => A' p.1 p.2)
    (hφ' : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => φ' p.1 p.2)
    (hχ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => χ p.1 p.2)
    (hχ1 : ∀ t y, |χ t y| ≤ 1) (hχK : ∀ t y j, |pathDeriv e χ t y (unit j)| ≤ K)
    (hχΩ : tsupport (fun p : ℝ × Y => χ p.1 p.2) ⊆ Ω)
    (hθ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => θ p.1 p.2)
    (hb : ContDiff ℝ ∞ b) (hb0 : HasCompactSupport b)
    (hV : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair) ∞ fun p : ℝ × Y => V p.1 p.2)
    (hΩ : ∀ t y, (t, y) ∈ Ω → ‖A t y - 2 * pathGradient e θ t y - A' t y‖ ≤ K ∧
      ‖spinorSMul (direction he u y) (exp (θ t y * I)) (φ t y) - φ' t y‖ ≤ K)
    (hf : f = fun t y => χ t y * b t) (hV' : V' = turnVariation he u θ V)
    (h1 : K * meanOn e (tsupport fun p : ℝ × Y => χ p.1 p.2) (fun t y => b t • V t y) ≤ R)
    (h2 : meanOn e (tsupport fun p : ℝ × Y => χ p.1 p.2) (fun t y => deriv b t • V t y) ≤ R)
    (h3 : meanOn e (tsupport fun p : ℝ × Y => χ p.1 p.2) (fun t y => b t •
      (pathHessian he u 1 A φ V t y + pathQuadratic (direction he u y) (V t y) (V t y))) ≤ R) :
    IsTestField Ω f ∧ pathMean e (fun t y => f t y • V' t y) ≤ 11 * R ∧
      (∀ i, pathMean e (fun t y => pathDeriv e f t y (unit i) • V' t y) ≤ 11 * R) ∧
      pathMean e (fun t y => pathHessian he u 1 A' φ' (fun t y => f t y • V' t y) t y +
        f t y • pathQuadratic (direction he u y) (V' t y) (V' t y)) ≤ 11 * R := by
  have hR : 0 ≤ R := (meanOn_nonneg _).trans h2
  have hfs : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => f p.1 p.2 := by
    rw [hf]
    exact hχ.mul (hb.contMDiff.comp contMDiff_fst)
  have hfT : IsTestField (tsupport fun p : ℝ × Y => χ p.1 p.2) f := by
    refine ⟨hfs, HasCompactSupport.of_support_subset_isCompact
      (hb0.isCompact.prod isCompact_univ) fun p hp => ?_, closure_mono fun p hp => ?_⟩ <;>
      rw [Function.mem_support, hf] at hp
    · exact ⟨subset_tsupport _ (right_ne_zero_of_mul hp), trivial⟩
    · exact left_ne_zero_of_mul hp
  have hfΩ : IsTestField Ω f := ⟨hfs, hfT.2.1, hfT.2.2.trans hχΩ⟩
  have hc1 := hb0.isCompactPath_smul hb.continuous hV.continuous
  have hc2 := hb0.deriv.isCompactPath_smul (hb.continuous_deriv (by simp)) hV.continuous
  have hfd (t : ℝ) (y : Y) (i : Fin 4) :
      |pathDeriv e f t y (unit i)| ≤ K * |b t| + |deriv b t| := by
    have k1 := abs_pathDeriv_mul_time_le (e := e) (t := t) (y := y) hχ
      (hb.differentiable (by simp)) i
    rw [hf]
    refine k1.trans (add_le_add (mul_le_mul_of_nonneg_right (hχK t y i) (abs_nonneg _)) ?_)
    exact mul_le_of_le_one_left (abs_nonneg _) (hχ1 t y)
  have hf1 (t : ℝ) (y : Y) : |f t y| ≤ |b t| := by
    rw [hf, abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (hχ1 t y)
  refine ⟨hfΩ, ?_, fun i => ?_, ?_⟩
  · rw [← meanOn_eq_pathMean fun t y hp => by rw [hfT.apply_eq_zero hp, zero_smul]]
    refine ((hc1.meanOn_le_mul he zero_le_one fun t y => ?_).trans_eq (one_mul _)).trans
      ((le_mul_of_one_le_left (meanOn_nonneg _) hK).trans (h1.trans (by linarith)))
    rw [one_mul, norm_smul, norm_smul, hV', norm_turnVariation hu0]
    exact mul_le_mul_of_nonneg_right (hf1 t y) (norm_nonneg _)
  · rw [← meanOn_eq_pathMean fun t y hp => by
      rw [(hfT.pathDeriv he (unit i)).apply_eq_zero hp, zero_smul]]
    have k1 := hc1.meanOn_le_add he hc2 (T := tsupport fun p : ℝ × Y => χ p.1 p.2)
      (by linarith : 0 ≤ K) zero_le_one (h := fun t y => pathDeriv e f t y (unit i) • V' t y)
      fun t y => by
        rw [norm_smul, norm_smul, norm_smul, hV', norm_turnVariation hu0, one_mul, ← mul_assoc,
          ← add_mul]
        exact mul_le_mul_of_nonneg_right (hfd t y i) (norm_nonneg _)
    linarith
  · have hn := contMDiff_direction he u hu hu0
    obtain ⟨G, hG⟩ : ∃ G : ℝ → Y → SpinorPair, G = fun t y => pathHessian he u 1 A φ V t y +
      pathQuadratic (direction he u y) (V t y) (V t y) := ⟨_, rfl⟩
    have hGs : Continuous fun p : ℝ × Y => G p.1 p.2 := by
      rw [hG]
      exact ((contMDiff_pathHessian (he := he) hu hu0 hA hφ hV 1).continuous).add
        ((((contMDiff_quadraticBilin hn).comp contMDiff_snd).clm_apply hV).clm_apply hV).continuous
    have h3' : meanOn e (tsupport fun p : ℝ × Y => χ p.1 p.2) (fun t y => b t • G t y) ≤ R := by
      rwa [hG]
    have hc3 := hb0.isCompactPath_smul hb.continuous hGs
    have hVs := contMDiff_turnVariation (he := he) hu0 hu hθ hV
    rw [← hV'] at hVs
    have hMT : IsTestField (tsupport fun p : ℝ × Y => χ p.1 p.2) fun t y => f t y • V' t y :=
      hfT.bilin (ContinuousLinearMap.lsmul ℝ ℝ) hVs
    have hMt : IsTestField Ω fun t y => f t y • V' t y :=
      ⟨hMT.1, hMT.2.1, hMT.2.2.trans hχΩ⟩
    rw [← meanOn_eq_pathMean fun t y hp => by
      rw [(hMT.pathHessian (he := he) hu hu0 hA' hφ' 1).apply_eq_zero hp, hfT.apply_eq_zero hp,
        zero_smul, add_zero]]
    have k0 (t : ℝ) (y : Y) : ‖pathHessian he u 1 A' φ' (fun t y => f t y • V' t y) t y +
        f t y • pathQuadratic (direction he u y) (V' t y) (V' t y)‖ ≤
          6 * K * ‖b t • V t y‖ + (4 * ‖deriv b t • V t y‖ + ‖b t • G t y‖) := by
      by_cases hp : (t, y) ∈ Ω
      · have l1 := norm_pathHessian_smul_turnVariation_sub_le (he := he) hu0 hu hθ hV (.inl rfl)
          hfs (hΩ t y hp).1 (hΩ t y hp).2
        have l2 : turnVariation he u θ G t y = turnVariation he u θ (pathHessian he u 1 A φ V) t y +
            pathQuadratic (direction he u y) (V' t y) (V' t y) := by
          rw [hV', pathQuadratic_turnVariation hu0, hG]
          exact turnVariation_add
        have l3 : ‖pathGradient e f t y‖ ≤ 4 * (K * |b t| + |deriv b t|) := by
          refine (norm_sum_le_of_le _ fun i _ => ?_).trans_eq (by simp [mul_add] :
            ∑ _ : Fin 4, (K * |b t| + |deriv b t|) = 4 * (K * |b t| + |deriv b t|))
          rw [norm_smul, norm_unit, mul_one]
          exact hfd t y i
        have l4 : ‖f t y • turnVariation he u θ G t y‖ ≤ ‖b t • G t y‖ := by
          rw [norm_smul, norm_smul, norm_turnVariation hu0]
          exact mul_le_mul_of_nonneg_right (hf1 t y) (norm_nonneg _)
        have l5 : ‖f t y • V t y‖ ≤ ‖b t • V t y‖ := by
          rw [norm_smul, norm_smul]
          exact mul_le_mul_of_nonneg_right (hf1 t y) (norm_nonneg _)
        have l6 : pathHessian he u 1 A' φ' (fun t y => f t y • V' t y) t y +
            f t y • pathQuadratic (direction he u y) (V' t y) (V' t y) =
              (pathHessian he u 1 A' φ' (fun t y => f t y • V' t y) t y -
                f t y • turnVariation he u θ (pathHessian he u 1 A φ V) t y) +
                  f t y • turnVariation he u θ G t y := by
          rw [l2, smul_add]
          abel
        rw [l6]
        refine (norm_add_le _ _).trans ((add_le_add (hV' ▸ l1) l4).trans ?_)
        have l7 := mul_le_mul_of_nonneg_right l3 (norm_nonneg (V t y))
        have l8 := mul_le_mul_of_nonneg_left l5 (by linarith : 0 ≤ 2 * K)
        have l9 : ‖b t • V t y‖ = |b t| * ‖V t y‖ := by rw [norm_smul, Real.norm_eq_abs]
        have l10 : ‖deriv b t • V t y‖ = |deriv b t| * ‖V t y‖ := by
          rw [norm_smul, Real.norm_eq_abs]
        rw [l9] at l8 ⊢
        rw [l10]
        linarith
      · rw [(hMt.pathHessian (he := he) hu hu0 hA' hφ' 1).apply_eq_zero hp, hfΩ.apply_eq_zero hp,
          zero_smul, add_zero, norm_zero]
        positivity
    have k1 : IsCompactPath fun t y => 4 * ‖deriv b t • V t y‖ + ‖b t • G t y‖ :=
      (hc2.of_eq_zero (continuous_const.mul hc2.1.norm) fun t y h => by
        rw [h, norm_zero, mul_zero]).add (hc3.of_eq_zero hc3.1.norm fun t y h => by
          rw [h, norm_zero])
    have k2 := hc2.meanOn_le_add he hc3 (T := tsupport fun p : ℝ × Y => χ p.1 p.2) zero_le_four
      zero_le_one (h := fun t y => 4 * ‖deriv b t • V t y‖ + ‖b t • G t y‖) fun t y => by
        rw [Real.norm_of_nonneg (by positivity), one_mul]
    have k3 := hc1.meanOn_le_add he k1 (T := tsupport fun p : ℝ × Y => χ p.1 p.2)
      (by linarith : 0 ≤ 6 * K) zero_le_one (h := fun t y =>
        pathHessian he u 1 A' φ' (fun t y => f t y • V' t y) t y +
          f t y • pathQuadratic (direction he u y) (V' t y) (V' t y)) fun t y => by
        rw [Real.norm_of_nonneg (by positivity), one_mul]
        exact k0 t y
    linarith

omit hu [CompactSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y] in
/-- Changes of gauge are isometries. -/
theorem inner_turnVariation {θ : ℝ → Y → ℝ} {V W : ℝ → Y → SpinorPair} {t : ℝ} {y : Y} :
    ⟪turnVariation he u θ V t y, turnVariation he u θ W t y⟫ = ⟪V t y, W t y⟫ := by
  rw [real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two,
    ← turnVariation_add, norm_turnVariation hu0, norm_turnVariation hu0, norm_turnVariation hu0,
    ← real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two]

omit hu [CompactSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y] in
/-- The product of the quadratic part and a variation, split into slow and fast values. -/
private theorem inner_quadratic_eq {χ : ℝ} {b : ℝ} {v m : Fin 3 → ℝ} {θ : ℝ → Y → ℝ}
    {V U : ℝ → Y → SpinorPair} {t : ℝ} {y : Y} {Q Z : SpinorPair}
    (hQ : Q = (χ * b) • pathQuadratic (direction he u y) (turnVariation he u θ V t y)
      (turnVariation he u θ V t y)) (hZ : Z = χ • turnVariation he u θ U t y) :
    χ ^ 2 * (b * ⟪pathQuadratic (direction he u y) (V t y) (V t y), U t y⟫) =
      ⟪slowValue v m (direction he u y) Q, Z⟫ +
        ⟪Q, Z - slowValue v m (direction he u y) Z⟫ := by
  rw [inner_slowValue, inner_sub_right, add_sub_cancel, hQ, hZ, pathQuadratic_turnVariation hu0,
    real_inner_smul_left, real_inner_smul_right, inner_turnVariation hu0]
  ring

omit [T2Space Y] in
/-- A test field in the gauge of a region. -/
theorem pathMean_pathHessian_cutoff_le {K : ℝ} {Ω : Set (ℝ × Y)} {A φ A' φ' : ℝ → Y → ℍ[ℝ]}
    {χ θ : ℝ → Y → ℝ} {U Z : ℝ → Y → SpinorPair} (hK : 1 ≤ K)
    (hA : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => A p.1 p.2)
    (hφ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => φ p.1 p.2)
    (hA' : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => A' p.1 p.2)
    (hφ' : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => φ' p.1 p.2)
    (hχ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => χ p.1 p.2)
    (hχ1 : ∀ t y, |χ t y| ≤ 1) (hχK : ∀ t y j, |pathDeriv e χ t y (unit j)| ≤ K)
    (hχΩ : tsupport (fun p : ℝ × Y => χ p.1 p.2) ⊆ Ω)
    (hθ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => θ p.1 p.2)
    (hΩ : ∀ t y, (t, y) ∈ Ω → ‖A t y - 2 * pathGradient e θ t y - A' t y‖ ≤ K ∧
      ‖spinorSMul (direction he u y) (exp (θ t y * I)) (φ t y) - φ' t y‖ ≤ K)
    (hU : IsTestField Set.univ U) (hZ : Z = fun t y => χ t y • turnVariation he u θ U t y) :
    let T := tsupport fun p : ℝ × Y => χ p.1 p.2
    IsTestField Ω Z ∧ pathMean e Z ≤ meanOn e T U ∧ pathMean e (pathHessian he u (-1) A' φ' Z) ≤
      meanOn e T (pathHessian he u (-1) A φ U) + 6 * K * meanOn e T U := by
  intro T
  have hU' := hU.turnVariation (he := he) (θ := θ) hu0 hu hθ
  have hZT : IsTestField T Z := by
    obtain ⟨h1, h2, -⟩ := hU'.bilin (ContinuousLinearMap.lsmul ℝ ℝ).flip hχ
    refine ⟨hZ ▸ h1, hZ ▸ h2, closure_mono fun p hp => ?_⟩
    rw [Function.mem_support, hZ] at hp
    exact left_ne_zero_of_smul hp
  have hZt : IsTestField Ω Z := ⟨hZT.1, hZT.2.1, hZT.2.2.trans hχΩ⟩
  have hZn (t : ℝ) (y : Y) : ‖Z t y‖ ≤ 1 * ‖U t y‖ := by
    rw [hZ, norm_smul, norm_turnVariation hu0]
    exact mul_le_mul_of_nonneg_right (hχ1 t y) (norm_nonneg _)
  rw [← meanOn_eq_pathMean fun t y hp => hZT.apply_eq_zero hp, ← meanOn_eq_pathMean fun t y hp =>
    (hZT.pathHessian (he := he) hu hu0 hA' hφ' (-1)).apply_eq_zero hp]
  refine ⟨hZt, (hU.isCompactPath.meanOn_le_mul he zero_le_one hZn).trans_eq (one_mul _), ?_⟩
  have h1 := (hU.pathHessian (he := he) hu hu0 hA hφ (-1)).isCompactPath.meanOn_le_add he
    hU.isCompactPath zero_le_one (by positivity : 0 ≤ 6 * K) (T := T)
    (h := pathHessian he u (-1) A' φ' Z) fun t y => ?_
  · rwa [one_mul] at h1
  by_cases hp : (t, y) ∈ Ω
  · have h1 := norm_pathHessian_smul_turnVariation_sub_le (he := he) hu0 hu hθ hU.1 (.inr rfl) hχ
      (hΩ t y hp).1 (hΩ t y hp).2
    have h2 : ‖pathGradient e χ t y‖ ≤ 4 * K := by
      refine (norm_sum_le_of_le _ fun i _ => ?_).trans_eq (by simp : ∑ _ : Fin 4, K = 4 * K)
      rw [norm_smul, norm_unit, mul_one]
      exact hχK t y i
    have h3 := norm_le_norm_add_norm_sub' (pathHessian he u (-1) A' φ' Z t y)
      (χ t y • turnVariation he u θ (pathHessian he u (-1) A φ U) t y)
    rw [hZ] at h3 ⊢
    refine h3.trans (add_le_add ?_ (h1.trans ?_))
    · rw [norm_smul, norm_turnVariation hu0, one_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hχ1 t y)
    · have h4 := mul_le_mul_of_nonneg_right h2 (norm_nonneg (U t y))
      have h5 : ‖χ t y • U t y‖ ≤ ‖U t y‖ := by
        rw [norm_smul]
        exact mul_le_of_le_one_left (norm_nonneg _) (hχ1 t y)
      have h6 := mul_le_mul_of_nonneg_left h5 (by positivity : 0 ≤ 2 * K)
      linarith
  · rw [(hZt.pathHessian (he := he) hu hu0 hA' hφ' (-1)).apply_eq_zero hp, norm_zero]
    positivity

omit [T2Space Y] in
/-- The product of the quadratic part and a test field. -/
theorem abs_integral_quadratic_le {P ρ N : ℝ} {Ω : Set (ℝ × Y)} {v m : ℝ → Y → Fin 3 → ℝ}
    {A φ : ℝ → Y → ℍ[ℝ]} {χ θ : ℝ → Y → ℝ} {b : ℝ → ℝ} {V Q U Z : ℝ → Y → SpinorPair}
    (hP : 0 ≤ P) (hρ : 0 < ρ)
    (hv : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => v p.1 p.2)
    (hm : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => m p.1 p.2)
    (hQ : Q = fun t y => (χ t y * b t) • pathQuadratic (direction he u y)
      (turnVariation he u θ V t y) (turnVariation he u θ V t y)) (hQt : IsTestField Ω Q)
    (hZ : Z = fun t y => χ t y • turnVariation he u θ U t y) (hZt : IsTestField Ω Z)
    (h : HasSlowEstimates he u v m Ω P ρ A φ) (hN : pathMean e Z ≤ N)
    (hN' : pathMean e Z + pathMean e (pathHessian he u (-1) A φ Z) ≤ N) :
    |∫ p : ℝ × Y, χ p.1 p.2 ^ 2 * (b p.1 * ⟪pathQuadratic (direction he u p.2) (V p.1 p.2)
      (V p.1 p.2), U p.1 p.2⟫) ∂(volume.prod (frameVolume e))| ≤
        (pathMean e (fun t y => slowValue (v t y) (m t y) (direction he u y) (Q t y)) +
          pathMean e Q * P / ρ) * N := by
  have hn := contMDiff_direction he u hu hu0
  have hQc := hQt.isCompactPath
  have hZc := hZt.isCompactPath
  have h2 := (hQc.slowPart hv.continuous hm.continuous hn.continuous).2
  have h3 := hZc.sub (hZc.slowPart hv.continuous hm.continuous hn.continuous).2
  have h1 (p : ℝ × Y) : χ p.1 p.2 ^ 2 * (b p.1 * ⟪pathQuadratic (direction he u p.2) (V p.1 p.2)
      (V p.1 p.2), U p.1 p.2⟫) = ⟪slowValue (v p.1 p.2) (m p.1 p.2) (direction he u p.2)
        (Q p.1 p.2), Z p.1 p.2⟫ + ⟪Q p.1 p.2, Z p.1 p.2 - slowValue (v p.1 p.2) (m p.1 p.2)
          (direction he u p.2) (Z p.1 p.2)⟫ :=
    inner_quadratic_eq hu0 (by rw [hQ]) (by rw [hZ])
  have h4 := h2.abs_integral_inner_le he hZc
  have h5 := hQc.abs_integral_inner_le he h3
  have h7 := integral_add (h2.integrable_inner he hZc) (hQc.integrable_inner he h3)
  rw [integral_congr_ae (.of_forall h1)]
  refine (congrArg abs h7).trans_le ((abs_add_le _ _).trans ((add_le_add h4 h5).trans ?_))
  have h6 := h.pathMean_fast_le Z hZt
  rw [add_mul]
  refine add_le_add (mul_le_mul_of_nonneg_left hN (pathMean_nonneg _)) ?_
  rw [mul_div_assoc, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (pathMean_nonneg _)
  rw [div_mul_eq_mul_div, le_div_iff₀' hρ]
  exact h6.trans (mul_le_mul_of_nonneg_left hN' hP)

end SeibergWitten.VortexSurface
