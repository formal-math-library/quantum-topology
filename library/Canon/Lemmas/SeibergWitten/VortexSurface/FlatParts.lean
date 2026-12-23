/-
Slow and fast parts of variations over a part of a three-manifold with a flat frame.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.FlatFour
import Canon.Lemmas.SeibergWitten.VortexSurface.SlowStability

/-!
# Slow and fast parts over flat regions

Over a flat region the slow and the fast part of a variation are functions on the product of two
complex planes. So the inequality of Sobolev there bounds their norms with exponent four.

## Main results

* `SeibergWitten.VortexSurface.norm_slowPart_sub_slowPart_le`: slow parts for other directions.
* `SeibergWitten.VortexSurface.IsFlatRegion.measureReal_le`: the volume of small sets.
* `SeibergWitten.VortexSurface.IsFlatRegion.exists_pathFour_parts_le`: norms with exponent four.
-/

open Complex Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot Set
open SeibergWitten.LargeField
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

/-- The slow part for other directions. -/
theorem norm_slowPart_sub_slowPart_le {v m n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) (v' m' : Fin 3 → ℝ)
    (V : SpinorPair) : ‖slowPart v' m' n V - slowPart v m n V‖ ≤
      (2 * (‖m' - m‖ * ‖v'‖ + ‖m‖ * ‖v' - v‖) + ‖v' - v‖) * ‖V‖ := by
  have h1 (a b : Fin 3 → ℝ) : imQ a - imQ b = imQ (a - b) := (map_sub imQCLM a b).symm
  have h2 (a b : Fin 3 → ℝ) (q : ℍ[ℝ]) : ‖imQ a * q * imQ b‖ ≤ 4 * (‖a‖ * ‖b‖) * ‖q‖ := by
    rw [norm_mul, norm_mul]
    have h3 := mul_le_mul (VortexLine.norm_imQ_le (a := a)) (VortexLine.norm_imQ_le (a := b))
      (norm_nonneg _) (by positivity)
    have h4 := mul_le_mul_of_nonneg_right h3 (norm_nonneg q)
    linarith
  have h3 : ‖alphaPart m' v' V.fst - alphaPart m v V.fst‖ ≤
      2 * (‖m' - m‖ * ‖v'‖ + ‖m‖ * ‖v' - v‖) * ‖V‖ := by
    have h4 : alphaPart m' v' V.fst - alphaPart m v V.fst = -(1 / 2 : ℝ) •
        (imQ (m' - m) * V.fst * imQ v' + imQ m * V.fst * imQ (v' - v)) := by
      rw [alphaPart, alphaPart, ← h1, ← h1]
      noncomm_ring
      module
    have h5 := norm_add_le (imQ (m' - m) * V.fst * imQ v') (imQ m * V.fst * imQ (v' - v))
    have h6 := mul_le_mul_of_nonneg_left (WithLp.norm_fst_le _ V)
      (by positivity : 0 ≤ 2 * (‖m' - m‖ * ‖v'‖ + ‖m‖ * ‖v' - v‖))
    rw [h4, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos one_half_pos]
    linarith [h2 (m' - m) v' V.fst, h2 m (v' - v) V.fst]
  have h4 : ‖alphaPart v' n V.snd - alphaPart v n V.snd‖ ≤ ‖v' - v‖ * ‖V‖ := by
    have h5 : alphaPart v' n V.snd - alphaPart v n V.snd =
        -(1 / 2 : ℝ) • (imQ (v' - v) * V.snd * imQ n) := by
      rw [alphaPart, alphaPart, ← h1]
      noncomm_ring
      module
    rw [h5, norm_smul, norm_mul, norm_mul, norm_imQ hn, mul_one, Real.norm_eq_abs, abs_neg,
      abs_of_pos one_half_pos, ← mul_assoc]
    exact mul_le_mul (by linarith [VortexLine.norm_imQ_le (a := v' - v)]) (WithLp.norm_snd_le _ V)
      (norm_nonneg _) (norm_nonneg _)
  have h5 := norm_add_le
    (WithLp.toLp 2 (alphaPart m' v' V.fst - alphaPart m v V.fst, 0) : SpinorPair)
    (WithLp.toLp 2 (0, alphaPart v' n V.snd - alphaPart v n V.snd))
  rw [WithLp.norm_toLp_fst, WithLp.norm_toLp_snd, ← WithLp.toLp_add, Prod.mk_add_mk, add_zero,
    zero_add] at h5
  rw [add_mul]
  exact h5.trans (add_le_add h3 h4)

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y]

/-- The volume of small sets in a flat region. -/
theorem IsFlatRegion.measureReal_le {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    {v m : Fin 3 → ℝ} {D : Set (ℝ × ℂ)} {f : ℝ × ℂ → Y} (hf : IsFlatRegion e v m D f)
    (hi : InjOn f D) {S : Set Y} (hS : MeasurableSet S) {s r r' : ℝ} (hr : 0 ≤ r) (hr' : 0 ≤ r')
    (hSD : ∀ y ∈ S, ∃ p ∈ D, f p = y ∧ |p.1 - s| ≤ r ∧ ‖p.2‖ ≤ r') :
    (frameVolume e).real S ≤ 2 * Real.pi * (r * r' ^ 2) := by
  obtain ⟨h1, h2⟩ := hf.map_restrict he hi
  have h3 : frameVolume e S ≤ ENNReal.ofReal (2 * Real.pi * (r * r' ^ 2)) := by
    have h4 : S ⊆ f '' D := fun y hy => by
      obtain ⟨p, hp, hpy, -⟩ := hSD y hy
      exact ⟨p, hp, hpy⟩
    rw [← inter_eq_self_of_subset_left h4, ← Measure.restrict_apply hS, ← h2,
      Measure.map_apply_of_aemeasurable h1 hS, Measure.restrict_apply' hf.isOpen.measurableSet]
    refine (measure_mono (t := Metric.closedBall s r ×ˢ Metric.closedBall (0 : ℂ) r') ?_).trans ?_
    · rintro p ⟨hp, hpD⟩
      obtain ⟨p', hp', hpp, h5, h6⟩ := hSD _ hp
      rw [hi hp' hpD hpp] at h5 h6
      exact ⟨by rwa [Metric.mem_closedBall, Real.dist_eq], mem_closedBall_zero_iff.2 h6⟩
    · rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_closedBall,
        Complex.volume_closedBall, ← ENNReal.ofReal_pow hr', ← ENNReal.ofReal_coe_nnreal,
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
        NNReal.coe_real_pi]
      exact ENNReal.ofReal_le_ofReal (by linarith)
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) h3

/-- The norms with exponent four of slow and fast parts, in terms of pairs. -/
theorem IsFlatRegion.exists_pathFour_parts_le [CompactSpace Y] : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y},
      IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ → ∀ {v m n : Fin 3 → ℝ}
      {D : Set (ℝ × ℂ)} {f : ℝ × ℂ → Y}, IsFlatRegion e v m D f → InjOn f D → n ⬝ᵥ n = 1 →
      ∀ (W : ℝ → Y → SpinorPair) (x y : ℂ → ℂ → EuclideanSpace ℂ (Fin 2)), IsCompactPath W →
        (∀ t, ∀ y ∉ f '' D, W t y = 0) →
        ContDiff ℝ ∞ (fun p : ℂ × ℂ => x p.1 p.2) → ContDiff ℝ ∞ (fun p : ℂ × ℂ => y p.1 p.2) →
        HasCompactSupport (fun p : ℂ × ℂ => x p.1 p.2) →
        HasCompactSupport (fun p : ℂ × ℂ => y p.1 p.2) →
        (∀ b z : ℂ, (b.im, z) ∉ D → x b z = 0 ∧ y b z = 0) → (∀ b z : ℂ, (b.im, z) ∈ D →
          ‖slowPart v (-v) n (W b.re (f (b.im, z)))‖ = ‖x b z‖ ∧
          ‖W b.re (f (b.im, z)) - slowPart v (-v) n (W b.re (f (b.im, z)))‖ = ‖y b z‖) →
        pathFour e (fun t y => slowPart v (-v) n (W t y)) ^ 2 ≤
            C * (√(∫ b, ∫ z, ‖fderiv ℝ (fun b => x b z) b‖ ^ 2) + pathMean e W) *
              √(∫ b, ∫ z, ‖fderiv ℝ (x b) z‖ ^ 2) ∧
          pathFour e (fun t y => W t y - slowPart v (-v) n (W t y)) ^ 2 ≤
            C * (√(∫ b, ∫ z, ‖fderiv ℝ (fun b => y b z) b‖ ^ 2) + pathMean e W) *
              √(∫ b, ∫ z, ‖fderiv ℝ (y b) z‖ ^ 2) := by
  obtain ⟨C, h⟩ := IsFlatRegion.exists_pathFour_sq_le (Y := Y) (EuclideanSpace ℂ (Fin 2))
  refine ⟨2 * |C|, by positivity,
    fun {e} he {v m n D f} hf hi hn W x y hW hW0 hx hy hxc hyc h0 hD => ?_⟩
  have hv := hf.dotProduct_line
  have hF := (hW.slowPart (v := fun _ _ => v) (m := fun _ _ => -v) (n := fun _ => n)
    continuous_const continuous_const continuous_const).1
  have hFn (V : SpinorPair) : ‖slowPart v (-v) n V‖ ≤ ‖V‖ := by
    have h1 := norm_slowHalf_le hv.le (m := -v) (by simp [hv]) hn.le 1 V
    rwa [slowHalf, if_pos one_pos] at h1
  have key {F : ℝ → Y → SpinorPair} {G : ℂ → ℂ → EuclideanSpace ℂ (Fin 2)} (hF : IsCompactPath F)
      (hFW : ∀ t y, ‖F t y‖ ≤ 2 * ‖W t y‖) (hG : ContDiff ℝ ∞ fun p : ℂ × ℂ => G p.1 p.2)
      (hGc : HasCompactSupport fun p : ℂ × ℂ => G p.1 p.2)
      (hG0 : ∀ b z : ℂ, (b.im, z) ∉ D → G b z = 0)
      (hFG : ∀ b z : ℂ, (b.im, z) ∈ D → ‖F b.re (f (b.im, z))‖ = ‖G b z‖) : pathFour e F ^ 2 ≤
        2 * |C| * (√(∫ b, ∫ z, ‖fderiv ℝ (fun b => G b z) b‖ ^ 2) + pathMean e W) *
          √(∫ b, ∫ z, ‖fderiv ℝ (G b) z‖ ^ 2) := by
    have hF0 (t : ℝ) (y : Y) (hy : y ∉ f '' D) : F t y = 0 := by
      have h1 := hFW t y
      rw [hW0 t y hy, norm_zero, mul_zero] at h1
      exact norm_le_zero_iff.1 h1
    have h1 : √(∫ b, ∫ z, ‖G b z‖ ^ 2) = pathMean e F := by
      have h2 := hf.pathMean_sq_eq he hi hF.1 hF.2 hF0 (.inl rfl)
      rw [← Real.sqrt_sq (pathMean_nonneg F), h2]
      congr 1
      refine integral_congr_ae (.of_forall fun b => integral_congr_ae (.of_forall fun z => ?_))
      by_cases hb : (b.im, z) ∈ D
      · simp only [indicator_of_mem hb, one_mul, hFG b z hb]
      · simp only [indicator_of_notMem hb, hG0 b z hb, norm_zero, zero_pow two_ne_zero]
    have h2 := (hW.norm_le_add he hW zero_le_one zero_le_one fun t y => by
      have := hFW t y
      linarith : pathMean e F ≤ _ ∧ _).1
    refine (h he hf hi F G hF.1 hG hGc hF0 fun b z hb => (hFG b z hb).le).trans ?_
    rw [h1]
    have h3 := pathMean_nonneg (e := e) F
    refine mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right (le_abs_self C)
      (by positivity)).trans ?_) (Real.sqrt_nonneg _)
    rw [mul_comm 2, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg C)
    linarith [Real.sqrt_nonneg (∫ b, ∫ z, ‖fderiv ℝ (fun b => G b z) b‖ ^ 2)]
  refine ⟨key hF (fun t y => (hFn _).trans (by linarith [norm_nonneg (W t y)])) hx hxc
    (fun b z hb => (h0 b z hb).1) fun b z hb => (hD b z hb).1,
    key (hW.sub hF) (fun t y => (norm_sub_le _ _).trans (by linarith [hFn (W t y)])) hy hyc
      (fun b z hb => (h0 b z hb).2) fun b z hb => (hD b z hb).2⟩

end SeibergWitten.VortexSurface
