import Canon.Lemmas.Manifold.FrameHodge.Primitive
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# The helicity of a one-form

The integral of `a ∧ da` on a closed three-manifold with a frame depends on `da` alone. It is small
against the integral of the length of `da`, if `da` is bounded.

## Main result

* `SeibergWitten.FlowAsymptotics.exists_abs_integral_mul_frameCurl_le`
-/

open Set MeasureTheory Manifold
open scoped ContDiff ENNReal

namespace SeibergWitten.FlowAsymptotics

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)

/-- **The helicity is small against the curvature**: if `da` is bounded by `R` and has the integral
`E`, then the integral of `a ∧ da` is at most a multiple of `R ^ (2 / 3) * E ^ (4 / 3)`. -/
theorem exists_abs_integral_mul_frameCurl_le [MeasurableSpace Y] [BorelSpace Y] :
    ∃ C : ℝ, ∀ a : Fin 3 → Y → ℝ, (∀ k, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (a k)) → ∀ R E : ℝ,
      (∀ k y, |frameCurl he a k y| ≤ R) → ∫ y, ∑ k, |frameCurl he a k y| ∂frameVolume e ≤ E →
      |∫ y, ∑ k, a k y * frameCurl he a k y ∂frameVolume e| ≤
        C * R ^ (2 / 3 : ℝ) * E ^ (4 / 3 : ℝ) := by
  rcases isEmpty_or_nonempty Y with h | ⟨⟨y₀⟩⟩
  · exact ⟨0, fun a ha R E hR hE => by simp [integral_of_isEmpty]⟩
  have := isLocallyFiniteMeasure_frameVolume he
  obtain ⟨C, hC⟩ := FrameHodge.exists_frameCurl_eq_eLpNorm_le (by simp) he
  refine ⟨3 ^ (1 / 6 : ℝ) * C, fun a ha R E hR hE => ?_⟩
  have hR0 : 0 ≤ R := (abs_nonneg _).trans (hR 0 y₀)
  have ha' : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun y k => a k y := contMDiff_pi_space.2 ha
  obtain ⟨b, hb, hba, hn⟩ := hC _ ha'
  set β : Fin 3 → Y → ℝ := frameCurl he a
  have hβ : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun y k => β k y :=
    FrameHodge.contMDiff_frameCurl_pi he ha'
  have h1 := FrameHodge.integral_sum_mul_frameCurl_comm he ha' hb
  simp only [hba] at h1
  set s : Y → ℝ := fun y => ∑ k, |β k y|
  have hs : Continuous s := continuous_finsetSum _ fun k _ =>
    ((continuous_apply k).comp hβ.continuous).abs
  have hs0 : ∀ y, 0 ≤ s y := fun y => Finset.sum_nonneg fun k _ => abs_nonneg _
  have hsR : ∀ y, s y ≤ 3 * R := fun y => by
    refine (Finset.sum_le_sum fun k _ => hR k y).trans ?_
    simp
  have hE0 : 0 ≤ E := (integral_nonneg hs0).trans hE
  have hm {F : Type} [NormedAddCommGroup F] {f : Y → F} (hf : Continuous f) (p : ℝ≥0∞) :
      MemLp f p (frameVolume e) :=
    hf.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hi {f : Y → ℝ} (hf : Continuous f) : Integrable f (frameVolume e) :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  -- the primitive in `L⁶`
  have h6 : (∫ y, ‖b y‖ ^ (6 : ℝ) ∂frameVolume e) ^ (1 / 6 : ℝ) ≤ C * (R * E) ^ (1 / 2 : ℝ) := by
    rw [(hm hb.continuous 6).eLpNorm_eq_integral_rpow_norm (by simp) (by simp),
      (hm hβ.continuous 2).eLpNorm_eq_integral_rpow_norm (by simp) (by simp),
      ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul C.coe_nonneg,
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at hn
    simp only [ENNReal.toReal_ofNat] at hn
    rw [one_div]
    refine hn.trans (mul_le_mul_of_nonneg_left ?_ C.coe_nonneg)
    rw [one_div]
    refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
    calc ∫ y, ‖fun k => β k y‖ ^ (2 : ℝ) ∂frameVolume e ≤ ∫ y, R * s y ∂frameVolume e := by
          refine integral_mono (hi (hβ.continuous.norm.rpow_const fun _ => .inr two_pos.le))
            (hi (hs.const_mul R)) fun y => ?_
          have h2 : ‖fun k => β k y‖ ≤ R := (pi_norm_le_iff_of_nonneg hR0).2 fun k => hR k y
          have h3 : ‖fun k => β k y‖ ≤ s y := (pi_norm_le_iff_of_nonneg (hs0 y)).2 fun k =>
            Finset.single_le_sum (f := fun k => |β k y|) (fun k _ => abs_nonneg _)
              (Finset.mem_univ k)
          simp only [Real.rpow_two, pow_two]
          exact mul_le_mul h2 h3 (norm_nonneg _) hR0
      _ ≤ R * E := by
          rw [integral_const_mul]
          exact mul_le_mul_of_nonneg_left hE hR0
  have hs5 : Continuous fun y => s y ^ (5 / 6 : ℝ) := hs.rpow_const fun _ => .inr (by norm_num)
  have h7 := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := frameVolume e) (p := 6) (q := 6 / 5)
    (by constructor <;> norm_num) (ae_of_all _ fun y => norm_nonneg (b y))
    (ae_of_all _ fun y => Real.rpow_nonneg (hs0 y) (5 / 6)) (hm hb.continuous.norm _) (hm hs5 _)
  have h8 (y : Y) : (s y ^ (5 / 6 : ℝ)) ^ (6 / 5 : ℝ) = s y := by
    rw [← Real.rpow_mul (hs0 y)]
    norm_num
  simp only [h8] at h7
  calc |∫ y, ∑ k, a k y * β k y ∂frameVolume e| = |∫ y, ∑ k, b y k * β k y ∂frameVolume e| := by
        rw [h1]
    _ ≤ ∫ y, (3 * R) ^ (1 / 6 : ℝ) * (‖b y‖ * s y ^ (5 / 6 : ℝ)) ∂frameVolume e := by
        rw [← Real.norm_eq_abs]
        refine norm_integral_le_of_norm_le (hi ((hb.continuous.norm.mul hs5).const_mul _))
          (ae_of_all _ fun y => ?_)
        have h9 : s y = s y ^ (1 / 6 : ℝ) * s y ^ (5 / 6 : ℝ) := by
          rw [← Real.rpow_add_of_nonneg (hs0 y) (by norm_num) (by norm_num)]
          norm_num
        calc ‖∑ k, b y k * β k y‖ ≤ ∑ k, ‖b y‖ * |β k y| := by
              refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
              rw [norm_mul]
              exact mul_le_mul_of_nonneg_right (norm_le_pi_norm (b y) k) (norm_nonneg _)
          _ = ‖b y‖ * (s y ^ (1 / 6 : ℝ) * s y ^ (5 / 6 : ℝ)) := by rw [← Finset.mul_sum, ← h9]
          _ ≤ ‖b y‖ * ((3 * R) ^ (1 / 6 : ℝ) * s y ^ (5 / 6 : ℝ)) := by
              gcongr
              exact hsR y
          _ = _ := by ring
    _ = (3 * R) ^ (1 / 6 : ℝ) * ∫ y, ‖b y‖ * s y ^ (5 / 6 : ℝ) ∂frameVolume e :=
        integral_const_mul _ _
    _ ≤ (3 * R) ^ (1 / 6 : ℝ) * ((C * (R * E) ^ (1 / 2 : ℝ)) * E ^ (5 / 6 : ℝ)) := by
        refine mul_le_mul_of_nonneg_left (h7.trans (mul_le_mul h6 ?_ (by positivity)
          (by positivity))) (by positivity)
        rw [one_div_div]
        exact Real.rpow_le_rpow (integral_nonneg hs0) hE (by norm_num)
    _ = 3 ^ (1 / 6 : ℝ) * C * (R ^ (1 / 6 : ℝ) * R ^ (1 / 2 : ℝ)) *
          (E ^ (1 / 2 : ℝ) * E ^ (5 / 6 : ℝ)) := by
        rw [Real.mul_rpow (by norm_num) hR0, Real.mul_rpow hR0 hE0]
        ring
    _ = _ := by
        rw [← Real.rpow_add_of_nonneg hR0 (by norm_num) (by norm_num),
          ← Real.rpow_add_of_nonneg hE0 (by norm_num) (by norm_num)]
        norm_num

end SeibergWitten.FlowAsymptotics
