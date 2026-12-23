/-
The degree of nearly parallel unit quaternions.
-/
import Canon.InstantonFloer.Closed.Grading
import Canon.Lemmas.InstantonFloer.Closed.DegreeAdditive
import Canon.Lemmas.SeibergWitten.ChernSimonsDirac
import Canon.Lemmas.SeibergWitten.FlowAsymptotics.Rotation
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# The degree of nearly parallel unit quaternions

A map `h` from a closed three-manifold to the unit quaternions whose logarithmic derivative is
nearly `a n`, for a field `n` of imaginary units and a one-form `a`, has the degree of the helicity
of `a`, up to an error which is small where `h` is nearly parallel.

## Main results

* `SeibergWitten.FlowAsymptotics.exists_abs_gaugeDegree_add_le`: the degree and its error.
-/

open Set MeasureTheory Manifold InstantonFloer.Closed
open scoped Manifold ContDiff RealInnerProductSpace Quaternion

noncomputable section

namespace SeibergWitten.FlowAsymptotics

/-- The triple product of imaginary quaternions which are nearly multiples of `n`. -/
theorem two_mul_inner_mul {n : ℍ[ℝ]} (hn : n.re = 0) (a : Fin 3 → ℝ) {α : Fin 3 → ℍ[ℝ]}
    (hα : ∀ k, (α k).re = 0) :
    2 * ⟪α 0, α 1 * α 2⟫ = (∑ k, a k * ⟪n, ⁅α (k + 1), α (k + 2)⁆⟫) +
      2 * ⟪α 0 - a 0 • n, (α 1 - a 1 • n) * (α 2 - a 2 • n)⟫ := by
  simp only [Fin.sum_univ_three, Ring.lie_def, show (1 : Fin 3) + 1 = 2 from rfl,
    show (1 : Fin 3) + 2 = 0 from rfl, show (2 : Fin 3) + 1 = 0 from rfl,
    show (2 : Fin 3) + 2 = 1 from rfl, zero_add]
  simp [Quaternion.inner_def, hn, hα]
  ring

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]

/-- **The degree of nearly parallel unit quaternions** is the helicity, up to an error which is
small where they are parallel. -/
theorem exists_abs_gaugeDegree_add_le [MeasurableSpace Y] [BorelSpace Y]
    {o : Manifold.Orientation (𝓡 3) Y} (e : InstantonFloer.Closed.OrientedFrame o)
    {n : Y → ℍ[ℝ]} (hn : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ n) (hn1 : ∀ y, n y * n y = -1) {K : ℝ}
    (hK : 0 ≤ K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r > 0, ∀ a : Fin 3 → Y → ℝ, (∀ k, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (a k)) →
      ∀ h ∈ InstantonFloer.Closed.gaugeGroup Y,
        (∀ k y, ‖twistedDeriv e.toFun n a k h y‖ ≤ K * r) →
        |2 * Real.pi ^ 2 * InstantonFloer.Closed.gaugeDegree e h +
          1 / 2 * ∫ y, ∑ k, a k y * frameCurl e.isFrame a k y ∂frameVolume e.toFun| ≤
            C * ((∫ y, ∑ k, a k y ^ 2 ∂frameVolume e.toFun) / r + r * ∫ y, ∑ k,
              (|frameCurl e.isFrame a k y| + ‖twistedDeriv e.toFun n a k h y‖ ^ 2)
                ∂frameVolume e.toFun) := by
  have hnorm (y : Y) : ‖n y‖ = 1 := norm_eq_one_of_mul_self (hn1 y)
  obtain ⟨N, hN⟩ := isCompact_univ.exists_bound_of_continuousOn
    (f := fun y => ∑ k, ‖e.deriv k n y‖)
    (continuous_finsetSum _ fun k _ => (e.contMDiff_deriv k hn).continuous.norm).continuousOn
  replace hN (k : Fin 3) (y : Y) : ‖e.deriv k n y‖ ≤ |N| :=
    (Finset.single_le_sum (f := fun k => ‖e.deriv k n y‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_univ k)).trans ((le_abs_self _).trans ((hN y (mem_univ y)).trans
        (le_abs_self _)))
  have hleib : ∀ {f g : Y → ℍ[ℝ]}, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ f →
      ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ g → ∀ k y, frameDeriv e.toFun k (fun y => ⟪f y, g y⟫) y =
        ⟪e.deriv k f y, g y⟫ + ⟪f y, e.deriv k g y⟫ := fun hf hg k y =>
    frameDeriv_fun_bilin e.toFun k (innerSL ℝ (E := ℍ[ℝ])) (hf.mdifferentiableAt (by simp))
      (hg.mdifferentiableAt (by simp))
  -- the derivative of `n` is orthogonal to `n`
  have hperp : ∀ k y, ⟪e.deriv k n y, n y⟫ = 0 := fun k y => by
    have h1 := hleib hn hn k y
    have h2 : (fun y => ⟪n y, n y⟫) = fun _ => (1 : ℝ) := funext fun y => by
      rw [real_inner_self_eq_norm_sq, hnorm, one_pow]
    rw [h2, frameDeriv_fun_const, real_inner_comm (e.deriv k n y)] at h1
    exact self_eq_neg.1 (add_eq_zero_iff_eq_neg.1 h1.symm)
  refine ⟨(|N| + K) / 2, by positivity, fun r hr a ha h hh hah => ?_⟩
  set α := gaugeTransform e h 0 with hαdef
  have hα : IsConnection α := isConnection_gaugeTransform e hh isConnection_trivial
  have hαh : ∀ k y, α k y = star (h y) * e.deriv k h y := fun k y => by
    simp [hαdef, gaugeTransform, inv_eq_star_of_mem_gaugeGroup hh]
  -- the error
  have hε (k : Fin 3) (y : Y) : ‖α k y - a k y • n y‖ = ‖twistedDeriv e.toFun n a k h y‖ := by
    have h1 : α k y - a k y • n y = star (h y) * twistedDeriv e.toFun n a k h y := by
      rw [hαh, twistedDeriv, mul_sub, mul_smul_comm, ← mul_assoc (star _) (h y),
        star_mul_of_mem_gaugeGroup hh, one_mul]
      rfl
    rw [h1, norm_mul, norm_star, hh.2, one_mul]
  let β : Fin 3 → Y → ℝ := fun k y => ⟪n y, α k y⟫
  have hβ : ∀ k, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ (β k) := fun k =>
    contMDiff_bilin (innerSL ℝ (E := ℍ[ℝ])) hn (hα k).1
  -- the curvature of a flat connection
  have hflat : ∀ k y, frameCurl e.isFrame β k y = -⟪n y, ⁅α (k + 1) y, α (k + 2) y⁆⟫ +
      ⟪e.deriv (k + 1) n y, α (k + 2) y⟫ - ⟪e.deriv (k + 2) n y, α (k + 1) y⟫ := fun k y => by
    have h1 := congrArg (fun q => ⟪n y, q⟫)
      (congrFun (congrFun (starCurvature_gaugeTransform_zero e hh) k) y)
    rw [← hαdef] at h1
    simp only [starCurvature, inner_add_right, inner_sub_right, inner_sum, real_inner_smul_right,
      Pi.zero_apply, inner_zero_right] at h1
    rw [frameCurl, hleib hn (hα _).1, hleib hn (hα _).1]
    linear_combination h1
  let T : Y → ℝ := fun y => ⟪α 0 y, α 1 y * α 2 y⟫
  let H : Y → ℝ := fun y => ∑ k, a k y * frameCurl e.isFrame a k y
  let S : Y → ℝ := fun y => ∑ k, a k y * frameCurl e.isFrame β k y -
    ∑ k, β k y * frameCurl e.isFrame a k y
  have hdeg : 2 * Real.pi ^ 2 * gaugeDegree e h = ∫ y, T y ∂frameVolume e.toFun := by
    rw [gaugeDegree, ← mul_assoc, mul_one_div_cancel (by positivity), one_mul]
    simp only [T, hαh, inv_eq_star_of_mem_gaugeGroup hh]
  -- the density
  have hpt (y : Y) : ‖2 * T y + H y + S y‖ ≤ (|N| + K) * ((∑ k, a k y ^ 2) / r +
      r * ∑ k, (|frameCurl e.isFrame a k y| + ‖twistedDeriv e.toFun n a k h y‖ ^ 2)) := by
    set ε : Fin 3 → ℍ[ℝ] := fun k => α k y - a k y • n y with hεdef
    have h1 : 2 * T y + H y + S y = (∑ k, (a k y * (⟪e.deriv (k + 1) n y, ε (k + 2)⟫ -
        ⟪e.deriv (k + 2) n y, ε (k + 1)⟫) - ⟪n y, ε k⟫ * frameCurl e.isFrame a k y)) +
        2 * ⟪ε 0, ε 1 * ε 2⟫ := by
      have h2 : ∀ k, ⟪n y, ε k⟫ = β k y - a k y := fun k => by
        rw [hεdef, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hnorm,
          one_pow, mul_one]
      have h3 : ∀ i k, ⟪e.deriv i n y, ε k⟫ = ⟪e.deriv i n y, α k y⟫ := fun i k => by
        rw [hεdef, inner_sub_right, real_inner_smul_right, hperp, mul_zero, sub_zero]
      simp only [T, H, S, two_mul_inner_mul (re_eq_zero_of_mul_self (hn1 y)) (fun k => a k y)
        fun k => (hα k).2 y, hflat, h2, h3, Fin.sum_univ_three]
      ring
    have hε' (k : Fin 3) : ‖ε k‖ ≤ K * r := (hε k y).trans_le (hah k y)
    have hag (i j k : Fin 3) : |a i y * ⟪e.deriv j n y, ε k⟫| ≤
        |N| * ((a i y ^ 2 / r + r * ‖ε k‖ ^ 2) / 2) := by
      have h2 := div_nonneg (sq_nonneg (|a i y| - r * ‖ε k‖)) hr.le
      have h3 : (|a i y| - r * ‖ε k‖) ^ 2 / r =
          a i y ^ 2 / r + r * ‖ε k‖ ^ 2 - 2 * (|a i y| * ‖ε k‖) := by
        rw [← sq_abs (a i y)]
        field_simp
        ring
      rw [abs_mul]
      refine (mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (hN j y) (norm_nonneg _))) (abs_nonneg _)).trans ?_
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg N)
    have hk (k : Fin 3) : |a k y * (⟪e.deriv (k + 1) n y, ε (k + 2)⟫ -
        ⟪e.deriv (k + 2) n y, ε (k + 1)⟫) - ⟪n y, ε k⟫ * frameCurl e.isFrame a k y| ≤
          |N| * ((a k y ^ 2 / r + r * ‖ε (k + 2)‖ ^ 2) / 2) +
            |N| * ((a k y ^ 2 / r + r * ‖ε (k + 1)‖ ^ 2) / 2) +
              K * r * |frameCurl e.isFrame a k y| := by
      rw [mul_sub]
      refine (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans
        (add_le_add (hag _ _ _) (hag _ _ _))) ((abs_mul _ _).trans_le
          (mul_le_mul_of_nonneg_right ((abs_real_inner_le_norm _ _).trans ?_) (abs_nonneg _))))
      rw [hnorm, one_mul]
      exact hε' k
    have ht : |⟪ε 0, ε 1 * ε 2⟫| ≤ K * r * ((‖ε 1‖ ^ 2 + ‖ε 2‖ ^ 2) / 2) := by
      refine (abs_real_inner_le_norm _ _).trans (mul_le_mul (hε' 0) ?_ (norm_nonneg _)
        (by positivity))
      rw [norm_mul]
      linarith [two_mul_le_add_sq ‖ε 1‖ ‖ε 2‖]
    rw [h1, Real.norm_eq_abs]
    refine (abs_add_le _ _).trans ((add_le_add ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun k _ => hk k)) ((abs_mul _ _).trans_le (mul_le_mul_of_nonneg_left ht
        (abs_nonneg _)))).trans ?_)
    simp only [← hε, Fin.sum_univ_three, abs_two, zero_add, show (1 : Fin 3) + 1 = 2 from rfl,
      show (1 : Fin 3) + 2 = 0 from rfl, show (2 : Fin 3) + 1 = 0 from rfl,
      show (2 : Fin 3) + 2 = 1 from rfl]
    have h2 : 0 ≤ K * ((a 0 y ^ 2 + a 1 y ^ 2 + a 2 y ^ 2) / r + r * ‖ε 0‖ ^ 2) := by positivity
    have h3 : 0 ≤ |N| * (r * (|frameCurl e.isFrame a 0 y| + |frameCurl e.isFrame a 1 y| +
      |frameCurl e.isFrame a 2 y|)) := by positivity
    change _ ≤ (|N| + K) * ((a 0 y ^ 2 + a 1 y ^ 2 + a 2 y ^ 2) / r +
      r * (_ + ‖ε 0‖ ^ 2 + (_ + ‖ε 1‖ ^ 2) + (_ + ‖ε 2‖ ^ 2)))
    have h4 : (a 0 y ^ 2 + a 1 y ^ 2 + a 2 y ^ 2) / r =
        a 0 y ^ 2 / r + a 1 y ^ 2 / r + a 2 y ^ 2 / r := by rw [add_div, add_div]
    rw [h4] at h2 ⊢
    linarith
  have hc (k : Fin 3) : Continuous (frameCurl e.isFrame a k) := by
    have h1 (i k : Fin 3) : Continuous (frameDeriv e.toFun i (a k)) :=
      (contMDiff_frameDeriv (e.contMDiff_toFun i) (ha k)).continuous
    exact ((h1 _ _).sub (h1 _ _)).sub (continuous_finsetSum _ fun l _ =>
      (contMDiff_structureFunction e.isFrame _ _ l).continuous.mul (ha l).continuous)
  have := isLocallyFiniteMeasure_frameVolume e.isFrame
  have hi {f : Y → ℝ} (hf : Continuous f) : Integrable f (frameVolume e.toFun) :=
    hf.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hTi : Integrable T (frameVolume e.toFun) := by
    have h1 (k : Fin 3) : Continuous (α k) := (hα k).1.continuous
    exact hi ((h1 0).inner ((h1 1).mul (h1 2)))
  have hHi : Integrable H (frameVolume e.toFun) :=
    hi (continuous_finsetSum _ fun k _ => (ha k).continuous.mul (hc k))
  obtain ⟨hSi, hS⟩ := integral_sum_mul_frameCurl_sub_eq_zero e ha hβ
  have hint : ∫ y, (2 * T y + H y + S y) ∂frameVolume e.toFun =
      2 * (2 * Real.pi ^ 2 * gaugeDegree e h) + ∫ y, H y ∂frameVolume e.toFun := by
    rw [integral_add ((hTi.const_mul 2).fun_add hHi) hSi, integral_add (hTi.const_mul 2) hHi,
      integral_const_mul, hS, add_zero, hdeg]
  have hh1 (k : Fin 3) : Continuous (twistedDeriv e.toFun n a k h) :=
    (e.contMDiff_deriv k hh.1).continuous.sub
      ((ha k).continuous.smul (hh.1.continuous.mul hn.continuous))
  have h1 : Integrable (fun y => (∑ k, a k y ^ 2) / r) (frameVolume e.toFun) :=
    (hi (continuous_finsetSum _ fun k _ => (ha k).continuous.pow 2)).div_const r
  have h2 : Integrable (fun y => r * ∑ k, (|frameCurl e.isFrame a k y| +
      ‖twistedDeriv e.toFun n a k h y‖ ^ 2)) (frameVolume e.toFun) :=
    (hi (continuous_finsetSum _ fun k _ => (hc k).abs.add ((hh1 k).norm.pow 2))).const_mul r
  have key := norm_integral_le_of_norm_le ((h1.add h2).const_mul (|N| + K))
    (ae_of_all (frameVolume e.toFun) hpt)
  rw [hint, integral_const_mul, integral_add' h1 h2, integral_div, integral_const_mul,
    Real.norm_eq_abs] at key
  change |2 * Real.pi ^ 2 * gaugeDegree e h + 1 / 2 * ∫ y, H y ∂frameVolume e.toFun| ≤ _
  rw [abs_le] at key ⊢
  constructor <;> linarith

end SeibergWitten.FlowAsymptotics
