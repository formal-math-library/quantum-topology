/-
The supremum from the square mean and a bound of the derivatives.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Compact.Morrey
import Canon.Lemmas.Manifold.WeakFrameBilinear
import Canon.Lemmas.TopologicalTheories.InstantonFloer.EnergyIdentity

/-!
# The supremum from the square mean

On a closed connected three-manifold with a frame, Morrey's inequality for `|f|²` bounds the sixth
power of the supremum of `f` by the cube of its square mean and the product of the square mean
with the fourth power of a bound of the derivatives along the frame.  So where the derivatives are
bounded, exponential decay in square mean gives exponential decay of the supremum.

## Main results

* `FarTopology.InstantonClosed.exists_norm_pow_six_le`: the inequality.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set MeasureTheory

noncomputable section

namespace FarTopology.InstantonClosed

open InstantonFloer.Closed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} [MeasurableSpace M] [BorelSpace M]
  [CompactSpace M] [ConnectedSpace M]

/-- **The supremum is controlled by the square mean and the derivatives.** -/
theorem exists_norm_pow_six_le (e : OrientedFrame o) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (f : M → ℍ[ℝ]) (L : ℝ), ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ f →
      (∀ a x, ‖e.deriv a f x‖ ≤ L) → ∀ x,
        ‖f x‖ ^ 6 ≤ C * ((∫ y, ‖f y‖ ^ 2 ∂Manifold.frameVolume e.toFun) ^ 3 +
          L ^ 4 * ∫ y, ‖f y‖ ^ 2 ∂Manifold.frameVolume e.toFun) := by
  set μ := Manifold.frameVolume e.toFun with hμ
  have := Manifold.isLocallyFiniteMeasure_frameVolume e.isFrame
  have hfin : IsFiniteMeasure μ := ⟨(isCompact_univ (X := M)).measure_lt_top⟩
  have := Manifold.isOpenPosMeasure_frameVolume e.isFrame
  have hV : 0 < μ.real univ :=
    ENNReal.toReal_pos (isOpen_univ.measure_ne_zero μ univ_nonempty) (measure_ne_top μ univ)
  obtain ⟨C₀, hC₀, hC⟩ := exists_norm_sub_le_four (V := ℝ) e.isFrame finrank_euclideanSpace_fin
  refine ⟨8 / μ.real univ ^ 3 + 768 * C₀ ^ 4, by positivity, fun f L hf hL x => ?_⟩
  have hint : ∀ {h : M → ℝ}, Continuous h → Integrable h μ :=
    fun hh => hh.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  obtain ⟨m, -, hm⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hf.continuous.norm.continuousOn
  have hm' : ∀ y, ‖f y‖ ≤ ‖f m‖ := fun y => hm (mem_univ y)
  set S := ‖f m‖ with hS
  set s := ∫ y, ‖f y‖ ^ 2 ∂μ with hs
  have hs0 : 0 ≤ s := integral_nonneg fun y => sq_nonneg _
  set g : M → ℝ := fun y => ⟪f y, f y⟫ with hg
  have hgs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g :=
    (contDiff_inner (𝕜 := ℝ) (n := ∞)).contMDiff.comp (hf.prodMk_space hf)
  have hgd : ∀ a y, ‖Manifold.frameDeriv e.toFun a g y‖ ≤ 2 * (L * ‖f y‖) := by
    intro a y
    have hd := (hf y).mdifferentiableAt (by simp)
    have h : Manifold.frameDeriv e.toFun a g y = ⟪e.deriv a f y, f y⟫ + ⟪f y, e.deriv a f y⟫ :=
      Manifold.frameDeriv_fun_bilin e.toFun a (innerSL ℝ) hd hd
    rw [h]
    refine (norm_add_le _ _).trans ?_
    rw [Real.norm_eq_abs, Real.norm_eq_abs, real_inner_comm (f y) (e.deriv a f y)]
    linarith [(abs_real_inner_le_norm (f y) (e.deriv a f y)).trans
      (mul_le_mul_of_nonneg_left (hL a y) (norm_nonneg _))]
  have hosc : ∀ y, S ^ 2 - ‖f y‖ ^ 2 ≤ C₀ * (48 * L ^ 4 * S ^ 2 * s) ^ (1 / 4 : ℝ) := by
    intro y
    have h1 := hC g (hgs.of_le (by simp)) m y
    rw [Real.norm_eq_abs, show g m - g y = S ^ 2 - ‖f y‖ ^ 2 by
      simp only [hg, hS, real_inner_self_eq_norm_sq]] at h1
    refine ((le_abs_self _).trans h1).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (integral_nonneg fun z => derivFour_nonneg _ z) ?_ (by norm_num)) hC₀)
    calc ∫ z, derivFour e.toFun g z ∂μ ≤ ∫ z, 48 * L ^ 4 * S ^ 2 * ‖f z‖ ^ 2 ∂μ := by
          refine integral_mono (hint (continuous_derivFour e.isFrame (hgs.of_le (by simp))))
            (hint (continuous_const.mul (hf.continuous.norm.pow 2))) fun z => ?_
          refine (Finset.sum_le_sum fun a _ =>
            pow_le_pow_left₀ (norm_nonneg _) (hgd a z) 4).trans ?_
          have h4 : ‖f z‖ ^ 4 ≤ S ^ 2 * ‖f z‖ ^ 2 := by
            rw [show ‖f z‖ ^ 4 = ‖f z‖ ^ 2 * ‖f z‖ ^ 2 by ring]
            exact mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ (norm_nonneg _) (hm' z) 2) (sq_nonneg _)
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast
          nlinarith [mul_le_mul_of_nonneg_left h4 (by positivity : (0 : ℝ) ≤ 48 * L ^ 4)]
      _ = _ := by rw [integral_const_mul]
  set X := C₀ * (48 * L ^ 4 * S ^ 2 * s) ^ (1 / 4 : ℝ) with hX
  have hX0 : 0 ≤ X := by positivity
  have hmean : μ.real univ * (S ^ 2 - X) ≤ s := by
    calc μ.real univ * (S ^ 2 - X) = ∫ _, (S ^ 2 - X) ∂μ := by simp
      _ ≤ _ := integral_mono (integrable_const _) (hint (hf.continuous.norm.pow 2))
          fun y => by simp only [Pi.pow_apply]; linarith [hosc y]
  have hX4 : X ^ 4 = C₀ ^ 4 * (48 * L ^ 4 * S ^ 2 * s) := by
    rw [hX, mul_pow, ← Real.rpow_natCast (_ ^ (1 / 4 : ℝ)) 4, ← Real.rpow_mul (by positivity)]
    norm_num
  refine (pow_le_pow_left₀ (norm_nonneg _) (hm' x) 6).trans ?_
  rcases le_total (S ^ 2) (2 * X) with h | h
  · rcases eq_or_ne S 0 with h0 | h0
    · rw [h0, zero_pow (by norm_num)]
      positivity
    have h8 : S ^ 6 * S ^ 2 ≤ 768 * C₀ ^ 4 * (L ^ 4 * s) * S ^ 2 := by
      calc S ^ 6 * S ^ 2 = (S ^ 2) ^ 4 := by ring
        _ ≤ (2 * X) ^ 4 := pow_le_pow_left₀ (sq_nonneg _) h 4
        _ = _ := by rw [mul_pow, hX4]; ring
    refine (le_of_mul_le_mul_right h8 (by positivity)).trans ?_
    nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 8 / μ.real univ ^ 3) (pow_nonneg hs0 3),
      mul_nonneg (by positivity : (0 : ℝ) ≤ 768 * C₀ ^ 4) (pow_nonneg hs0 3),
      mul_nonneg (by positivity : (0 : ℝ) ≤ 8 / μ.real univ ^ 3)
        (mul_nonneg (by positivity : 0 ≤ L ^ 4) hs0)]
  · have h2 : S ^ 2 ≤ 2 * s / μ.real univ := by
      rw [le_div_iff₀ hV]
      nlinarith [mul_le_mul_of_nonneg_left h hV.le]
    calc S ^ 6 = (S ^ 2) ^ 3 := by ring
      _ ≤ (2 * s / μ.real univ) ^ 3 := pow_le_pow_left₀ (sq_nonneg _) h2 3
      _ = 8 / μ.real univ ^ 3 * s ^ 3 := by ring
      _ ≤ (8 / μ.real univ ^ 3 + 768 * C₀ ^ 4) * (s ^ 3 + L ^ 4 * s) :=
        mul_le_mul (le_add_of_nonneg_right (mul_nonneg (by norm_num) (pow_nonneg hC₀ 4)))
          (le_add_of_nonneg_right (mul_nonneg (by positivity : (0 : ℝ) ≤ L ^ 4) hs0))
          (pow_nonneg hs0 3)
          (add_nonneg (div_nonneg (by norm_num) (pow_nonneg hV.le 3))
            (mul_nonneg (by norm_num) (pow_nonneg hC₀ 4)))

end FarTopology.InstantonClosed
