/-
The linearised Seiberg-Witten equations on the product, with a weight.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.HessianRules
import Canon.Lemmas.SeibergWitten.VortexSurface.MassiveEstimate

/-!
# Estimates with a weight where the spinor is large

Let the spinor be large where a weight is large. Then the linearised Seiberg-Witten equations
control the product of the weight and a variation, with its first derivatives.

## Main result

* `SeibergWitten.VortexSurface.IsMassiveWeight.exists_pathMeanOne_smul_le`: the estimate.
-/

open Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot SeibergWitten.LargeField
open SeibergWitten.VortexLine
open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

/-- A smooth function that is zero near zero, and close to the identity. -/
theorem exists_truncation : ∃ c : ℝ, ∀ ε : ℝ, 0 < ε → ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧
    (∀ x, |x| ≤ ε → g x = 0) ∧ (∀ x, |g x - x| ≤ 2 * ε) ∧ (∀ x, |g x| ≤ |x|) ∧
      ∀ x, |deriv g x| ≤ c := by
  set G : ℝ → ℝ := fun x => Real.smoothTransition (x ^ 2 - 1) * x with hG
  have hGs : ContDiff ℝ ∞ G :=
    (Real.smoothTransition.contDiff.comp (by fun_prop)).mul contDiff_id
  have h0 (x : ℝ) (hx : |x| ≤ 1) : G x = 0 := by
    have h : x ^ 2 - 1 ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg x]
    rw [hG]
    simp [Real.smoothTransition.zero_of_nonpos h]
  have h1 (x : ℝ) (hx : 2 ≤ |x|) : G x = x := by
    have h : 1 ≤ x ^ 2 - 1 := by
      rw [← sq_abs]
      nlinarith
    rw [hG]
    simp [Real.smoothTransition.one_of_one_le h]
  have h2 (x : ℝ) : |G x| ≤ |x| := by
    rw [hG, abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact mul_le_of_le_one_left (abs_nonneg _) (Real.smoothTransition.le_one _)
  have h3 (x : ℝ) : |G x - x| ≤ 2 := by
    rcases le_total 2 |x| with hx | hx
    · rw [h1 x hx, sub_self, abs_zero]
      norm_num
    · have h : G x - x = -((1 - Real.smoothTransition (x ^ 2 - 1)) * x) := by
        rw [hG]
        ring
      rw [h, abs_neg, abs_mul, abs_of_nonneg (sub_nonneg.2 (Real.smoothTransition.le_one _))]
      exact (mul_le_of_le_one_left (abs_nonneg _)
        (sub_le_self _ (Real.smoothTransition.nonneg _))).trans hx
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (-3 : ℝ)) (b := 3)).exists_bound_of_continuousOn
    (hGs.continuous_deriv (by simp)).continuousOn
  have h4 (x : ℝ) : |deriv G x| ≤ max B 1 := by
    rcases le_or_gt |x| 3 with hx | hx
    · exact (hB x (abs_le.1 hx)).trans (le_max_left _ _)
    · have h : G =ᶠ[nhds x] id := by
        filter_upwards [continuous_abs.continuousAt.eventually_const_lt hx] with y hy
        exact h1 y (by linarith)
      rw [h.deriv_eq, deriv_id, abs_one]
      exact le_max_right _ _
  have h5 (ε x : ℝ) (hε : 0 < ε) : ε * |x / ε| = |x| := by
    rw [abs_div, abs_of_pos hε, mul_div_cancel₀ _ hε.ne']
  refine ⟨max B 1, fun ε hε => ⟨fun x => ε * G (x / ε), contDiff_const.mul (hGs.comp (by fun_prop)),
    fun x hx => ?_, fun x => ?_, fun x => ?_, fun x => ?_⟩⟩
  · simp only [h0 _ ((abs_div x ε).trans_le (by rwa [abs_of_pos hε, div_le_one hε])), mul_zero]
  · have h6 : ε * G (x / ε) - x = ε * (G (x / ε) - x / ε) := by
      field_simp
    rw [h6, abs_mul, abs_of_pos hε, mul_comm]
    exact mul_le_mul_of_nonneg_right (h3 _) hε.le
  · rw [abs_mul, abs_of_pos hε, ← h5 ε x hε]
    exact mul_le_mul_of_nonneg_left (h2 _) hε.le
  · have h6 : HasDerivAt (fun x => ε * G (x / ε)) (ε * (deriv G (x / ε) * (1 / ε))) x :=
      (HasDerivAt.comp (h₂ := G) x (hGs.differentiable (by simp) _).hasDerivAt
        ((hasDerivAt_id' x).div_const ε)).const_mul ε
    rw [h6.deriv, mul_one_div, mul_div_cancel₀ _ hε.ne']
    exact h4 _

/-- The last step of the estimate with a weight. -/
private theorem le_of_massive_bounds {K ρ l v x y L₁ L₂ P c C₁ C₂ : ℝ} (hK : 1 ≤ K) (hρ : 1 ≤ ρ)
    (hl : 0 ≤ l) (hv : 0 ≤ v) (hx : 0 ≤ x) (hy : 0 ≤ y) (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂)
    (h3 : L₂ ≤ K * l + 4 * K * v) (h4 : L₁ ≤ (1 + |c|) * K * l + 4 * ((1 + |c|) * K) * v)
    (h5 : (ρ ^ 2 / (4 * K ^ 2) - C₁ ^ 2) * x ^ 2 ≤ L₁ ^ 2) (h6 : x ≤ K * v)
    (h7 : y ≤ 1 * x + 2 * (K / ρ) * v) (h8 : P ≤ C₂ * (L₂ + K * ρ * y)) :
    ρ * y + P ≤ (8 * (1 + |c|) + 2 * |C₁| + 2 + |C₂| * (4 + (8 * (1 + |c|) + 2 * |C₁| + 2))) *
      K ^ 3 * (l + v) := by
  have hK0 : 0 < K := zero_lt_one.trans_le hK
  have hρ0 : 0 < ρ := zero_lt_one.trans_le hρ
  have h9 : ρ * x ≤ 2 * K * (L₁ + |C₁| * x) := by
    refine le_of_sq_le_sq ?_ (by positivity)
    have h10 : (4 * K ^ 2) * ((ρ ^ 2 / (4 * K ^ 2) - C₁ ^ 2) * x ^ 2) =
        (ρ * x) ^ 2 - (4 * K ^ 2) * (|C₁| * x) ^ 2 := by
      rw [mul_pow |C₁|, sq_abs]
      field_simp
    have h11 := mul_le_mul_of_nonneg_left h5 (by positivity : 0 ≤ 4 * K ^ 2)
    have h12 : 0 ≤ 4 * K ^ 2 * (2 * L₁ * (|C₁| * x)) := by positivity
    rw [h10] at h11
    linarith [mul_pow (2 * K) (L₁ + |C₁| * x) 2, add_sq L₁ (|C₁| * x)]
  have h10 : ρ * y ≤ ρ * x + 2 * K * v := by
    have h11 := mul_le_mul_of_nonneg_left h7 hρ0.le
    have h12 : ρ * (1 * x + 2 * (K / ρ) * v) = ρ * x + 2 * K * v := by field_simp
    linarith
  set D := 8 * (1 + |c|) + 2 * |C₁| + 2 with hD
  have hK2 : K ≤ K ^ 2 := by nlinarith
  have hK3 : K ^ 2 ≤ K ^ 3 := pow_le_pow_right₀ hK (by norm_num)
  have hlv : 0 ≤ l + v := add_nonneg hl hv
  have hD0 : 0 ≤ D := by positivity
  have h11 : ρ * y ≤ D * (K ^ 2 * (l + v)) := by
    have h12 : L₁ + |C₁| * x ≤ K * ((1 + |c|) * l + 4 * (1 + |c|) * v + |C₁| * v) := by
      linarith [mul_le_mul_of_nonneg_left h6 (abs_nonneg C₁)]
    have h13 := mul_le_mul_of_nonneg_left h12 (by positivity : 0 ≤ 2 * K)
    have h14 := mul_le_mul_of_nonneg_right hK2 hv
    have h15 : 0 ≤ K ^ 2 * ((6 * (1 + |c|) + 2 * |C₁| + 2) * l) := by positivity
    rw [hD]
    linarith
  have h12 : L₂ + K * ρ * y ≤ (4 + D) * (K ^ 3 * (l + v)) := by
    have h13 := mul_le_mul_of_nonneg_left h11 hK0.le
    have h14 := mul_le_mul_of_nonneg_right (hK2.trans hK3) hlv
    have h15 := mul_nonneg hK0.le hl
    linarith
  have h13 : P ≤ |C₂| * ((4 + D) * (K ^ 3 * (l + v))) :=
    h8.trans ((mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)).trans
      (mul_le_mul_of_nonneg_left h12 (abs_nonneg _)))
  have h14 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hK3 hlv) hD0
  linarith

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}

variable [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)

include hu hu0

/-- The linearised equations on the product of a function and a variation. -/
theorem pathMean_pathHessian_smul_le_of_abs_le {A φ : ℝ → Y → ℍ[ℝ]} {f w : ℝ → Y → ℝ}
    {V : ℝ → Y → SpinorPair} {Ω : Set (ℝ × Y)} {b s : ℝ} (hs : s = 1 ∨ s = -1) (hb : 0 ≤ b)
    (hA : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => A p.1 p.2)
    (hφ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => φ p.1 p.2)
    (hf : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => f p.1 p.2)
    (hw : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => w p.1 p.2)
    (hV : IsTestField Ω V) (h : ∀ t y, (t, y) ∈ Ω → |f t y| ≤ |w t y| ∧
      ∀ i, |pathDeriv e f t y (unit i)| ≤ b) :
    pathMean e (pathHessian he u s A φ fun t y => f t y • V t y) ≤
      pathMean e (fun t y => w t y • pathHessian he u s A φ V t y) + 4 * b * pathMean e V := by
  have hL := IsTestField.pathHessian (he := he) hu hu0 hA hφ hV s
  have hwL : IsTestField Ω fun t y => w t y • pathHessian he u s A φ V t y :=
    hL.bilin (ContinuousLinearMap.lsmul ℝ ℝ).flip hw
  rw [← one_mul (pathMean e fun t y => w t y • pathHessian he u s A φ V t y)]
  refine hwL.pathMean_le_add he hV zero_le_one (by positivity) fun t y => ?_
  rw [pathHessian_smul (hf.mdifferentiableAt (by simp)) (hV.1.mdifferentiableAt (by simp))]
  by_cases hp : (t, y) ∈ Ω
  · obtain ⟨h1, h2⟩ := h t y hp
    have h3 : ‖pathGradient e f t y‖ ≤ 4 * b := by
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => ?_).trans
        (b := ∑ _ : Fin 4, b) (by simp))
      rw [norm_smul, norm_unit, mul_one]
      exact h2 i
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, norm_pathSymbol hs, one_mul]
    exact add_le_add (mul_le_mul_of_nonneg_right h1 (norm_nonneg _))
      (mul_le_mul_of_nonneg_right h3 (norm_nonneg _))
  · have h1 : V t y = 0 := by_contra fun h0 => hp (hV.2.2 (subset_tsupport _ h0))
    have h2 : pathHessian he u s A φ V t y = 0 :=
      by_contra fun h0 => hp (hL.2.2 (subset_tsupport _ h0))
    rw [h1, h2, ← symbolBilin_apply]
    simp

/-- The linearised equations on the product of a bounded function and a variation. -/
theorem pathMean_pathHessian_smul_le {A φ : ℝ → Y → ℍ[ℝ]} {f : ℝ → Y → ℝ}
    {V : ℝ → Y → SpinorPair} {Ω : Set (ℝ × Y)} {b s : ℝ} (hs : s = 1 ∨ s = -1) (hb : 0 ≤ b)
    (hA : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => A p.1 p.2)
    (hφ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => φ p.1 p.2)
    (hf : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => f p.1 p.2)
    (hV : IsTestField Ω V) (h : ∀ t y, (t, y) ∈ Ω → |f t y| ≤ b ∧
      ∀ i, |pathDeriv e f t y (unit i)| ≤ b) :
    pathMean e (pathHessian he u s A φ fun t y => f t y • V t y) ≤
      b * pathMean e (pathHessian he u s A φ V) + 4 * b * pathMean e V := by
  have hL := IsTestField.pathHessian (he := he) hu hu0 hA hφ hV s
  refine (pathMean_pathHessian_smul_le_of_abs_le hu hu0 hs hb hA hφ hf hf hV fun t y hp =>
    ⟨le_rfl, (h t y hp).2⟩).trans (add_le_add (pathMean_le_mul he hb hL fun t y => ?_) le_rfl)
  rw [norm_smul]
  rcases eq_or_ne (pathHessian he u s A φ V t y) 0 with h0 | h0
  · simp [h0]
  · exact mul_le_mul_of_nonneg_right (h t y (hL.2.2 (subset_tsupport _ h0))).1 (norm_nonneg _)

/-- **The estimate with a weight** where the spinor is large. -/
theorem IsMassiveWeight.exists_pathMeanOne_smul_le [T2Space Y] : ∃ (C : ℝ) (N : ℕ), ∀ (K ρ s : ℝ)
    (Ω : Set (ℝ × Y)) (A φ : ℝ → Y → ℍ[ℝ]) (w : ℝ → Y → ℝ) (V : ℝ → Y → SpinorPair), 1 ≤ K → 1 ≤ ρ →
      s = 1 ∨ s = -1 →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => A p.1 p.2) →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => φ p.1 p.2) →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × Y => w p.1 p.2) →
      (∀ t y, (t, y) ∈ Ω → ‖A t y‖ ≤ K * ρ ∧ ‖φ t y‖ ≤ K * ρ) →
      IsMassiveWeight he u Ω K ρ A φ w → IsTestField Ω V →
      ρ * pathMean e (fun t y => w t y • V t y) + pathMeanOne e (fun t y => w t y • V t y) ≤
        C * K ^ N * (pathMean e (fun t y => w t y • pathHessian he u s A φ V t y) +
          pathMean e V) := by
  obtain ⟨C₁, h1⟩ := exists_integral_massive_le (he := he) hu hu0
  obtain ⟨C₂, h2⟩ := VortexSurface.exists_pathMeanOne_le (he := he) hu hu0
  obtain ⟨c, hc⟩ := exists_truncation
  refine ⟨(8 * (1 + |c|) + 2 * |C₁| + 2) + |C₂| * (4 + (8 * (1 + |c|) + 2 * |C₁| + 2)), 3,
    fun K ρ s Ω A φ w V hK hρ hs hA hφ hw hAφ hm hV => ?_⟩
  have hK0 : 0 < K := zero_lt_one.trans_le hK
  have hρ0 : 0 < ρ := zero_lt_one.trans_le hρ
  obtain ⟨g, hg, hg0, hg1, hg2, hg3⟩ := hc (K / ρ) (by positivity)
  set η : ℝ → Y → ℝ := fun t y => g (w t y)
  have hη : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => η p.1 p.2 :=
    hg.contMDiff.comp hw
  have hηV : IsTestField Ω fun t y => η t y • V t y :=
    hV.bilin (ContinuousLinearMap.lsmul ℝ ℝ).flip hη
  have hwV : IsTestField Ω fun t y => w t y • V t y :=
    hV.bilin (ContinuousLinearMap.lsmul ℝ ℝ).flip hw
  set l := pathMean e (fun t y => w t y • pathHessian he u s A φ V t y)
  set v := pathMean e V
  have hl : 0 ≤ l := pathMean_nonneg _
  have hv : 0 ≤ v := pathMean_nonneg _
  -- the linearised equations on the products
  have h3 : pathMean e (pathHessian he u s A φ fun t y => w t y • V t y) ≤ l + 4 * K * v :=
    pathMean_pathHessian_smul_le_of_abs_le hu hu0 hs hK0.le hA hφ hw hw hV fun t y hp =>
      ⟨le_rfl, fun i => (hm.abs_le t y i hp).2⟩
  have h4 : pathMean e (pathHessian he u s A φ fun t y => η t y • V t y) ≤
      l + 4 * ((1 + |c|) * K) * v :=
    pathMean_pathHessian_smul_le_of_abs_le hu hu0 hs (by positivity) hA hφ hη hw hV fun t y hp => by
      refine ⟨hg2 _, fun i => ?_⟩
      rw [pathDeriv_comp (hw.mdifferentiableAt (by simp)) (hg.differentiable (by simp) _),
        fderiv_eq_smul_deriv, smul_eq_mul, abs_mul, mul_comm]
      exact mul_le_mul (((hg3 _).trans (le_abs_self c)).trans (by linarith))
        (hm.abs_le t y i hp).2 (abs_nonneg _) (by positivity)
  -- the estimate where the spinor is large
  have h5 : (ρ ^ 2 / (4 * K ^ 2) - C₁ ^ 2) * pathMean e (fun t y => η t y • V t y) ^ 2 ≤
      pathMean e (pathHessian he u s A φ fun t y => η t y • V t y) ^ 2 := by
    refine le_trans ?_ (h1 A φ _ s hA hφ ⟨hηV.1, hηV.2.1, Set.subset_univ _⟩ hs)
    rw [pathMean_sq, ← integral_const_mul]
    have hn := contMDiff_direction he u hu hu0
    refine integral_mono ((hηV.integrable_norm_sq he).const_mul _) (hηV.integrable_mul_norm_sq he
      (((hφ.continuous.norm.pow 2).sub (continuous_finsetSum _ fun k _ =>
        (contMDiff_spinorDeriv hn hA hφ (unit k)).continuous.norm)).sub
          (continuous_const.mul hφ.continuous.norm))) fun p => ?_
    rcases eq_or_ne (η p.1 p.2 • V p.1 p.2) 0 with h0 | h0
    · simp [h0]
    · refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have h6 : K ≤ ρ * |w p.1 p.2| := by
        by_contra h6
        refine h0 ?_
        rw [show η p.1 p.2 = 0 from hg0 _ ((le_div_iff₀' hρ0).2 (not_le.1 h6).le), zero_smul]
      obtain ⟨h7, h8⟩ := hm.le_norm p.1 p.2 (hηV.2.2 (subset_tsupport _ h0)) h6
      have h9 : ρ ^ 2 / (4 * K ^ 2) ≤ ‖φ p.1 p.2‖ ^ 2 / 4 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith [pow_le_pow_left₀ hρ0.le h7 2, mul_pow K ‖φ p.1 p.2‖ 2]
      nlinarith [sq_nonneg (‖φ p.1 p.2‖ / 2 - C₁)]
  have h6 : pathMean e (fun t y => η t y • V t y) ≤ K * v :=
    pathMean_le_mul he hK0.le hV fun t y => by
      rw [norm_smul]
      rcases eq_or_ne (V t y) 0 with h0 | h0
      · simp [h0]
      · exact mul_le_mul_of_nonneg_right ((hg2 _).trans
          (hm.abs_le t y 0 (hV.2.2 (subset_tsupport _ h0))).1) (norm_nonneg _)
  have h7 : pathMean e (fun t y => w t y • V t y) ≤
      1 * pathMean e (fun t y => η t y • V t y) + 2 * (K / ρ) * v :=
    hηV.pathMean_le_add he hV zero_le_one (by positivity) fun t y => by
      have h8 : w t y • V t y = η t y • V t y - (η t y - w t y) • V t y := by
        rw [sub_smul]
        abel
      rw [h8, one_mul]
      refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (hg1 _) (norm_nonneg _)
  have h8 := h2 (K * ρ) s Ω A φ _ (one_le_mul_of_one_le_of_one_le hK hρ) hs hA hφ hAφ hwV
  have h9 : l ≤ K * l := le_mul_of_one_le_left hl hK
  have h10 := mul_nonneg (abs_nonneg c) (mul_nonneg hK0.le hl)
  exact le_of_massive_bounds hK hρ hl hv (pathMean_nonneg _) (pathMean_nonneg _) (pathMean_nonneg _)
    (pathMean_nonneg _) (by linarith) (by linarith) h5 h6 h7 h8

/-- The estimate with a weight, in terms of the linearised equations without the weight. -/
theorem IsMassiveWeight.exists_pathMeanOne_le [T2Space Y] : ∃ (C : ℝ) (N : ℕ), ∀ (K ρ s : ℝ)
    (Ω : Set (ℝ × Y)) (A φ : ℝ → Y → ℍ[ℝ]) (w : ℝ → Y → ℝ) (V : ℝ → Y → SpinorPair), 1 ≤ K → 1 ≤ ρ →
      s = 1 ∨ s = -1 →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => A p.1 p.2) →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => φ p.1 p.2) →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × Y => w p.1 p.2) →
      (∀ t y, (t, y) ∈ Ω → ‖A t y‖ ≤ K * ρ ∧ ‖φ t y‖ ≤ K * ρ) →
      IsMassiveWeight he u Ω K ρ A φ w → IsTestField Ω V →
      ρ * pathMean e (fun t y => w t y • V t y) + pathMeanOne e (fun t y => w t y • V t y) ≤
        C * K ^ N * (pathMean e (pathHessian he u s A φ V) + pathMean e V) := by
  obtain ⟨C, N, h⟩ := exists_pathMeanOne_smul_le (he := he) hu hu0
  refine ⟨|C|, N + 1, fun K ρ s Ω A φ w V hK hρ hs hA hφ hw hAφ hm hV => ?_⟩
  have hL := IsTestField.pathHessian (he := he) hu hu0 hA hφ hV s
  have h1 : pathMean e (fun t y => w t y • pathHessian he u s A φ V t y) ≤
      K * pathMean e (pathHessian he u s A φ V) := by
    refine pathMean_le_mul he (by positivity) hL fun t y => ?_
    rw [norm_smul]
    rcases eq_or_ne (pathHessian he u s A φ V t y) 0 with h0 | h0
    · simp [h0]
    · exact mul_le_mul_of_nonneg_right (hm.abs_le t y 0 (hL.2.2 (subset_tsupport _ h0))).1
        (norm_nonneg _)
  have hv := pathMean_nonneg (e := e) V
  refine (h K ρ s Ω A φ w V hK hρ hs hA hφ hw hAφ hm hV).trans ?_
  rw [pow_succ, ← mul_assoc, mul_assoc (|C| * K ^ N)]
  refine mul_le_mul (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)) ?_
    (add_nonneg (pathMean_nonneg _) hv) (by positivity)
  rw [mul_add]
  exact add_le_add h1 (le_mul_of_one_le_left hv hK)

end SeibergWitten.VortexSurface
