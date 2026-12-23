import Canon.Lemmas.SurfaceSubgroups.GoodPants.Equidistribution
import Canon.Lemmas.SurfaceSubgroups.GoodPants.GoodPair

/-!
# A good cuff near every frame

Counting in balanced sets of parameter `2R` finds an element of the group which, read in a given
frame, is nearly diagonal with upper entry near `-e^R`. It is a good cuff, and it is diagonalised
by a frame near the given one.

## Main results

* `Hyperbolic.GoodPants.exists_goodCuff_near`: the cuff.
-/

open Complex Matrix MatrixGroups MeasureTheory Set Topology Filter
open scoped Pointwise Matrix.Norms.Elementwise

noncomputable section

namespace Hyperbolic.GoodPants

/-- The weight of matrices whose lower right entry is near `-N` and whose off-diagonal entries
are small against `N`, at the relative scale `θ`. -/
def closingTest (N θ : ℝ) (X : SL(2, ℂ)) : ℝ :=
  tent (‖X.1 1 1 + N‖ / (θ * N)) * tent (‖X.1 0 1‖ / (θ * N)) * tent (‖X.1 1 0‖ / (θ * N))

variable {R θ : ℝ} {X : SL(2, ℂ)}

/-- Where the weight is nonzero the matrix is balanced and nearly diagonal. -/
theorem closingTest_ne_zero (hθ : 0 < θ) (hθ' : θ ≤ 1 / 10) (hR : 20 ≤ θ * Real.exp R)
    (h : closingTest (Real.exp R) θ X ≠ 0) :
    X ∈ balanced (2 * R) 4 ∧ ‖X.1 1 1 + Real.exp R‖ ≤ θ * Real.exp R ∧
      ‖X.1 0 1‖ ≤ θ * Real.exp R ∧ ‖X.1 1 0‖ ≤ θ * Real.exp R ∧
      ‖X.1 0 0‖ ≤ θ * Real.exp R := by
  have hN := Real.exp_pos R
  set N := Real.exp R
  have hθN : 0 < θ * N := mul_pos hθ hN
  simp only [closingTest, ne_eq, mul_eq_zero, not_or] at h
  have key : ∀ x : ℝ, tent (x / (θ * N)) ≠ 0 → x ≤ θ * N := fun x hx => by
    have := (le_abs_self _).trans (abs_lt_one_of_tent_ne_zero hx).le
    rwa [div_le_one hθN] at this
  have h11 := key _ h.1.1
  have h01 := key _ h.1.2
  have h10 := key _ h.2
  have hn : ‖(N : ℂ)‖ = N := by rw [Complex.norm_real, Real.norm_of_nonneg hN.le]
  have hlo : N / 2 ≤ ‖X.1 1 1‖ := by
    have := norm_sub_norm_le (X.1 1 1 + (N : ℂ)) (X.1 1 1)
    rw [add_sub_cancel_left, hn] at this
    have h' := norm_le_norm_add_norm_sub' (N : ℂ) (X.1 1 1 + N)
    rw [hn, sub_add_cancel_right, norm_neg] at h'
    nlinarith
  have hhi : ‖X.1 1 1‖ ≤ 4 * N := by
    have := norm_le_add_norm_add (X.1 1 1) (N : ℂ)
    rw [hn] at this
    nlinarith
  have h00 : ‖X.1 0 0‖ ≤ θ * N := by
    have hdet : X.1 0 0 * X.1 1 1 = 1 + X.1 0 1 * X.1 1 0 := by
      have := X.2
      rw [Matrix.det_fin_two] at this
      linear_combination this
    refine le_of_mul_le_mul_right ?_ (show 0 < N / 2 by positivity)
    calc ‖X.1 0 0‖ * (N / 2) ≤ ‖X.1 0 0‖ * ‖X.1 1 1‖ := by gcongr
      _ = ‖1 + X.1 0 1 * X.1 1 0‖ := by rw [← norm_mul, hdet]
      _ ≤ 1 + θ * N * (θ * N) := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_one, norm_mul]
        gcongr
      _ ≤ θ * N * (N / 2) := by
        have h1 : θ * (θ * N * N) ≤ 1 / 10 * (θ * N * N) := by gcongr
        have h20 : 20 * 1 ≤ θ * N * N := by
          refine mul_le_mul hR ?_ zero_le_one hθN.le
          nlinarith
        nlinarith
  refine ⟨⟨fun i j => ?_, ?_⟩, h11, h01, h10, h00⟩
  · rw [show 2 * R / 2 = R by ring]
    fin_cases i <;> fin_cases j <;> simp <;> nlinarith
  · rw [show 2 * R / 2 = R by ring]
    exact le_trans (by linarith) hlo

/-- The weight is bounded by one. -/
theorem abs_closingTest_le_one (N θ : ℝ) (X : SL(2, ℂ)) : |closingTest N θ X| ≤ 1 := by
  rw [closingTest, abs_of_nonneg (mul_nonneg (mul_nonneg (tent_nonneg _) (tent_nonneg _))
    (tent_nonneg _))]
  exact mul_le_one₀ (mul_le_one₀ (tent_le_one _) (tent_nonneg _) (tent_le_one _)) (tent_nonneg _)
    (tent_le_one _)

/-- The weight is nonnegative. -/
theorem closingTest_nonneg (N θ : ℝ) (X : SL(2, ℂ)) : 0 ≤ closingTest N θ X :=
  mul_nonneg (mul_nonneg (tent_nonneg _) (tent_nonneg _)) (tent_nonneg _)

/-- The weight is continuous. -/
theorem continuous_closingTest (N θ : ℝ) : Continuous (closingTest N θ) := by
  have ht : Continuous tent := continuous_const.max (continuous_const.sub continuous_abs)
  exact ((ht.comp ((((continuous_entry 1 1).add continuous_const).norm).div_const _)).mul
    (ht.comp ((continuous_entry 0 1).norm.div_const _))).mul
    (ht.comp ((continuous_entry 1 0).norm.div_const _))

/-- A small translation on both sides moves the weight little. -/
theorem abs_closingTest_sub_le (hθ : 0 < θ) (hθ' : θ ≤ 1 / 10) (hR : 20 ≤ θ * Real.exp R)
    {w : ℝ} (hw : w ≤ 1) {x y : SL(2, ℂ)} (hx : x ∈ nearOne w) (hy : y ∈ nearOne w)
    (X : SL(2, ℂ)) :
    |closingTest (Real.exp R) θ (x * X * y) - closingTest (Real.exp R) θ X| ≤ 96 / θ * w := by
  have hN := Real.exp_pos R
  have hw0 : 0 ≤ w := (norm_nonneg _).trans (hx 0 0)
  have key : ∀ {x' y' Z : SL(2, ℂ)}, x' ∈ nearOne w → y' ∈ nearOne w →
      closingTest (Real.exp R) θ Z ≠ 0 →
      |closingTest (Real.exp R) θ (x' * Z * y') - closingTest (Real.exp R) θ Z| ≤ 96 / θ * w := by
    intro x' y' Z hx' hy' hZ
    have hb := (closingTest_ne_zero hθ hθ' hR hZ).1.1
    rw [show 2 * R / 2 = R by ring] at hb
    have hd := norm_mul_mul_sub_le hw hx' hy' hb
    have ht : ∀ a b : ℂ, ‖a - b‖ ≤ 32 * w * Real.exp R →
        |tent (‖a‖ / (θ * Real.exp R)) - tent (‖b‖ / (θ * Real.exp R))| ≤ 32 / θ * w := by
      intro a b h
      refine (abs_tent_sub_le _ _).trans ?_
      rw [← sub_div, abs_div, abs_of_pos (mul_pos hθ hN), div_le_iff₀ (mul_pos hθ hN)]
      refine ((abs_norm_sub_norm_le a b).trans h).trans_eq ?_
      field_simp
    have ht1 : ∀ x : ℝ, |tent x| ≤ 1 := fun x =>
      (abs_of_nonneg (tent_nonneg x)).trans_le (tent_le_one x)
    have e : ∀ i j, ‖(x' * Z * y').1 i j - Z.1 i j‖ ≤ 32 * w * Real.exp R := fun i j =>
      (hd i j).trans_eq (by ring)
    refine (abs_mul_mul_sub_le (ht1 _) (ht1 _) (ht1 _) (ht1 _)).trans ?_
    have t1 := ht ((x' * Z * y').1 1 1 + Real.exp R) (Z.1 1 1 + Real.exp R)
      (by rw [add_sub_add_right_eq_sub]; exact e 1 1)
    have t2 := ht _ _ (e 0 1)
    have t3 := ht _ _ (e 1 0)
    calc _ ≤ 32 / θ * w + 32 / θ * w + 32 / θ * w := add_le_add (add_le_add t1 t2) t3
      _ = _ := by ring
  by_cases hX : closingTest (Real.exp R) θ X = 0
  · by_cases hY : closingTest (Real.exp R) θ (x * X * y) = 0
    · rw [hX, hY, sub_zero, abs_zero]; positivity
    · have := key (inv_mem_nearOne hx) (inv_mem_nearOne hy) hY
      rwa [show x⁻¹ * (x * X * y) * y⁻¹ = X by group, abs_sub_comm] at this
  · exact key hx hy hX

/-- A nearly diagonal matrix is diagonalised by a matrix near one. -/
theorem exists_diagonalizer_near {M : SL(2, ℂ)} (hθ : 0 < θ) (hθ' : θ ≤ 1 / 100)
    (hR : 10 ≤ R) (h00 : ‖M.1 0 0 + Real.exp R‖ ≤ θ * Real.exp R)
    (h01 : ‖M.1 0 1‖ ≤ θ * Real.exp R) (h10 : ‖M.1 1 0‖ ≤ θ * Real.exp R)
    (h11 : ‖M.1 1 1‖ ≤ θ * Real.exp R) :
    ‖scaledTrace R M - 1‖ ≤ 2 * θ ∧ ∃ k ∈ nearOne (10 * θ),
      (k⁻¹ * M * k).1 = !![-eigen (negTrace M), 0; 0, -(eigen (negTrace M))⁻¹] := by
  have h11' : 11 ≤ Real.exp R := le_trans (by linarith) (Real.add_one_le_exp R)
  have hN := Real.exp_pos R
  set N := Real.exp R with hNdef
  have hn : ‖(N : ℂ)‖ = N := by rw [Complex.norm_real, Real.norm_of_nonneg hN.le]
  have hNc : (N : ℂ) ≠ 0 := ofReal_ne_zero.2 hN.ne'
  have htr : ‖scaledTrace R M - 1‖ ≤ 2 * θ := by
    have e : scaledTrace R M - 1 = -((M.1 0 0 + N) + M.1 1 1) / N := by
      rw [scaledTrace, negTrace, ← hNdef]; field_simp; ring
    rw [e, norm_div, norm_neg, hn, div_le_iff₀ hN]
    exact (norm_add_le _ _).trans (by linarith)
  refine ⟨htr, ?_⟩
  have hu := negTrace_eq_mul_scaledTrace R M
  obtain ⟨llo, -⟩ := norm_eigen_bounds hR (htr.trans (by linarith : 2 * θ ≤ 1 / 3))
  rw [← hu, ← hNdef] at llo
  set l := eigen (negTrace M) with hl
  have hu0 : negTrace M ≠ 0 := by
    rw [hu]; exact (ne_zero_and_sq_ne_four hR (htr.trans (by linarith))).1
  have hl0 : l ≠ 0 := eigen_ne_zero hu0
  have hlin : ‖l⁻¹‖ ≤ 1 := by
    rw [norm_inv]; exact inv_le_one_of_one_le₀ (by linarith)
  have hd1 : N / 4 ≤ ‖-l - M.1 1 1‖ := by
    have := norm_sub_norm_le l (-M.1 1 1)
    rw [sub_neg_eq_add, norm_neg] at this
    rw [show -l - M.1 1 1 = -(l + M.1 1 1) by ring, norm_neg]
    nlinarith
  have hd2 : N / 2 ≤ ‖-l⁻¹ - M.1 0 0‖ := by
    have h1 := norm_le_norm_add_norm_sub' (N : ℂ) (M.1 0 0 + N)
    rw [hn, sub_add_cancel_right, norm_neg] at h1
    have h2 := norm_sub_norm_le (M.1 0 0) (-l⁻¹)
    rw [sub_neg_eq_add, norm_neg] at h2
    rw [show -l⁻¹ - M.1 0 0 = -(M.1 0 0 + l⁻¹) by ring, norm_neg]
    nlinarith
  set x := M.1 1 0 / (-l - M.1 1 1) with hx
  set y := M.1 0 1 / (-l⁻¹ - M.1 0 0) with hy
  have hxd : -l - M.1 1 1 ≠ 0 := norm_pos_iff.1 (by linarith)
  have hyd : -l⁻¹ - M.1 0 0 ≠ 0 := norm_pos_iff.1 (by linarith)
  have hxb : ‖x‖ ≤ 4 * θ := by
    rw [hx, norm_div, div_le_iff₀ (norm_pos_iff.2 hxd)]
    nlinarith
  have hyb : ‖y‖ ≤ 2 * θ := by
    rw [hy, norm_div, div_le_iff₀ (norm_pos_iff.2 hyd)]
    nlinarith
  have hxy : ‖x * y‖ ≤ 8 * θ ^ 2 := by
    rw [norm_mul]
    calc ‖x‖ * ‖y‖ ≤ (4 * θ) * (2 * θ) := by gcongr
      _ = _ := by ring
  have hD : 1 / 2 ≤ ‖1 - x * y‖ := by
    have := norm_sub_norm_le (1 : ℂ) (x * y)
    rw [norm_one] at this
    nlinarith
  have hD0 : 1 - x * y ≠ 0 := norm_pos_iff.1 (by linarith)
  let k : SL(2, ℂ) := ⟨!![1 / (1 - x * y), y; x / (1 - x * y), 1], by
    rw [det_fin_two_of]; field_simp⟩
  have hk : k.1 = !![1 / (1 - x * y), y; x / (1 - x * y), 1] := rfl
  refine ⟨k, fun i j => ?_, ?_⟩
  · rw [hk]
    fin_cases i <;> fin_cases j <;> simp
    · rw [show (1 - x * y)⁻¹ - 1 = x * y / (1 - x * y) by field_simp; ring, norm_div,
        div_le_iff₀ (norm_pos_iff.2 hD0)]
      nlinarith
    · linarith
    · rw [div_le_iff₀ (norm_pos_iff.2 hD0)]
      nlinarith
    · positivity
  have hdet : M.1 0 0 * M.1 1 1 - M.1 0 1 * M.1 1 0 = 1 := by rw [← Matrix.det_fin_two, M.2]
  have hsum : l + l⁻¹ = -(M.1 0 0 + M.1 1 1) := by
    rw [hl, eigen_add_inv hu0, negTrace]
  have hll := mul_inv_cancel₀ hl0
  have ex : x * (-l - M.1 1 1) = M.1 1 0 := div_mul_cancel₀ _ hxd
  have ey : y * (-l⁻¹ - M.1 0 0) = M.1 0 1 := div_mul_cancel₀ _ hyd
  have c1 : M.1 0 0 + M.1 0 1 * x = -l := by
    refine mul_right_cancel₀ hxd ?_
    linear_combination M.1 0 1 * ex - hdet - l * hsum + hll
  have c2 : M.1 1 0 * y + M.1 1 1 = -l⁻¹ := by
    refine mul_right_cancel₀ hyd ?_
    linear_combination M.1 1 0 * ey - hdet - l⁻¹ * hsum + hll
  have hMk : M.1 * k.1 = k.1 * !![-l, 0; 0, -l⁻¹] := by
    rw [hk]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    · field_simp
      linear_combination c1
    · linear_combination -ey
    · field_simp
      linear_combination -ex
    · linear_combination c2
  calc (k⁻¹ * M * k).1 = (k⁻¹).1 * (M.1 * k.1) := by
        rw [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_mul, Matrix.mul_assoc]
    _ = _ := by
      rw [hMk, ← Matrix.mul_assoc, ← SpecialLinearGroup.coe_mul, inv_mul_cancel,
        SpecialLinearGroup.coe_one, Matrix.one_mul]

variable {Γ : Subgroup SL(2, ℂ)} [MeasurableSpace SL(2, ℂ)] [BorelSpace SL(2, ℂ)]
  {μ : Measure SL(2, ℂ)} [μ.IsHaarMeasure]

/-- The integral of the weight is a definite fraction of the balanced volume. -/
theorem exists_le_integral_closingTest (hθ : 0 < θ) (hθ' : θ ≤ 1 / 10) {C₁ : ℝ} (hC₁ : 5000 ≤ C₁) :
    ∃ k > (0 : ℝ), ∀ R, 20 ≤ θ * Real.exp R → 0 ≤ R →
      k * μ.real (balanced (2 * R) C₁) ≤ ∫ X, closingTest (Real.exp R) θ X ∂μ := by
  set η := min 1 (θ / 64) with hη
  have hη0 : 0 < η := lt_min one_pos (by positivity)
  obtain ⟨M, hM⟩ := exists_measure_le μ (show 1 ≤ C₁ by linarith) hη0
  refine ⟨1 / (8 * ((M : ℝ) + 1)), by positivity, fun R hR hR0 => ?_⟩
  have hN := Real.exp_pos R
  have hN1 : 1 ≤ Real.exp R := Real.one_le_exp hR0
  set N := Real.exp R with hNdef
  have hn : ‖(N : ℂ)‖ = N := by rw [Complex.norm_real, Real.norm_of_nonneg hN.le]
  have hNc : (N : ℂ) ≠ 0 := ofReal_ne_zero.2 hN.ne'
  let X₀ : SL(2, ℂ) := ⟨!![-(N : ℂ)⁻¹, 0; 0, -(N : ℂ)], by simp [det_fin_two_of, hNc]⟩
  have hX₀ : X₀.1 = !![-(N : ℂ)⁻¹, 0; 0, -(N : ℂ)] := rfl
  have hb4 : ∀ i j, ‖X₀.1 i j‖ ≤ 4 * N := fun i j => by
    rw [hX₀]
    fin_cases i <;> fin_cases j <;> simp [abs_of_pos hN] <;>
      first
      | positivity
      | linarith [inv_le_one_of_one_le₀ hN1]
  have hX₀b : X₀ ∈ balanced (2 * R) C₁ := by
    refine ⟨fun i j => ?_, ?_⟩ <;> rw [show 2 * R / 2 = R by ring]
    · exact (hb4 i j).trans (mul_le_mul_of_nonneg_right (by linarith) hN.le)
    · rw [hX₀]
      simp [abs_of_pos hN]
      exact div_le_self hN.le (by linarith)
  set U := nearOne η * {X₀} * nearOne η
  have hU : IsCompact U := ((isCompact_nearOne η).mul isCompact_singleton).mul (isCompact_nearOne η)
  have hUle : ∀ Y ∈ U, 1 / 8 ≤ closingTest N θ Y := by
    rintro _ ⟨_, ⟨x, hx, _, rfl, rfl⟩, y, hy, rfl⟩
    have hd := norm_mul_mul_sub_le (min_le_left _ _) hx hy hb4
    have hs : ∀ i j, ‖(x * X₀ * y).1 i j - X₀.1 i j‖ ≤ θ / 2 * N := fun i j => by
      refine (hd i j).trans ?_
      have : η ≤ θ / 64 := min_le_right _ _
      nlinarith
    have ht : ∀ z : ℂ, ‖z‖ ≤ θ / 2 * N → 1 / 2 ≤ tent (‖z‖ / (θ * N)) := fun z hz => by
      have h1 : ‖z‖ / (θ * N) ≤ 1 / 2 := by
        rw [div_le_iff₀ (by positivity)]; linarith
      rw [tent, abs_of_nonneg (by positivity)]
      exact le_max_of_le_right (by linarith)
    have e : ∀ {i j}, i ≠ j → X₀.1 i j = 0 := fun {i j} h => by
      rw [hX₀]; fin_cases i <;> fin_cases j <;> simp at h ⊢
    have t1 := ht ((x * X₀ * y).1 1 1 + N) (by simpa [hX₀] using hs 1 1)
    have t2 := ht ((x * X₀ * y).1 0 1) (by simpa [hX₀] using hs 0 1)
    have t3 := ht ((x * X₀ * y).1 1 0) (by simpa [hX₀] using hs 1 0)
    calc (1 : ℝ) / 8 = 1 / 2 * (1 / 2) * (1 / 2) := by norm_num
      _ ≤ _ := by
        unfold closingTest
        gcongr
  have hint : Integrable (closingTest N θ) μ :=
    IntegrableOn.integrable_of_forall_notMem_eq_zero (s := balanced (2 * R) 4)
      (Measure.integrableOn_of_bounded (M := 1) (isCompact_balanced _ _).measure_lt_top.ne
        (continuous_closingTest N θ).measurable.aestronglyMeasurable
        (Filter.Eventually.of_forall fun Y => by
          rw [Real.norm_eq_abs]; exact abs_closingTest_le_one N θ Y))
      fun Y hY => by_contra fun h => hY (closingTest_ne_zero hθ hθ' hR h).1
  have hlow : μ.real U * (1 / 8) ≤ ∫ X, closingTest N θ X ∂μ := by
    have := integral_mono ((integrable_indicator_iff hU.measurableSet).2
      (integrableOn_const hU.measure_lt_top.ne)) hint fun Y => show
        U.indicator (fun _ => (1 / 8 : ℝ)) Y ≤ closingTest N θ Y by
      by_cases hY : Y ∈ U
      · rw [indicator_of_mem hY]; exact hUle Y hY
      · rw [indicator_of_notMem hY]; exact closingTest_nonneg N θ Y
    rwa [integral_indicator_const _ hU.measurableSet, smul_eq_mul] at this
  have hvol : μ.real (balanced (2 * R) C₁) ≤ M * μ.real U := by
    rw [Measure.real, Measure.real, ← ENNReal.toReal_natCast, ← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono
      (ENNReal.mul_ne_top (ENNReal.natCast_ne_top M) hU.measure_lt_top.ne) (hM _ X₀ hX₀b)
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
  nlinarith [measureReal_nonneg (μ := μ) (s := U)]

/-- **A good cuff near every frame.** -/
theorem exists_goodCuff_near [DiscreteTopology Γ] [CompactSpace (SL(2, ℂ) ⧸ Γ)]
    (hdec : HasCorrelationDecay μ Γ) {ρ η : ℝ} (hρ : 0 < ρ) (hη : 0 < η) :
    ∃ R₀, ∀ R ≥ R₀, ∀ g₀ : SL(2, ℂ), ∃ a ∈ Γ, ‖scaledTrace R a - 1‖ ≤ ρ ∧
      ∃ h : SL(2, ℂ), (h⁻¹ * a * h).1 =
          !![-eigen (negTrace a), 0; 0, -(eigen (negTrace a))⁻¹] ∧
        h⁻¹ * g₀ ∈ nearOne η := by
  set θ := min (1 / 100) (min (ρ / 2) (η / 10))
  have hθ : 0 < θ := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hθ1 : θ ≤ 1 / 100 := min_le_left _ _
  obtain ⟨c, hc, q, hq, hA⟩ := exists_count_balanced hdec
  obtain ⟨C, C₁, R₁, -, hA⟩ := hA 4 (by norm_num)
  obtain ⟨k, hk, hI⟩ := exists_le_integral_closingTest (μ := μ) (C₁ := max C₁ 5000) hθ
    (hθ1.trans (by norm_num)) (le_max_right _ _)
  obtain ⟨R₂, hR₂⟩ := eventually_atTop.1
    ((((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 (2 * q) (by positivity)).const_mul
      (max C 0 * (96 / θ + 1))).eventually_le_const (u := c * k / 2)
        (by simpa using (by positivity : 0 < c * k / 2))).and
    (Real.tendsto_exp_atTop.eventually_ge_atTop (20 / θ)))
  refine ⟨max (max R₁ 10) R₂, fun R hR g₀ => ?_⟩
  simp only [max_le_iff, ge_iff_le] at hR
  obtain ⟨⟨hR₁, hR10⟩, hR₂'⟩ := hR
  obtain ⟨hs, hs20⟩ := hR₂ R hR₂'
  rw [Real.rpow_zero, one_mul, show -(2 * q) * R = -(q * (2 * R)) by ring] at hs
  rw [div_le_iff₀ hθ, mul_comm] at hs20
  set N := Real.exp R
  have hcount := hA (2 * R) (by linarith) (g₀ * flip) (g₀ * flip) (96 / θ) (closingTest N θ)
    (by positivity) (continuous_closingTest N θ).measurable (abs_closingTest_le_one N θ)
    (fun X hX => (closingTest_ne_zero hθ (hθ1.trans (by norm_num)) hs20 hX).1)
    (fun w hw x hx y hy X =>
      abs_closingTest_sub_le hθ (hθ1.trans (by norm_num)) hs20 hw.2 hx hy X)
  have hV : (0 : ℝ) < μ.real (balanced (2 * R) (max C₁ 5000)) :=
    (measure_balanced_pos μ (by linarith)).trans_le (measureReal_balanced_le (le_max_right _ _))
  have hlow := mul_le_mul_of_nonneg_left (hI R hs20 (by linarith)) hc.le
  have herr : C * (96 / θ + 1) * Real.exp (-(q * (2 * R))) * μ.real (balanced (2 * R) C₁) ≤
      c * k / 2 * μ.real (balanced (2 * R) (max C₁ 5000)) :=
    calc _ ≤ max C 0 * (96 / θ + 1) * Real.exp (-(q * (2 * R))) *
          μ.real (balanced (2 * R) C₁) := by gcongr; exact le_max_left _ _
      _ ≤ _ := mul_le_mul hs (measureReal_balanced_le (le_max_left _ _)) measureReal_nonneg
          (by positivity)
  have hne : (∑' γ : Γ, closingTest N θ ((g₀ * flip)⁻¹ * γ * (g₀ * flip))) ≠ 0 := fun h => by
    rw [h] at hcount
    have := (abs_le.1 hcount).1
    have : 0 < c * k / 2 * μ.real (balanced (2 * R) (max C₁ 5000)) := by positivity
    linarith
  obtain ⟨γ, hγ⟩ : ∃ γ : Γ, closingTest N θ ((g₀ * flip)⁻¹ * γ * (g₀ * flip)) ≠ 0 := by
    by_contra! h
    exact hne (by simp only [h, tsum_zero])
  obtain ⟨-, e11, e01, e10, e00⟩ := closingTest_ne_zero hθ (hθ1.trans (by norm_num)) hs20 hγ
  set M := g₀⁻¹ * (γ : SL(2, ℂ)) * g₀ with hM
  set X := (g₀ * flip)⁻¹ * (γ : SL(2, ℂ)) * (g₀ * flip) with hX
  have hXM : X.1 = !![M.1 1 1, -M.1 1 0; -M.1 0 1, M.1 0 0] := by
    rw [hX, show (g₀ * flip)⁻¹ * (γ : SL(2, ℂ)) * (g₀ * flip) = flip⁻¹ * M * flip by
      rw [hM]; group]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [coe_flip, SpecialLinearGroup.coe_inv, adjugate_fin_two, Matrix.mul_apply,
        Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  rw [hXM] at e11 e01 e10 e00
  simp [-Complex.ofReal_exp] at e11 e01 e10 e00
  obtain ⟨htr, k', hk', hdiag⟩ := exists_diagonalizer_near hθ hθ1 hR10 e11 e10 e01 e00
  have hneg : negTrace M = negTrace (γ : SL(2, ℂ)) := negTrace_conj' g₀ _
  refine ⟨γ, γ.2, ?_, g₀ * k', ?_, ?_⟩
  · rw [scaledTrace, ← hneg]
    have := (min_le_right _ _ : θ ≤ _).trans (min_le_left _ _)
    exact htr.trans (by linarith)
  · rw [show (g₀ * k')⁻¹ * (γ : SL(2, ℂ)) * (g₀ * k') = k'⁻¹ * M * k' by rw [hM]; group, hdiag,
      hneg]
  · rw [show (g₀ * k')⁻¹ * g₀ = k'⁻¹ by group]
    refine fun i j => (inv_mem_nearOne hk' i j).trans ?_
    have := (min_le_right _ _ : θ ≤ _).trans (min_le_right _ _)
    linarith

end Hyperbolic.GoodPants
