import Canon.Lemmas.SurfaceSubgroups.GoodPants.CountBalanced
import Canon.Lemmas.SurfaceSubgroups.GoodPants.Trace
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Feet of good pairs in a window of the axis

The test function of a recentred matrix is a weight of the foot coordinate times weights of the two
traces. It lives on balanced matrices and is Lipschitz under two-sided translations uniformly in
`R`, so its sum over a lattice is its integral up to an exponentially small error. The integral
does not change when the weight of the foot is rotated or scaled, and it is a definite fraction of
the volume of the balanced matrices.

## Main results

* `Hyperbolic.GoodPants.exists_window_count`: the count of feet in a window.
* `Hyperbolic.GoodPants.footIntegral_exp_mul`: invariance of the integral along the axis.
* `Hyperbolic.GoodPants.exists_le_footIntegral`: the lower bound for the integral.
-/

open Complex Matrix MatrixGroups MeasureTheory Set Topology
open scoped Pointwise Matrix.Norms.Elementwise

noncomputable section

namespace Hyperbolic.GoodPants

/-- The weight of a recentred matrix: `φ` at the foot coordinate times `χ` at the two scaled
traces, for a first cuff of negated trace `e^R v`. -/
def footTest (R : ℝ) (v : ℂ) (χ φ : ℂ → ℝ) (X : SL(2, ℂ)) : ℝ :=
  φ (footCoord R v X) * χ (scaledTrace₂ R X) *
    χ (scaledTrace₃ R (eigen ((Real.exp R : ℝ) * v)) X)

/-- The test function is measurable. -/
theorem measurable_footTest [MeasurableSpace SL(2, ℂ)] [BorelSpace SL(2, ℂ)] {R : ℝ} {v : ℂ}
    {χ φ : ℂ → ℝ} (hχ : Measurable χ) (hφ : Measurable φ) :
    Measurable (footTest R v χ φ) := by
  have he : ∀ i j : Fin 2, Measurable fun X : SL(2, ℂ) => X.1 i j := fun i j =>
    (continuous_entry i j).measurable
  have h2 : Measurable (scaledTrace₂ R) :=
    (((he 0 0).mul_const _).add ((he 1 1).mul_const _)).neg
  have h3 : Measurable (scaledTrace₃ R (eigen ((Real.exp R : ℝ) * v))) :=
    ((he 0 0).mul_const _).add ((he 1 1).mul_const _)
  have hsqrt : Measurable Complex.sqrt := measurable_id.pow_const _
  have hq : Measurable (footCoord R v) := by
    refine (he 0 1).div ?_
    unfold offDiag markov
    exact ((hsqrt.comp (by fun_prop)).neg).div_const _
  exact ((hφ.comp hq).mul (hχ.comp h2)).mul (hχ.comp h3)

/-- Where the test function is nonzero the matrix is balanced, its scaled traces are within `1/8`
of one and its foot coordinate is bounded. -/
theorem footTest_ne_zero {R : ℝ} {v : ℂ} {χ φ : ℂ → ℝ} {X : SL(2, ℂ)} (hR : 10 ≤ R)
    (hv : ‖v - 1‖ ≤ 1 / 4) (hφ : ∀ z, φ z ≠ 0 → 1 / 10 ≤ ‖z‖ ∧ ‖z‖ ≤ 10)
    (hχ : ∀ z, χ z ≠ 0 → ‖z - 1‖ ≤ 1 / 8) (h : footTest R v χ φ X ≠ 0) :
    X ∈ balanced R 4000 ∧ ‖scaledTrace₂ R X - 1‖ ≤ 1 / 8 ∧
      ‖scaledTrace₃ R (eigen ((Real.exp R : ℝ) * v)) X - 1‖ ≤ 1 / 8 := by
  simp only [footTest, ne_eq, mul_eq_zero, not_or] at h
  have h2 := hχ _ h.1.2
  have h3 := hχ _ h.2
  obtain ⟨hle, hge⟩ := norm_entry_le hR hv (h2.trans (by norm_num)) (h3.trans (by norm_num))
    (hφ _ h.1.1).1 (hφ _ h.1.1).2
  exact ⟨⟨hle, le_trans (by linarith [Real.exp_pos (R / 2)]) hge⟩, h2, h3⟩

/-- A product of three numbers in `[-1, 1]` moves by at most the sum of the movements. -/
theorem abs_mul_mul_sub_le {a b c a' b' c' : ℝ} (hb : |b| ≤ 1) (hc : |c| ≤ 1) (ha' : |a'| ≤ 1)
    (hb' : |b'| ≤ 1) :
    |a * b * c - a' * b' * c'| ≤ |a - a'| + |b - b'| + |c - c'| := by
  rw [show a * b * c - a' * b' * c' = (a - a') * b * c + a' * (b - b') * c + a' * b' * (c - c')
    by ring]
  refine (abs_add_three _ _ _).trans ?_
  simp only [abs_mul]
  have := mul_le_mul (mul_le_mul_of_nonneg_left hb (abs_nonneg (a - a'))) hc (abs_nonneg c)
    (by positivity)
  have := mul_le_mul (mul_le_mul_of_nonneg_right ha' (abs_nonneg (b - b'))) hc (abs_nonneg c)
    (by positivity)
  have := mul_le_mul_of_nonneg_right (mul_le_mul ha' hb' (abs_nonneg _) zero_le_one)
    (abs_nonneg (c - c'))
  linarith

/-- The scaled traces are Lipschitz in the diagonal entries at the scale `e^(R / 2)`. -/
theorem norm_scaledTrace_sub_le {R : ℝ} {v : ℂ} (hR : 10 ≤ R) (hv : ‖v - 1‖ ≤ 1 / 3)
    (X Y : SL(2, ℂ)) :
    ‖scaledTrace₂ R X - scaledTrace₂ R Y‖ ≤
        (‖X.1 0 0 - Y.1 0 0‖ + ‖X.1 1 1 - Y.1 1 1‖) / Real.exp (R / 2) ∧
      ‖scaledTrace₃ R (eigen ((Real.exp R : ℝ) * v)) X -
          scaledTrace₃ R (eigen ((Real.exp R : ℝ) * v)) Y‖ ≤
        2 * (‖X.1 0 0 - Y.1 0 0‖ + ‖X.1 1 1 - Y.1 1 1‖) / Real.exp (R / 2) := by
  obtain ⟨llo, lhi, -, -⟩ := norm_eigen_bounds hR hv
  have h11 : 11 ≤ Real.exp R := le_trans (by linarith) (Real.add_one_le_exp R)
  have hN3 : Real.exp (-(3 * R / 2)) = (Real.exp R * Real.exp (R / 2))⁻¹ := by
    rw [← Real.exp_add, ← Real.exp_neg]; ring_nf
  have hN1 : Real.exp (-(R / 2)) = (Real.exp (R / 2))⁻¹ := by rw [← Real.exp_neg]
  have hN := Real.exp_pos (R / 2)
  set N := Real.exp (R / 2)
  set l := eigen ((Real.exp R : ℝ) * v)
  set a := X.1 0 0 - Y.1 0 0 with ha
  set d := X.1 1 1 - Y.1 1 1 with hd
  have e2 : scaledTrace₂ R X - scaledTrace₂ R Y =
      -(a * (Real.exp (-(3 * R / 2)) : ℝ) + d * (Real.exp (-(R / 2)) : ℝ)) := by
    simp only [scaledTrace₂, ha, hd]; ring
  have e3 : scaledTrace₃ R l X - scaledTrace₃ R l Y =
      a * (l * (Real.exp (-(3 * R / 2)) : ℝ)) + d * (l⁻¹ * (Real.exp (-(R / 2)) : ℝ)) := by
    simp only [scaledTrace₃, ha, hd]; ring
  have hn : ∀ x : ℝ, 0 ≤ x → ‖(x : ℂ)‖ = x := fun x hx => by
    rw [Complex.norm_real, Real.norm_of_nonneg hx]
  have hlinv : ‖l⁻¹‖ ≤ 2 := by
    rw [norm_inv]
    refine (inv_le_comm₀ (by linarith) (by norm_num)).2 ?_
    linarith
  constructor
  · rw [e2, norm_neg, hN3, hN1, add_div]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul, hn _ (by positivity), ← div_eq_mul_inv]
      exact div_le_div_of_nonneg_left (norm_nonneg _) hN (le_mul_of_one_le_left hN.le (by linarith))
    · rw [norm_mul, hn _ (by positivity), ← div_eq_mul_inv]
  · rw [e3, hN3, hN1, mul_add, add_div]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul, norm_mul, hn _ (by positivity)]
      calc ‖a‖ * (‖l‖ * (Real.exp R * N)⁻¹) ≤ ‖a‖ * (2 * Real.exp R * (Real.exp R * N)⁻¹) := by
            gcongr
        _ = 2 * ‖a‖ / N := by field_simp
    · rw [norm_mul, norm_mul, hn _ (by positivity)]
      calc ‖d‖ * (‖l⁻¹‖ * N⁻¹) ≤ ‖d‖ * (2 * N⁻¹) := by gcongr
        _ = 2 * ‖d‖ / N := by ring

/-- A balanced matrix translated on both sides by elements within `w` of one: the scaled traces
move by `O(w)`, and so does the foot coordinate while the traces are near one. -/
theorem translate_bounds {R w : ℝ} {v : ℂ} {x y X : SL(2, ℂ)} (hR : 10 ≤ R)
    (hv : ‖v - 1‖ ≤ 1 / 4) (hw : w ≤ 1) (hx : x ∈ nearOne w) (hy : y ∈ nearOne w)
    (hX : X ∈ balanced R 4000)
    (h₂ : ‖scaledTrace₂ R X - 1‖ ≤ 1 / 8)
    (h₃ : ‖scaledTrace₃ R (eigen ((Real.exp R : ℝ) * v)) X - 1‖ ≤ 1 / 8)
    (hsmall : 10 ^ 7 * w ≤ 1) :
    ‖scaledTrace₂ R (x * X * y) - scaledTrace₂ R X‖ ≤ 10 ^ 6 * w ∧
      ‖scaledTrace₃ R (eigen ((Real.exp R : ℝ) * v)) (x * X * y) -
          scaledTrace₃ R (eigen ((Real.exp R : ℝ) * v)) X‖ ≤ 10 ^ 6 * w ∧
      ‖footCoord R v (x * X * y) - footCoord R v X‖ ≤ 10 ^ 14 * w := by
  have hN := Real.exp_pos (R / 2)
  have hd := norm_mul_mul_sub_le hw hx hy hX.1
  obtain ⟨t2, t3⟩ := norm_scaledTrace_sub_le hR (hv.trans (by norm_num)) (x * X * y) X
  have hw0 : 0 ≤ w := (norm_nonneg _).trans (hx 0 0)
  have hs : ‖(x * X * y).1 0 0 - X.1 0 0‖ + ‖(x * X * y).1 1 1 - X.1 1 1‖ ≤
      64000 * w * Real.exp (R / 2) := by linarith [hd 0 0, hd 1 1]
  have b2 : ‖scaledTrace₂ R (x * X * y) - scaledTrace₂ R X‖ ≤ 10 ^ 6 * w := by
    refine t2.trans ?_
    rw [div_le_iff₀ hN]
    nlinarith [mul_nonneg hw0 hN.le]
  have b3 : ‖scaledTrace₃ R (eigen ((Real.exp R : ℝ) * v)) (x * X * y) -
      scaledTrace₃ R (eigen ((Real.exp R : ℝ) * v)) X‖ ≤ 10 ^ 6 * w := by
    refine t3.trans ?_
    rw [div_le_iff₀ hN]
    nlinarith [mul_nonneg hw0 hN.le]
  refine ⟨b2, b3, ?_⟩
  have h2' : ‖scaledTrace₂ R (x * X * y) - 1‖ ≤ 1 / 4 :=
    (norm_sub_le_norm_sub_add_norm_sub _ (scaledTrace₂ R X) _).trans (by linarith)
  have h3' : ‖scaledTrace₃ R (eigen ((Real.exp R : ℝ) * v)) (x * X * y) - 1‖ ≤ 1 / 4 :=
    (norm_sub_le_norm_sub_add_norm_sub _ (scaledTrace₃ R (eigen ((Real.exp R : ℝ) * v)) X) _).trans
      (by linarith)
  refine (norm_footCoord_sub_le hR hv (hX.1 0 1) h2' h3' (h₂.trans (by norm_num))
    (h₃.trans (by norm_num))).trans ?_
  have h01 : 20 / Real.exp (R / 2) * ‖(x * X * y).1 0 1 - X.1 0 1‖ ≤ 640000 * w := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hN]
    nlinarith [hd 0 1]
  nlinarith

/-- The test function is Lipschitz under two-sided translations, uniformly in `R`. -/
theorem abs_footTest_sub_le {R w L : ℝ} {v : ℂ} {χ φ : ℂ → ℝ} (hR : 10 ≤ R)
    (hv : ‖v - 1‖ ≤ 1 / 4) (hL : 0 ≤ L)
    (hφ : ∀ z, φ z ≠ 0 → 1 / 10 ≤ ‖z‖ ∧ ‖z‖ ≤ 10) (hφ1 : ∀ z, |φ z| ≤ 1)
    (hφL : ∀ z z', |φ z - φ z'| ≤ L * ‖z - z'‖)
    (hχ : ∀ z, χ z ≠ 0 → ‖z - 1‖ ≤ 1 / 8) (hχ1 : ∀ z, |χ z| ≤ 1)
    (hχL : ∀ z z', |χ z - χ z'| ≤ L * ‖z - z'‖)
    (hw : w ∈ Ioc (0 : ℝ) 1) {x y : SL(2, ℂ)} (hx : x ∈ nearOne w) (hy : y ∈ nearOne w)
    (X : SL(2, ℂ)) :
    |footTest R v χ φ (x * X * y) - footTest R v χ φ X| ≤ 10 ^ 15 * (L + 1) * w := by
  have hw0 := hw.1.le
  have hb : ∀ Z, |footTest R v χ φ Z| ≤ 1 := fun Z => by
    simp only [footTest, abs_mul]
    exact mul_le_one₀ (mul_le_one₀ (hφ1 _) (abs_nonneg _) (hχ1 _)) (abs_nonneg _) (hχ1 _)
  by_cases hsmall : 1 < 10 ^ 7 * w
  · calc |footTest R v χ φ (x * X * y) - footTest R v χ φ X| ≤ 1 + 1 :=
          (abs_sub _ _).trans (add_le_add (hb _) (hb _))
      _ ≤ 10 ^ 15 * (L + 1) * w := by nlinarith [mul_nonneg hL hw0]
  rw [not_lt] at hsmall
  have key : ∀ {x' y' Z : SL(2, ℂ)}, x' ∈ nearOne w → y' ∈ nearOne w →
      footTest R v χ φ Z ≠ 0 →
      |footTest R v χ φ (x' * Z * y') - footTest R v χ φ Z| ≤ 10 ^ 15 * (L + 1) * w := by
    intro x' y' Z hx' hy' hZ
    obtain ⟨hb', h2, h3⟩ := footTest_ne_zero hR hv hφ hχ hZ
    obtain ⟨d2, d3, df⟩ := translate_bounds hR hv hw.2 hx' hy' hb' h2 h3 hsmall
    refine (abs_mul_mul_sub_le (hχ1 _) (hχ1 _) (hφ1 _) (hχ1 _)).trans ?_
    calc |φ (footCoord R v (x' * Z * y')) - φ (footCoord R v Z)| +
          |χ (scaledTrace₂ R (x' * Z * y')) - χ (scaledTrace₂ R Z)| +
          |χ (scaledTrace₃ R (eigen ((Real.exp R : ℝ) * v)) (x' * Z * y')) -
            χ (scaledTrace₃ R (eigen ((Real.exp R : ℝ) * v)) Z)|
        ≤ L * (10 ^ 14 * w) + L * (10 ^ 6 * w) + L * (10 ^ 6 * w) :=
          add_le_add (add_le_add ((hφL _ _).trans (mul_le_mul_of_nonneg_left df hL))
            ((hχL _ _).trans (mul_le_mul_of_nonneg_left d2 hL)))
            ((hχL _ _).trans (mul_le_mul_of_nonneg_left d3 hL))
      _ ≤ 10 ^ 15 * (L + 1) * w := by nlinarith [mul_nonneg hL hw0]
  by_cases hX : footTest R v χ φ X = 0
  · by_cases hY : footTest R v χ φ (x * X * y) = 0
    · rw [hX, hY, sub_zero, abs_zero]; positivity
    · have := key (inv_mem_nearOne hx) (inv_mem_nearOne hy) hY
      rwa [show x⁻¹ * (x * X * y) * y⁻¹ = X by group, abs_sub_comm] at this
  · exact key hx hy hX

variable [MeasurableSpace SL(2, ℂ)] [BorelSpace SL(2, ℂ)] (μ : Measure SL(2, ℂ))
  [μ.IsHaarMeasure]

/-- The integral of the test function. -/
def footIntegral (R : ℝ) (v : ℂ) (χ φ : ℂ → ℝ) : ℝ :=
  ∫ X, footTest R v χ φ X ∂μ

/-- The integral is invariant under translating the foot along the axis. -/
theorem footIntegral_exp_mul (R : ℝ) (v z : ℂ) (χ φ : ℂ → ℝ) :
    footIntegral μ R v χ (fun x => φ (exp z * x)) = footIntegral μ R v χ φ := by
  have := FrameFlow.isMulRightInvariant_of_isHaarMeasure μ
  have e : ∀ X : SL(2, ℂ), footTest R v χ φ (axisShift z * X * (axisShift z)⁻¹) =
      footTest R v χ (fun x => φ (exp z * x)) X := fun X => by
    have h : (axisShift z * X * (axisShift z)⁻¹).1 =
        !![X.1 0 0, exp z * X.1 0 1; exp (-z) * X.1 1 0, X.1 1 1] := by
      have := axisShift_conj (-z) X
      rwa [← axisShift_inv, inv_inv, neg_neg] at this
    simp only [footTest, footCoord, scaledTrace₂, scaledTrace₃, h]
    simp [mul_div_assoc]
  simp only [footIntegral, ← e]
  rw [integral_mul_left_eq_self (fun Y => footTest R v χ φ (Y * (axisShift z)⁻¹)) (axisShift z),
    integral_mul_right_eq_self]

variable {μ} in
/-- **The count of feet in a window.** -/
theorem exists_window_count (Γ : Subgroup SL(2, ℂ)) [DiscreteTopology Γ]
    [CompactSpace (SL(2, ℂ) ⧸ Γ)] (hdec : HasCorrelationDecay μ Γ) :
    ∃ c > (0 : ℝ), ∃ q > (0 : ℝ), ∃ C C₁ R₀ : ℝ, ∀ R ≥ R₀, ∀ (v : ℂ) (g : SL(2, ℂ)) (L : ℝ)
      (χ φ : ℂ → ℝ), ‖v - 1‖ ≤ 1 / 4 → 0 ≤ L →
      (∀ z, φ z ≠ 0 → 1 / 10 ≤ ‖z‖ ∧ ‖z‖ ≤ 10) → (∀ z, |φ z| ≤ 1) →
      (∀ z z', |φ z - φ z'| ≤ L * ‖z - z'‖) →
      (∀ z, χ z ≠ 0 → ‖z - 1‖ ≤ 1 / 8) → (∀ z, |χ z| ≤ 1) →
      (∀ z z', |χ z - χ z'| ≤ L * ‖z - z'‖) →
      |(∑' b : Γ, footTest R v χ φ (recentre R (g⁻¹ * b * g))) - c * footIntegral μ R v χ φ| ≤
        C * (L + 1) * Real.exp (-(q * R)) * μ.real (balanced R C₁) := by
  obtain ⟨c, hc, q, hq, h⟩ := exists_count_balanced hdec
  obtain ⟨C, C₁, R₀, -, h⟩ := h 4000 (by norm_num)
  refine ⟨c, hc, q, hq, max C 0 * (10 ^ 15 + 1), C₁, max R₀ 10, fun R hR v g L χ φ hv hL hφ hφ1 hφL
    hχ hχ1 hχL => ?_⟩
  have hR10 : 10 ≤ R := (le_max_right _ _).trans hR
  have hm : ∀ f : ℂ → ℝ, (∀ z z', |f z - f z'| ≤ L * ‖z - z'‖) → Measurable f := fun f hf => by
    have : LipschitzWith L.toNNReal f := LipschitzWith.of_dist_le_mul fun z z' => by
      rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ hL]
      exact hf z z'
    exact this.continuous.measurable
  have h1 := h R ((le_max_left _ _).trans hR) (g * (axisShift (R / 2 : ℂ))⁻¹)
    (g * axisShift (R / 2 : ℂ)) (10 ^ 15 * (L + 1)) (footTest R v χ φ) (by positivity)
    (measurable_footTest (hm χ hχL) (hm φ hφL))
    (fun X => by
      simp only [footTest, abs_mul]
      exact mul_le_one₀ (mul_le_one₀ (hφ1 _) (abs_nonneg _) (hχ1 _)) (abs_nonneg _) (hχ1 _))
    (fun X hX => (footTest_ne_zero hR10 hv hφ hχ hX).1)
    (fun w hw x hx y hy X => abs_footTest_sub_le hR10 hv hL hφ hφ1 hφL hχ hχ1 hχL hw hx hy X)
  have e : ∀ b : Γ, (g * (axisShift (R / 2 : ℂ))⁻¹)⁻¹ * b * (g * axisShift (R / 2 : ℂ)) =
      recentre R (g⁻¹ * b * g) := fun b => by rw [recentre]; group
  simp only [e] at h1
  refine h1.trans ?_
  have hr : 0 ≤ Real.exp (-(q * R)) * μ.real (balanced R C₁) :=
    mul_nonneg (Real.exp_pos _).le measureReal_nonneg
  calc C * (10 ^ 15 * (L + 1) + 1) * Real.exp (-(q * R)) * μ.real (balanced R C₁)
      = C * (10 ^ 15 * (L + 1) + 1) * (Real.exp (-(q * R)) * μ.real (balanced R C₁)) := by ring
    _ ≤ max C 0 * (10 ^ 15 + 1) * (L + 1) * (Real.exp (-(q * R)) * μ.real (balanced R C₁)) := by
        refine mul_le_mul_of_nonneg_right ?_ hr
        have h2 : 10 ^ 15 * (L + 1) + 1 ≤ (10 ^ 15 + 1) * (L + 1) := by linarith
        calc C * (10 ^ 15 * (L + 1) + 1) ≤ max C 0 * (10 ^ 15 * (L + 1) + 1) :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
          _ ≤ max C 0 * ((10 ^ 15 + 1) * (L + 1)) :=
              mul_le_mul_of_nonneg_left h2 (le_max_right _ _)
          _ = _ := by ring
    _ = _ := by ring

omit [MeasurableSpace SL(2, ℂ)] [BorelSpace SL(2, ℂ)] in
/-- For traces of size `e^R` there is a matrix with all three scaled values equal to one. -/
theorem exists_mem_balanced_footCoord_eq_one {R : ℝ} {v : ℂ} (hR : 10 ≤ R)
    (hv : ‖v - 1‖ ≤ 1 / 4) :
    ∃ X ∈ balanced R 4000, scaledTrace₂ R X = 1 ∧
      scaledTrace₃ R (eigen ((Real.exp R : ℝ) * v)) X = 1 ∧ footCoord R v X = 1 := by
  have h1 : ‖(1 : ℂ) - 1‖ ≤ 1 / 4 := by norm_num
  obtain ⟨llo, -, -, dlo⟩ := norm_eigen_bounds hR (hv.trans (by norm_num))
  obtain ⟨qlo, -⟩ := norm_offDiag_bounds hR hv h1 h1
  have hN := Real.exp_pos (R / 2)
  have hE := Real.exp_pos R
  set q := offDiag ((Real.exp R : ℝ) * v) ((Real.exp R : ℝ) * 1) ((Real.exp R : ℝ) * 1) with hq
  set l := eigen ((Real.exp R : ℝ) * v) with hl
  have hq0 : q ≠ 0 := norm_pos_iff.1 (by linarith)
  have hd0 : l - l⁻¹ ≠ 0 := norm_pos_iff.1 (by linarith)
  have hl0 : l ≠ 0 := norm_pos_iff.1 (by linarith)
  set k₃ : ℂ := ((Real.exp (-(3 * R / 2)) : ℝ) : ℂ)
  set k₁ : ℂ := ((Real.exp (-(R / 2)) : ℝ) : ℂ)
  have hk₃ : k₃ ≠ 0 := ofReal_ne_zero.2 (Real.exp_pos _).ne'
  have hk₁ : k₁ ≠ 0 := ofReal_ne_zero.2 (Real.exp_pos _).ne'
  set A : ℂ := (1 + l⁻¹) / ((l - l⁻¹) * k₃)
  set D : ℂ := -(1 + A * k₃) / k₁
  let X : SL(2, ℂ) := ⟨!![A, q; (A * D - 1) / q, D], by rw [det_fin_two_of]; field_simp; ring⟩
  have hX : X.1 = !![A, q; (A * D - 1) / q, D] := rfl
  have a00 : X.1 0 0 = A := by rw [hX]; simp
  have a11 : X.1 1 1 = D := by rw [hX]; simp
  have e2 : scaledTrace₂ R X = 1 := by
    rw [scaledTrace₂, a00, a11]
    change -(A * k₃ + D * k₁) = 1
    simp only [D]; field_simp; ring
  have hA : A * ((l - l⁻¹) * k₃) = 1 + l⁻¹ := div_mul_cancel₀ _ (mul_ne_zero hd0 hk₃)
  have hD : D * k₁ = -(1 + A * k₃) := div_mul_cancel₀ _ hk₁
  have e3 : scaledTrace₃ R l X = 1 := by
    rw [scaledTrace₃, a00, a11]
    change A * (l * k₃) + D * (l⁻¹ * k₁) = 1
    linear_combination hA + l⁻¹ * hD
  have ef : footCoord R v X = 1 := by
    rw [footCoord, e2, ← hl, e3, ← hq]
    simp [hX, hq0]
  refine ⟨X, ?_, e2, e3, ef⟩
  obtain ⟨hle, hge⟩ := norm_entry_le hR hv (by rw [e2]; norm_num) (by rw [← hl, e3]; norm_num)
    (by rw [ef]; norm_num) (by rw [ef]; norm_num)
  exact ⟨hle, le_trans (by linarith) hge⟩

/-- The integral of weights equal to one near one is a definite fraction of the balanced volume. -/
theorem exists_le_footIntegral {ε : ℝ} (hε : 0 < ε) (C₁ : ℝ) :
    ∃ k > (0 : ℝ), ∀ R ≥ (10 : ℝ), ∀ (v : ℂ) (χ φ : ℂ → ℝ), ‖v - 1‖ ≤ 1 / 4 →
      Measurable χ → Measurable φ → (∀ z, 0 ≤ φ z) → (∀ z, 0 ≤ χ z) →
      (∀ z, φ z ≠ 0 → 1 / 10 ≤ ‖z‖ ∧ ‖z‖ ≤ 10) → (∀ z, φ z ≤ 1) →
      (∀ z, χ z ≠ 0 → ‖z - 1‖ ≤ 1 / 8) → (∀ z, χ z ≤ 1) →
      (∀ z, ‖z - 1‖ ≤ ε → φ z = 1 ∧ χ z = 1) →
      k * μ.real (balanced R C₁) ≤ footIntegral μ R v χ φ := by
  set η := min (ε / 10 ^ 14) (1 / 10 ^ 7) with hη
  have hη0 : 0 < η := lt_min (by positivity) (by positivity)
  obtain ⟨M, hM⟩ := exists_measure_le μ (le_max_right C₁ (4000 : ℝ) |>.trans' (by norm_num)) hη0
  refine ⟨1 / (M + 1), by positivity, fun R hR v χ φ hv hχm hφm hφ0 hχ0 hφ hφ1 hχ hχ1 hone => ?_⟩
  obtain ⟨X, hX, e2, e3, ef⟩ := exists_mem_balanced_footCoord_eq_one hR hv
  have hN := Real.exp_pos (R / 2)
  have hmono : ∀ {a b : ℝ}, 0 < a → a ≤ b → balanced R a ⊆ balanced R b := fun {a b} ha hab Y hY =>
    ⟨fun i j => (hY.1 i j).trans (mul_le_mul_of_nonneg_right hab hN.le),
      (div_le_div_of_nonneg_left hN.le ha hab).trans hY.2⟩
  set U := nearOne η * {X} * nearOne η
  have hU : IsCompact U := ((isCompact_nearOne η).mul isCompact_singleton).mul (isCompact_nearOne η)
  have hUone : ∀ Y ∈ U, footTest R v χ φ Y = 1 := by
    rintro _ ⟨_, ⟨x, hx, _, rfl, rfl⟩, y, hy, rfl⟩
    obtain ⟨d2, d3, df⟩ := translate_bounds hR hv ((min_le_right _ _).trans (by norm_num)) hx hy
      hX (by rw [e2]; norm_num) (by rw [e3]; norm_num)
      (by have := min_le_right (ε / 10 ^ 14) (1 / 10 ^ 7 : ℝ); rw [← hη] at this; linarith)
    rw [e2] at d2
    rw [e3] at d3
    rw [ef] at df
    have hεη : 10 ^ 14 * η ≤ ε := by
      have := min_le_left (ε / 10 ^ 14) (1 / 10 ^ 7 : ℝ)
      rw [← hη] at this
      linarith
    simp only [footTest]
    rw [(hone _ (df.trans hεη)).1, (hone _ (d2.trans (by nlinarith))).2,
      (hone _ (d3.trans (by nlinarith))).2]
    norm_num
  have hf0 : ∀ Y, 0 ≤ footTest R v χ φ Y := fun Y =>
    mul_nonneg (mul_nonneg (hφ0 _) (hχ0 _)) (hχ0 _)
  have hint : Integrable (footTest R v χ φ) μ :=
    IntegrableOn.integrable_of_forall_notMem_eq_zero (s := balanced R 4000)
      (Measure.integrableOn_of_bounded (M := 1) (isCompact_balanced R _).measure_lt_top.ne
        (measurable_footTest hχm hφm).aestronglyMeasurable
        (Filter.Eventually.of_forall fun Y => by
          rw [Real.norm_of_nonneg (hf0 Y)]
          exact mul_le_one₀ (mul_le_one₀ (hφ1 _) (hχ0 _) (hχ1 _)) (hχ0 _) (hχ1 _)))
      fun Y hY => by_contra fun h => hY (footTest_ne_zero hR hv hφ hχ h).1
  have hlow : μ.real U ≤ footIntegral μ R v χ φ := by
    have := integral_mono ((integrable_indicator_iff hU.measurableSet).2
      (integrableOn_const hU.measure_lt_top.ne)) hint fun Y => show
        U.indicator (fun _ => (1 : ℝ)) Y ≤ footTest R v χ φ Y by
      by_cases hY : Y ∈ U
      · rw [indicator_of_mem hY, hUone Y hY]
      · rw [indicator_of_notMem hY]; exact hf0 Y
    rwa [integral_indicator_const _ hU.measurableSet, smul_eq_mul, mul_one] at this
  have hsub : μ.real (balanced R C₁) ≤ μ.real (balanced R (max C₁ 4000)) := by
    refine measureReal_mono ?_ (isCompact_balanced R _).measure_lt_top.ne
    intro Y hY
    rcases le_or_gt C₁ 0 with h | h
    · exfalso
      have h0 := norm_nonneg (Y.1 0 0)
      have h1 := hY.1 0 0
      have h2 : ∀ i j, ‖Y.1 i j‖ ≤ 0 := fun i j => (hY.1 i j).trans (by nlinarith)
      have h3 := Y.2
      rw [det_fin_two, norm_le_zero_iff.1 (h2 0 0), norm_le_zero_iff.1 (h2 0 1)] at h3
      simp at h3
    · exact hmono h (le_max_left _ _) hY
  have hbig := hM R X (hmono (by norm_num) (le_max_right _ _) hX)
  have hvol : μ.real (balanced R (max C₁ 4000)) ≤ M * μ.real U := by
    rw [Measure.real, Measure.real, ← ENNReal.toReal_natCast, ← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono
      (ENNReal.mul_ne_top (ENNReal.natCast_ne_top M) hU.measure_lt_top.ne) hbig
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
  nlinarith [measureReal_nonneg (μ := μ) (s := U)]

end Hyperbolic.GoodPants
