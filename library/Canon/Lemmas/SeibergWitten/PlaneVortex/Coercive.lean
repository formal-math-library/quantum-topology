/-
The formal adjoint of the linearised vortex equation is bounded below.
-/
import Canon.Lemmas.Analysis.DiracSystem.Mollify
import Canon.Lemmas.SeibergWitten.PlaneVortex.Adjoint
import Canon.Lemmas.SeibergWitten.PlaneVortex.Gradient
import Mathlib.Analysis.FunctionalSpaces.SobolevInequality

/-!
# The formal adjoint is bounded below

By the formula of Weitzenböck the formal adjoint of the linearised vortex equation controls the
derivatives of a test function and its values where the section of the vortex is not small. The
energy bounds the place where it is small, so an inequality of Ladyzhenskaya bounds the rest, with
one constant for all vortices of bounded energy.

## Main results

* `SeibergWitten.PlaneVortex.exists_integral_mul_norm_sq_le`: the inequality of Ladyzhenskaya.
* `SeibergWitten.PlaneVortex.integral_norm_sq_del`: the two operators of a connection in square
  mean.
* `SeibergWitten.PlaneVortex.exists_le_adjointLinearised`: the lower bound.
-/

open Complex MeasureTheory StableMappingClass.Moduli
open scoped ComplexConjugate ContDiff NNReal RealInnerProductSpace

noncomputable section

namespace SeibergWitten.PlaneVortex

variable {κ : ℝ} {q α η u : ℂ → ℂ}

/-- **The inequality of Ladyzhenskaya** on the plane: a weight of bounded integral, at most one, is
controlled by the derivative up to half of the square mean. -/
theorem exists_integral_mul_norm_sq_le (A : ℝ) : ∃ C, 0 < C ∧ ∀ {w : ℂ → ℝ} {u : ℂ → ℂ},
    Continuous w → (∀ z, w z ∈ Set.Icc 0 1) → Integrable w → ∫ z, w z ≤ A → ContDiff ℝ ∞ u →
      HasCompactSupport u →
        ∫ z, w z * ‖u z‖ ^ 2 ≤ (∫ z, ‖u z‖ ^ 2) / 2 + C * ∫ z, ‖fderiv ℝ u z‖ ^ 2 := by
  set K : ℝ≥0 := lintegralPowLePowLIntegralFDerivConst (volume : Measure ℂ) 2
  set B := √(|A| * K) + 1
  have hB0 : 0 < B := by positivity
  refine ⟨2 * B ^ 2, by positivity, fun {w u} hw hw1 hwi hwA hu hc => ?_⟩
  have hcu := hu.continuous
  have hcd : Continuous (fderiv ℝ u) := hu.continuous_fderiv (by simp)
  have hi {f : ℂ → ℝ} (hf : Continuous f) (h0 : ∀ z ∉ tsupport u, f z = 0) : Integrable f :=
    hf.integrable_of_hasCompactSupport (.intro hc.isCompact h0)
  have h0 (z : ℂ) (hz : z ∉ tsupport u) : u z = 0 ∧ fderiv ℝ u z = 0 :=
    ⟨image_eq_zero_of_notMem_tsupport hz, fderiv_of_notMem_tsupport ℝ hz⟩
  have i2 : Integrable fun z => ‖u z‖ ^ 2 := hi (hcu.norm.pow 2) fun z hz => by simp [h0 z hz]
  have id : Integrable fun z => ‖fderiv ℝ u z‖ ^ 2 :=
    hi (hcd.norm.pow 2) fun z hz => by simp [h0 z hz]
  have i4 : Integrable fun z => (‖u z‖ ^ 2) ^ 2 :=
    hi ((hcu.norm.pow 2).pow 2) fun z hz => by simp [h0 z hz]
  have iud : Integrable fun z => ‖u z‖ * ‖fderiv ℝ u z‖ :=
    hi (hcu.norm.mul hcd.norm) fun z hz => by simp [h0 z hz]
  have iw : Integrable fun z => w z * ‖u z‖ ^ 2 :=
    hi (hw.mul (hcu.norm.pow 2)) fun z hz => by simp [h0 z hz]
  have iw4 : Integrable fun z => w z * (‖u z‖ ^ 2) ^ 2 :=
    hi (hw.mul ((hcu.norm.pow 2).pow 2)) fun z hz => by simp [h0 z hz]
  -- the inequality of Gagliardo, Nirenberg and Sobolev for the squared norm
  have hf : ContDiff ℝ 1 fun z => ‖u z‖ ^ 2 := (hu.of_le (by simp)).norm_sq ℝ
  have hfc : HasCompactSupport fun z => ‖u z‖ ^ 2 :=
    .intro hc.isCompact fun z hz => by simp [h0 z hz]
  have hd (z : ℂ) : ‖fderiv ℝ (fun z => ‖u z‖ ^ 2) z‖ ≤ 2 * (‖u z‖ * ‖fderiv ℝ u z‖) := by
    rw [((hu.differentiable (by simp) z).hasFDerivAt.norm_sq).fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    have h1 := abs_real_inner_le_norm (u z) (fderiv ℝ u z v)
    have h2 := mul_le_mul_of_nonneg_left ((fderiv ℝ u z).le_opNorm v) (norm_nonneg (u z))
    have h3 : ((2 • (innerSL ℝ (u z)).comp (fderiv ℝ u z)) v) = 2 * ⟪u z, fderiv ℝ u z v⟫ := by
      simp [two_smul, two_mul]
    rw [h3, Real.norm_eq_abs, abs_mul, abs_two]
    linarith
  have h1 := lintegral_pow_le_pow_lintegral_fderiv volume hf hfc (p := 2)
    (by rw [Complex.finrank_real_complex]; exact_mod_cast Real.HolderConjugate.two_two)
  have h2 : ∫ z, (‖u z‖ ^ 2) ^ 2 ≤ K * (2 * ∫ z, ‖u z‖ * ‖fderiv ℝ u z‖) ^ 2 := by
    rw [← integral_const_mul]
    have h3 : ∫⁻ z, ‖fderiv ℝ (fun z => ‖u z‖ ^ 2) z‖ₑ ≤
        ENNReal.ofReal (∫ z, 2 * (‖u z‖ * ‖fderiv ℝ u z‖)) := by
      rw [ofReal_integral_eq_lintegral_ofReal (iud.const_mul 2)
        (ae_of_all _ fun z => by positivity)]
      refine lintegral_mono fun z => ?_
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (hd z)
    have h4 : ENNReal.ofReal (∫ z, (‖u z‖ ^ 2) ^ 2) = ∫⁻ z, ‖‖u z‖ ^ 2‖ₑ ^ (2 : ℝ) := by
      rw [ofReal_integral_eq_lintegral_ofReal i4 (ae_of_all _ fun z => by positivity)]
      refine lintegral_congr fun z => ?_
      rw [ENNReal.ofReal_pow (by positivity), Real.enorm_of_nonneg (by positivity),
        ENNReal.rpow_two]
    rw [← h4] at h1
    have h5 := h1.trans (mul_le_mul_right (ENNReal.rpow_le_rpow h3 zero_le_two) _)
    rw [ENNReal.rpow_two, ← ENNReal.ofReal_pow (integral_nonneg fun z => by positivity),
      ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg _)] at h5
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h5
  have h3 := DiracSystem.sq_integral_mul_le (fun z => (hw1 z).1) hwi iw iw4
  have h4 : ∫ z, w z * (‖u z‖ ^ 2) ^ 2 ≤ ∫ z, (‖u z‖ ^ 2) ^ 2 :=
    integral_mono iw4 i4 fun z => mul_le_of_le_one_left (by positivity) (hw1 z).2
  have hS : 0 ≤ ∫ z, ‖u z‖ * ‖fderiv ℝ u z‖ := integral_nonneg fun z => by positivity
  have h5 : ∫ z, w z * ‖u z‖ ^ 2 ≤ B * (2 * ∫ z, ‖u z‖ * ‖fderiv ℝ u z‖) := by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    have h6 : |A| * K ≤ B ^ 2 := by
      have := Real.sq_sqrt (show 0 ≤ |A| * K by positivity)
      have := Real.sqrt_nonneg (|A| * K)
      nlinarith
    have h7 : 0 ≤ ∫ z, w z := integral_nonneg fun z => (hw1 z).1
    calc _ ≤ (∫ z, w z) * ∫ z, w z * (‖u z‖ ^ 2) ^ 2 := h3
      _ ≤ |A| * (K * (2 * ∫ z, ‖u z‖ * ‖fderiv ℝ u z‖) ^ 2) := by
        refine mul_le_mul (hwA.trans (le_abs_self A)) (h4.trans h2)
          (integral_nonneg fun z => mul_nonneg (hw1 z).1 (by positivity)) (abs_nonneg A)
      _ ≤ _ := by
        rw [mul_pow B, ← mul_assoc]
        gcongr
  refine h5.trans ?_
  rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul, ← integral_div,
    ← integral_add (i2.div_const 2) (id.const_mul _)]
  refine integral_mono ((iud.const_mul 2).const_mul B) ((i2.div_const 2).add (id.const_mul _))
    fun z => ?_
  dsimp only
  nlinarith [sq_nonneg (‖u z‖ - 2 * B * ‖fderiv ℝ u z‖)]

/-- The section of a vortex is not small outside a ball. -/
theorem IsVortex.exists_lt_norm_sq (h : IsVortex κ q α) (hκ : 0 < κ) :
    ∃ R, ∀ z, R ≤ ‖z‖ → 1 / 2 < ‖α z‖ ^ 2 := by
  have h1 := ((h.tendsto_norm hκ).pow 2).eventually_const_lt
    (show 1 / 2 < (1 : ℝ) ^ 2 by norm_num)
  rw [← Metric.cobounded_eq_cocompact, Filter.hasBasis_cobounded_norm.eventually_iff] at h1
  obtain ⟨R, -, hR⟩ := h1
  exact ⟨R, fun z hz => hR hz⟩

/-- The section of a vortex bounds test functions, together with the derivative. -/
theorem exists_integral_norm_sq_le (A : ℝ) : ∃ C, 0 < C ∧ ∀ {q α : ℂ → ℂ}, IsVortex κ q α →
    ∫ z, (1 - ‖α z‖ ^ 2) ≤ A → ∀ u : ℂ → ℂ, ContDiff ℝ ∞ u → HasCompactSupport u →
      ∫ z, ‖u z‖ ^ 2 ≤ C * ∫ z, (‖α z‖ ^ 2 * ‖u z‖ ^ 2 + ‖fderiv ℝ u z‖ ^ 2) := by
  obtain ⟨C, hC, hle⟩ := exists_integral_mul_norm_sq_le A
  refine ⟨2 + 2 * C, by positivity, fun {q α} h hA u hu hc => ?_⟩
  have hcα := h.contDiff_section.continuous
  have hcu := hu.continuous
  have hcd : Continuous (fderiv ℝ u) := hu.continuous_fderiv (by simp)
  have h0 (z : ℂ) (hz : z ∉ tsupport u) : u z = 0 ∧ fderiv ℝ u z = 0 :=
    ⟨image_eq_zero_of_notMem_tsupport hz, fderiv_of_notMem_tsupport ℝ hz⟩
  have hi {f : ℂ → ℝ} (hf : Continuous f) (h0 : ∀ z ∉ tsupport u, f z = 0) : Integrable f :=
    hf.integrable_of_hasCompactSupport (.intro hc.isCompact h0)
  have i1 : Integrable fun z => ‖α z‖ ^ 2 * ‖u z‖ ^ 2 :=
    hi (by fun_prop) fun z hz => by simp [h0 z hz]
  have i2 : Integrable fun z => ‖u z‖ ^ 2 := hi (by fun_prop) fun z hz => by simp [h0 z hz]
  have i3 : Integrable fun z => ‖fderiv ℝ u z‖ ^ 2 :=
    hi (by fun_prop) fun z hz => by simp [h0 z hz]
  have h1 := hle (w := fun z => 1 - ‖α z‖ ^ 2) (by fun_prop) (fun z =>
    ⟨sub_nonneg.2 (pow_le_one₀ (norm_nonneg _) (h.norm_le_one z)), sub_le_self _ (sq_nonneg _)⟩)
      h.integrable hA hu hc
  have h2 : ∫ z, (1 - ‖α z‖ ^ 2) * ‖u z‖ ^ 2 =
      (∫ z, ‖u z‖ ^ 2) - ∫ z, ‖α z‖ ^ 2 * ‖u z‖ ^ 2 := by
    rw [← integral_sub i2 i1]
    exact integral_congr_ae (ae_of_all _ fun z => by ring)
  have h3 : 0 ≤ ∫ z, ‖α z‖ ^ 2 * ‖u z‖ ^ 2 := integral_nonneg fun z => by positivity
  have h4 : 0 ≤ ∫ z, ‖fderiv ℝ u z‖ ^ 2 := integral_nonneg fun z => by positivity
  rw [integral_add i1 i3]
  nlinarith [mul_nonneg hC.le h3]

/-- Off the closed support a function and its images under `D₁ ± i D₂` vanish. -/
theorem dbar_of_notMem_tsupport {z : ℂ} (hz : z ∉ tsupport η) :
    η z = 0 ∧ dbar q η z = 0 ∧ del q η z = 0 := by
  have h1 := image_eq_zero_of_notMem_tsupport hz
  have h2 := wirtinger_of_notMem_tsupport hz
  simp [dbar, del, h1, h2.1, h2.2]

/-- The operators `D₁ + i D₂` and `-(D₁ - i D₂)` are adjoint. -/
theorem integral_inner_dbar {ζ : ℂ → ℂ} (hq : ContDiff ℝ ∞ q) (hη : ContDiff ℝ ∞ η)
    (hζ : ContDiff ℝ ∞ ζ) (hc : HasCompactSupport η ∨ HasCompactSupport ζ) :
    ∫ z, ⟪dbar q η z, ζ z⟫ = -∫ z, ⟪η z, del q ζ z⟫ := by
  have h := integral_inner_linearised (κ := 0) (α := 0) hq contDiff_const
    (contDiff_pair contDiff_const hη) (contDiff_pair contDiff_const hζ) (x := fun z => !₂[0, η z])
    (y := fun z => !₂[0, ζ z]) (hc.imp
      (fun hc => .intro hc.isCompact fun z hz => by
        ext i; fin_cases i <;> simp [image_eq_zero_of_notMem_tsupport hz])
      fun hc => .intro hc.isCompact fun z hz => by
        ext i; fin_cases i <;> simp [image_eq_zero_of_notMem_tsupport hz])
  simp only [linearised, adjointLinearised, PiLp.inner_apply, Fin.sum_univ_two] at h
  have hcη := (contDiff_dbar hq hη).1.continuous
  have hcζ := (contDiff_dbar hq hζ).2.continuous
  have hi1 : Integrable fun z => ζ z * conj (dbar q η z) :=
    Continuous.integrable_of_hasCompactSupport (hζ.continuous.mul (continuous_conj.comp hcη))
      (hc.elim (fun hc => .intro hc.isCompact fun z hz => by simp [dbar_of_notMem_tsupport hz])
        fun hc => .intro hc.isCompact fun z hz => by simp [dbar_of_notMem_tsupport (q := q) hz])
  have hi2 : Integrable fun z => del q ζ z * conj (η z) :=
    Continuous.integrable_of_hasCompactSupport (hcζ.mul (continuous_conj.comp hη.continuous))
      (hc.elim (fun hc => .intro hc.isCompact fun z hz => by
          simp [dbar_of_notMem_tsupport (q := q) hz])
        fun hc => .intro hc.isCompact fun z hz => by simp [dbar_of_notMem_tsupport hz])
  have h' : ∫ z, ζ z * conj (dbar q η z) = -∫ z, del q ζ z * conj (η z) := by
    rw [← integral_neg]
    simpa using h
  have h1 : ∫ z, ⟪dbar q η z, ζ z⟫ = (∫ z, ζ z * conj (dbar q η z)).re :=
    (integral_congr_ae (ae_of_all _ fun z => by rw [Complex.inner, mul_comm]; rfl)).trans
      (integral_re (𝕜 := ℂ) hi1)
  have h2 : ∫ z, ⟪η z, del q ζ z⟫ = (∫ z, del q ζ z * conj (η z)).re :=
    (integral_congr_ae (ae_of_all _ fun z => by rw [Complex.inner, mul_comm]; rfl)).trans
      (integral_re (𝕜 := ℂ) hi2)
  rw [h1, h2, h', neg_re]

/-- **The two operators of a connection in square mean** differ by the curvature. -/
theorem integral_norm_sq_del (hq : ContDiff ℝ ∞ q) (hη : ContDiff ℝ ∞ η)
    (hc : HasCompactSupport η) :
    ∫ z, ‖del q η z‖ ^ 2 =
      ∫ z, (‖dbar q η z‖ ^ 2 + 4 * (wirtinger q z).im * ‖η z‖ ^ 2) := by
  have hd := contDiff_dbar hq hη
  have h1 := integral_inner_dbar hq hη hd.1 (.inl hc)
  have h2 := integral_inner_dbar hq hd.2 hη (.inr hc)
  have hi1 : Integrable fun z => ⟪η z, del q (dbar q η) z⟫ :=
    Continuous.integrable_of_hasCompactSupport
      (hη.continuous.inner (contDiff_dbar hq hd.1).2.continuous)
      (.intro hc.isCompact fun z hz => by simp [dbar_of_notMem_tsupport (q := q) hz])
  have hi2 : Integrable fun z => 4 * (wirtinger q z).im * ‖η z‖ ^ 2 :=
    Continuous.integrable_of_hasCompactSupport ((continuous_const.mul
      (continuous_im.comp (contDiff_wirtinger hq).1.continuous)).mul (hη.continuous.norm.pow 2))
      (.intro hc.isCompact fun z hz => by simp [dbar_of_notMem_tsupport (q := q) hz])
  have hi3 : Integrable fun z => ‖dbar q η z‖ ^ 2 :=
    Continuous.integrable_of_hasCompactSupport (hd.1.continuous.norm.pow 2)
      (.intro hc.isCompact fun z hz => by simp [dbar_of_notMem_tsupport (q := q) hz])
  have h3 : ∀ z, ⟪dbar q (del q η) z, η z⟫ =
      ⟪η z, del q (dbar q η) z⟫ - 4 * (wirtinger q z).im * ‖η z‖ ^ 2 := fun z => by
    rw [PlaneVortex.dbar_del hq hη, inner_sub_left, real_inner_comm, ← ofReal_ofNat, ← ofReal_mul,
      ← real_smul, real_inner_smul_left, real_inner_self_eq_norm_sq]
  simp only [h3, real_inner_self_eq_norm_sq] at h1 h2
  rw [integral_sub hi1 hi2] at h2
  rw [integral_add hi3 hi2]
  linarith

/-- The sum of the squares of a pair of test functions and its derivatives is integrable. -/
theorem integrable_graph (hq : ContDiff ℝ ∞ q) {y : ℂ → EuclideanSpace ℂ (Fin 2)}
    (hy : ContDiff ℝ ∞ y) (hc : HasCompactSupport y) :
    Integrable fun z => ‖y z‖ ^ 2 + ‖wirtinger (fun w => y w 0) z‖ ^ 2 +
      ‖wirtingerBar (fun w => y w 0) z‖ ^ 2 + ‖del q (fun w => y w 1) z‖ ^ 2 +
      ‖dbar q (fun w => y w 1) z‖ ^ 2 := by
  have hw := contDiff_wirtinger (contDiff_apply hy 0)
  have hd := contDiff_dbar hq (contDiff_apply hy 1)
  have hs : ∀ z ∉ tsupport y, ∀ i, z ∉ tsupport fun w => y w i := fun z hz i h =>
    hz (closure_mono (fun w (hw : y w i ≠ 0) (h0 : y w = 0) => hw (by simp [h0])) h)
  refine (((((hy.continuous.norm.pow 2).add (hw.1.continuous.norm.pow 2)).add
    (hw.2.continuous.norm.pow 2)).add (hd.2.continuous.norm.pow 2)).add
      (hd.1.continuous.norm.pow 2)).integrable_of_hasCompactSupport
        (.intro hc.isCompact fun z hz => ?_)
  have h0 := wirtinger_of_notMem_tsupport (hs z hz 0)
  have h1 := dbar_of_notMem_tsupport (q := q) (hs z hz 1)
  simp [image_eq_zero_of_notMem_tsupport hz, h0.1, h0.2, h1.2.1, h1.2.2]

/-- **The formal adjoint of the linearised vortex equation is bounded below**, uniformly for all
vortices of bounded energy. -/
theorem exists_le_adjointLinearised (hκ : 0 < κ) (A : ℝ) :
    ∃ c, 0 < c ∧ ∀ {q α : ℂ → ℂ}, IsVortex κ q α → ∫ z, (1 - ‖α z‖ ^ 2) ≤ A →
      ∀ y : ℂ → EuclideanSpace ℂ (Fin 2), ContDiff ℝ ∞ y → HasCompactSupport y →
        c * ∫ z, (‖y z‖ ^ 2 + ‖wirtinger (fun w => y w 0) z‖ ^ 2 +
            ‖wirtingerBar (fun w => y w 0) z‖ ^ 2 + ‖del q (fun w => y w 1) z‖ ^ 2 +
            ‖dbar q (fun w => y w 1) z‖ ^ 2) ≤
          ∫ z, ‖adjointLinearised κ q α y z‖ ^ 2 := by
  obtain ⟨C, hC, hle⟩ := exists_integral_norm_sq_le (κ := κ) A
  refine ⟨min (1 / 2) κ / (1 + C), by positivity, fun {q α} h hA y hy hc => ?_⟩
  have hq := h.contDiff_connection
  have hα := h.contDiff_section.continuous
  have hy0 := contDiff_apply hy 0
  have hy1 := contDiff_apply hy 1
  have hc0 := hasCompactSupport_apply hc 0
  have hc1 := hasCompactSupport_apply hc 1
  have hw := contDiff_wirtinger hy0
  have hd := contDiff_dbar hq hy1
  have hs : ∀ z ∉ tsupport y, ∀ i, z ∉ tsupport fun w => y w i := fun z hz i h =>
    hz (closure_mono (fun w (hw : y w i ≠ 0) (h0 : y w = 0) => hw (by simp [h0])) h)
  have hi : ∀ {f : ℂ → ℂ}, Continuous f → (∀ z ∉ tsupport y, f z = 0) →
      Integrable fun z => ‖f z‖ ^ 2 := fun hf h0 =>
    (hf.norm.pow 2).integrable_of_hasCompactSupport
      (.intro hc.isCompact fun z hz => by simp [h0 z hz])
  have hi' : ∀ {f : ℂ → ℂ}, Continuous f → (∀ z ∉ tsupport y, f z = 0) →
      Integrable fun z => ‖α z‖ ^ 2 * ‖f z‖ ^ 2 := fun hf h0 =>
    ((hα.norm.pow 2).mul (hf.norm.pow 2)).integrable_of_hasCompactSupport
      (.intro hc.isCompact fun z hz => by simp [h0 z hz])
  have h0 : ∀ i, ∀ z ∉ tsupport y, y z i = 0 := fun i z hz =>
    image_eq_zero_of_notMem_tsupport (f := fun w => y w i) (hs z hz i)
  -- the square means of the single terms
  have iP0 := hi hy0.continuous (h0 0)
  have iP1 := hi hy1.continuous (h0 1)
  have iW := hi hw.1.continuous fun z hz => (wirtinger_of_notMem_tsupport (hs z hz 0)).1
  have iV := hi hw.2.continuous fun z hz => (wirtinger_of_notMem_tsupport (hs z hz 0)).2
  have iD := hi hd.2.continuous fun z hz => (dbar_of_notMem_tsupport (hs z hz 1)).2.2
  have iE := hi hd.1.continuous fun z hz => (dbar_of_notMem_tsupport (hs z hz 1)).2.1
  have iB0 := hi' hy0.continuous (h0 0)
  have iB1 := hi' hy1.continuous (h0 1)
  have hY := h.integral_norm_adjointLinearised hκ.le hy hc
  have e1 : ∫ z, ‖wirtinger (fun w => y w 0) z‖ ^ 2 =
      ∫ z, ‖wirtingerBar (fun w => y w 0) z‖ ^ 2 := by
    have := integral_norm_sq_del (q := 0) contDiff_const hy0 hc0
    simpa [del, dbar, wirtinger, mul_pow, integral_const_mul] using this
  have e2 : ∫ z, ‖del q (fun w => y w 1) z‖ ^ 2 = (∫ z, ‖dbar q (fun w => y w 1) z‖ ^ 2) +
      2 * κ * ((∫ z, ‖y z 1‖ ^ 2) - ∫ z, ‖α z‖ ^ 2 * ‖y z 1‖ ^ 2) := by
    have i2 : Integrable fun z => ‖y z 1‖ ^ 2 - ‖α z‖ ^ 2 * ‖y z 1‖ ^ 2 := iP1.sub iB1
    rw [integral_norm_sq_del hq hy1 hc1, ← integral_sub iP1 iB1, ← integral_const_mul,
      ← integral_add iE (i2.const_mul _)]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    dsimp only
    linear_combination (2 * ‖y z 1‖ ^ 2) * h.curvature_eq z
  have e3 : ∫ z, ‖adjointLinearised κ q α y z‖ ^ 2 =
      4 * (∫ z, ‖wirtingerBar (fun w => y w 0) z‖ ^ 2) +
        2 * κ * (∫ z, ‖α z‖ ^ 2 * ‖y z 0‖ ^ 2) + (∫ z, ‖del q (fun w => y w 1) z‖ ^ 2) +
          2 * κ * ∫ z, ‖α z‖ ^ 2 * ‖y z 1‖ ^ 2 := by
    rw [hY, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
      ← integral_add (iV.const_mul _) (iB0.const_mul _),
      ← integral_add ((iV.const_mul _).fun_add (iB0.const_mul _)) iD,
      ← integral_add (((iV.const_mul _).fun_add (iB0.const_mul _)).fun_add iD) (iB1.const_mul _)]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only [norm_mul, Complex.norm_ofNat]
    ring
  have e4 : ∫ z, ‖y z 0‖ ^ 2 ≤ C * ((∫ z, ‖α z‖ ^ 2 * ‖y z 0‖ ^ 2) +
      (2 * (∫ z, ‖wirtinger (fun w => y w 0) z‖ ^ 2) +
        2 * ∫ z, ‖wirtingerBar (fun w => y w 0) z‖ ^ 2)) := by
    refine (hle h hA _ hy0 hc0).trans (mul_le_mul_of_nonneg_left ?_ hC.le)
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (iW.const_mul _) (iV.const_mul _),
      ← integral_add iB0 ((iW.const_mul _).fun_add (iV.const_mul _))]
    refine integral_mono_of_nonneg (ae_of_all _ fun z => by positivity)
      (iB0.fun_add ((iW.const_mul _).fun_add (iV.const_mul _))) (ae_of_all _ fun z => ?_)
    have h1 : ‖fderiv ℝ (fun w => y w 0) z‖ ≤
        ‖wirtinger (fun w => y w 0) z‖ + ‖wirtingerBar (fun w => y w 0) z‖ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
      rw [fderiv_apply_eq, add_mul]
      refine (norm_add_le _ _).trans_eq ?_
      rw [norm_mul, norm_mul, norm_conj]
    dsimp only
    nlinarith [norm_nonneg (fderiv ℝ (fun w => y w 0) z),
      sq_nonneg (‖wirtinger (fun w => y w 0) z‖ - ‖wirtingerBar (fun w => y w 0) z‖)]
  have e5 : ∫ z, (‖y z‖ ^ 2 + ‖wirtinger (fun w => y w 0) z‖ ^ 2 +
      ‖wirtingerBar (fun w => y w 0) z‖ ^ 2 + ‖del q (fun w => y w 1) z‖ ^ 2 +
      ‖dbar q (fun w => y w 1) z‖ ^ 2) = (∫ z, ‖y z 0‖ ^ 2) + (∫ z, ‖y z 1‖ ^ 2) +
        (∫ z, ‖wirtinger (fun w => y w 0) z‖ ^ 2) + (∫ z, ‖wirtingerBar (fun w => y w 0) z‖ ^ 2) +
        (∫ z, ‖del q (fun w => y w 1) z‖ ^ 2) + ∫ z, ‖dbar q (fun w => y w 1) z‖ ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    rw [integral_add ((((iP0.fun_add iP1).fun_add iW).fun_add iV).fun_add iD) iE,
      integral_add (((iP0.fun_add iP1).fun_add iW).fun_add iV) iD,
      integral_add ((iP0.fun_add iP1).fun_add iW) iV, integral_add (iP0.fun_add iP1) iW,
      integral_add iP0 iP1]
  rw [e3, e5]
  have n1 : ∀ f : ℂ → ℂ, 0 ≤ ∫ z, ‖f z‖ ^ 2 := fun f => integral_nonneg fun z => by positivity
  have n2 : ∀ f : ℂ → ℂ, 0 ≤ ∫ z, ‖α z‖ ^ 2 * ‖f z‖ ^ 2 := fun f =>
    integral_nonneg fun z => by positivity
  have nP1 := n1 fun z => y z 1
  have nB0 := n2 fun z => y z 0
  have nB1 := n2 fun z => y z 1
  have nV := n1 (wirtingerBar fun w => y w 0)
  have nD := n1 (del q fun w => y w 1)
  have nE := n1 (dbar q fun w => y w 1)
  rw [e1] at e4 ⊢
  generalize ∫ z, ‖y z 0‖ ^ 2 = P₀ at *
  generalize ∫ z, ‖y z 1‖ ^ 2 = P₁ at *
  generalize ∫ z, ‖α z‖ ^ 2 * ‖y z 0‖ ^ 2 = B₀ at *
  generalize ∫ z, ‖α z‖ ^ 2 * ‖y z 1‖ ^ 2 = B₁ at *
  generalize ∫ z, ‖wirtingerBar (fun w => y w 0) z‖ ^ 2 = V at *
  generalize ∫ z, ‖del q (fun w => y w 1) z‖ ^ 2 = D at *
  generalize ∫ z, ‖dbar q (fun w => y w 1) z‖ ^ 2 = E at *
  set c := min (1 / 2) κ / (1 + C)
  have hc0 : 0 < c := by positivity
  have hcC : c * (1 + C) = min (1 / 2) κ := div_mul_cancel₀ _ (by positivity)
  have h1 : c + c * C ≤ 1 / 2 := by linarith [min_le_left (1 / 2) κ]
  have h2 : c + c * C ≤ κ := by linarith [min_le_right (1 / 2) κ]
  have h3 : 0 < c * C := by positivity
  have h4 : c * P₀ ≤ c * C * B₀ + c * C * (4 * V) := by
    have := mul_le_mul_of_nonneg_left e4 hc0.le
    linarith
  have h5 : c * C * B₀ ≤ κ * B₀ := mul_le_mul_of_nonneg_right (by linarith) nB0
  have h6 : c * C * (4 * V) ≤ 1 / 2 * (4 * V) :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have h7 : c * P₁ ≤ κ * P₁ := mul_le_mul_of_nonneg_right (by linarith) nP1
  have h8 : c * (2 * V + D + E) ≤ 1 / 2 * (2 * V + D + E) :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have h9 : 0 ≤ κ * B₀ := by positivity
  have h10 : 0 ≤ κ * B₁ := by positivity
  linarith

/-- The formal adjoint of the linearised equation of one vortex is bounded below. -/
theorem IsVortex.exists_le_adjointLinearised (h : IsVortex κ q α) (hκ : 0 < κ) :
    ∃ c, 0 < c ∧ ∀ y : ℂ → EuclideanSpace ℂ (Fin 2), ContDiff ℝ ∞ y → HasCompactSupport y →
      c * ∫ z, (‖y z‖ ^ 2 + ‖wirtinger (fun w => y w 0) z‖ ^ 2 +
          ‖wirtingerBar (fun w => y w 0) z‖ ^ 2 + ‖del q (fun w => y w 1) z‖ ^ 2 +
          ‖dbar q (fun w => y w 1) z‖ ^ 2) ≤
        ∫ z, ‖adjointLinearised κ q α y z‖ ^ 2 :=
  let ⟨c, hc, hle⟩ := PlaneVortex.exists_le_adjointLinearised hκ _
  ⟨c, hc, hle h le_rfl⟩

end SeibergWitten.PlaneVortex
