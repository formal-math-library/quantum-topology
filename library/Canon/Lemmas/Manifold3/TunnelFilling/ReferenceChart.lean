/-
The tunnels of the reference configuration.
-/
import Canon.Lemmas.Manifold3.TunnelFilling.NormalForm
import Canon.Lemmas.Manifold3.TunnelFilling.ReferenceEdge
import Canon.Lemmas.Manifold3.TunnelFilling.ReferenceTube

/-!
# The tunnels of the reference configuration

Along each chord `x = gap t i` of the hole of the reference solid torus there is a chart of a
tunnel.  The solid torus together with the models of these tunnels is the part of space over the
closed unit disc where the defining function `refFn t` is nonnegative.

## Main definitions and results

* `Manifold3.TunnelFilling.refChart`: the charts.
* `Manifold3.TunnelFilling.isTunnelCharts_refChart`: they are charts of tunnels.
* `Manifold3.TunnelFilling.refBody_eq`: the reference configuration.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Real

noncomputable section

namespace Manifold3.TunnelFilling

variable {t : ℕ}

/-- The longitudinal root: `s = 2 A / (c + √(c² - 4 A))` solves `s (c - s) = A`. -/
theorem mul_root_eq {c A : ℝ} (hc : 0 < c) (hA : 4 * A ≤ c ^ 2) :
    A * (2 / (c + √(c ^ 2 - 4 * A))) = (c - √(c ^ 2 - 4 * A)) / 2 := by
  have hsq := Real.sq_sqrt (sub_nonneg.2 hA)
  have h0 : 0 < c + √(c ^ 2 - 4 * A) := by positivity
  generalize √(c ^ 2 - 4 * A) = s at hsq h0 ⊢
  field_simp
  linear_combination hsq

/-- The transverse coordinates of the chart of a tunnel, bent into a disc. -/
def crossPart (q : E3) : ℂ :=
  bend (5 / 4) (Complex.equivRealProdCLM.symm (q 0, q 1))

/-- The first coordinate of the chart of the `i`-th tunnel. -/
def chartX (t : ℕ) (i : Fin t) (q : E3) : ℝ := gap t i + √(widthSq t) * (crossPart q).re

/-- The third coordinate of the chart of a tunnel. -/
def chartZ (t : ℕ) (q : E3) : ℝ := √(heightSq t) * (crossPart q).im

/-- The longitudinal coordinate of the chart of a tunnel, bent into an interval. -/
def alongPart (t : ℕ) (q : E3) : ℝ := bend (reach t) (q 2)

/-- Four times the value which the product `y² (span - y²)` takes on the chart. -/
def chartProd (t : ℕ) (i : Fin t) (q : E3) : ℝ :=
  4 * (alongPart t q ^ 2 * (chartZ t q ^ 2 + drop t (chartX t i q)))

/-- The second coordinate of the chart of the `i`-th tunnel. -/
def chartY (t : ℕ) (i : Fin t) (q : E3) : ℝ :=
  alongPart t q * √(chartZ t q ^ 2 + drop t (chartX t i q)) *
    √(2 / (span t (chartX t i q) + √(span t (chartX t i q) ^ 2 - chartProd t i q)))

/-- **The chart of the `i`-th tunnel** of the reference configuration. -/
def refChart (t : ℕ) (i : Fin t) (q : E3) : E3 :=
  !₂[chartX t i q, chartY t i q, chartZ t q]

/-- The squared length of the bent transverse coordinates. -/
theorem norm_crossPart_sq (q : E3) :
    ‖crossPart q‖ ^ 2 = bendSq (5 / 4) (q 0 ^ 2 + q 1 ^ 2) := by
  rw [crossPart, norm_bend_sq (by norm_num), Complex.sq_norm, Complex.normSq_apply,
    Complex.equivRealProdCLM_symm_apply_re, Complex.equivRealProdCLM_symm_apply_im]
  simp only [sq]

/-- The squared bent longitudinal coordinate. -/
theorem alongPart_sq (t : ℕ) (q : E3) : alongPart t q ^ 2 = bendSq (reach t) (q 2 ^ 2) := by
  rw [alongPart, ← sq_abs (bend _ _), ← Real.norm_eq_abs, norm_bend_sq (one_lt_reach t),
    Real.norm_eq_abs, sq_abs]

/-- A chart stays near its chord. -/
theorem abs_chartX_sub_lt (i : Fin t) (q : E3) : |chartX t i q - gap t i| < 3 * rad t := by
  have hr := rad_pos t
  have h1 := norm_bend_sq_lt (by norm_num : (1 : ℝ) < 5 / 4)
    (Complex.equivRealProdCLM.symm (q 0, q 1))
  have h2 : (crossPart q).re ^ 2 < 5 / 4 := by
    refine lt_of_le_of_lt ?_ h1
    rw [Complex.sq_norm, Complex.normSq_apply]
    unfold crossPart
    nlinarith [sq_nonneg (bend (5 / 4) (Complex.equivRealProdCLM.symm (q 0, q 1))).im]
  refine abs_lt_of_sq_lt_sq ?_ (by positivity)
  rw [chartX, add_sub_cancel_left, mul_pow, Real.sq_sqrt (widthSq_pos t).le]
  nlinarith [widthSq_le t, widthSq_pos t, mul_nonneg (sub_nonneg.2 (widthSq_le t))
    (sq_nonneg (crossPart q).re), pow_pos hr 2]

/-- A chart lies across the middle of the hole. -/
theorem abs_chartX_le (i : Fin t) (q : E3) : |chartX t i q| ≤ 1 - 3 * rad t := by
  have := abs_add_le (chartX t i q - gap t i) (gap t i)
  rw [sub_add_cancel] at this
  linarith [abs_chartX_sub_lt i q, abs_gap_le i]

/-- On a chart the drop and the span are positive. -/
theorem drop_chartX_pos (i : Fin t) (q : E3) :
    0 < drop t (chartX t i q) ∧ 0 < span t (chartX t i q) := by
  have hx : |chartX t i q| < inner t :=
    (abs_chartX_le i q).trans_lt (by unfold inner; linarith [rad_pos t])
  have hx2 : chartX t i q ^ 2 < inner t ^ 2 := by
    rw [← sq_abs]
    exact pow_lt_pow_left₀ hx (abs_nonneg _) two_ne_zero
  refine ⟨drop_pos hx, ?_⟩
  have := margin_pos t
  unfold margin at this
  unfold span
  linarith

/-- The third coordinate of a chart is small. -/
theorem chartZ_sq_le (t : ℕ) (q : E3) : chartZ t q ^ 2 ≤ margin t ^ 2 / 20 := by
  have h1 := norm_bend_sq_lt (by norm_num : (1 : ℝ) < 5 / 4)
    (Complex.equivRealProdCLM.symm (q 0, q 1))
  have h2 : (crossPart q).im ^ 2 ≤ ‖crossPart q‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    nlinarith [sq_nonneg (crossPart q).re]
  rw [chartZ, mul_pow, Real.sq_sqrt (heightSq_pos t).le, heightSq]
  unfold crossPart at h2 ⊢
  nlinarith [sq_nonneg (margin t)]

/-- On a chart the quadratic for the second coordinate has two different roots. -/
theorem chartProd_lt (i : Fin t) (q : E3) :
    chartProd t i q < span t (chartX t i q) ^ 2 := by
  have hP := (drop_chartX_pos i q).1
  have hP1 : drop t (chartX t i q) ≤ 1 := by
    have h1 : chartX t i q ^ 2 ≤ 1 := by
      rw [← sq_abs]
      exact pow_le_one₀ (abs_nonneg _) ((abs_chartX_le i q).trans
          (sub_le_self _ (mul_nonneg (by norm_num) (rad_pos t).le)))
    have h2 := pow_le_one₀ (n := 2) (inner_pos t).le (inner_lt_one t).le
    unfold drop
    nlinarith [sq_nonneg (chartX t i q)]
  have h1 : alongPart t q ^ 2 < reach t := by
    rw [alongPart_sq]
    exact bendSq_lt (one_lt_reach t) _
  have hu := chartZ_sq_le t q
  have hm := pow_pos (margin_pos t) 2
  have hm1 : margin t ^ 2 ≤ 1 := pow_le_one₀ (margin_pos t).le (margin_le_one t)
  have h2 : chartProd t i q ≤
      4 * (reach t * (margin t ^ 2 / 20 + drop t (chartX t i q))) :=
    mul_le_mul_of_nonneg_left
      (mul_le_mul h1.le (by linarith) (by positivity) (by linarith [one_lt_reach t])) (by norm_num)
  have h3 := span_sq_sub t (chartX t i q)
  unfold reach at h2
  nlinarith

/-- The equation of the second coordinate of a chart. -/
theorem chartY_spec (i : Fin t) (q : E3) :
    4 * (chartY t i q ^ 2 * (span t (chartX t i q) - chartY t i q ^ 2)) = chartProd t i q ∧
      2 * chartY t i q ^ 2 ≤ span t (chartX t i q) := by
  obtain ⟨hP, hc⟩ := drop_chartX_pos i q
  have hA : 4 * (chartProd t i q / 4) ≤ span t (chartX t i q) ^ 2 := by
    linarith [chartProd_lt i q]
  have hroot := mul_root_eq hc hA
  rw [show 4 * (chartProd t i q / 4) = chartProd t i q by ring] at hroot
  have hy : chartY t i q ^ 2 =
      (span t (chartX t i q) - √(span t (chartX t i q) ^ 2 - chartProd t i q)) / 2 := by
    rw [← hroot, chartY, mul_pow, mul_pow, Real.sq_sqrt (by positivity),
      Real.sq_sqrt (by positivity), chartProd]
    ring
  have hsq := Real.sq_sqrt (sub_nonneg.2 (chartProd_lt i q).le)
  have h0 := Real.sqrt_nonneg (span t (chartX t i q) ^ 2 - chartProd t i q)
  rw [hy]
  exact ⟨by linear_combination -hsq, by linarith⟩

/-- On a chart the solid torus is where the bent longitudinal coordinate has length at least
one. -/
theorem torusFn_chart (i : Fin t) (q : E3) :
    torusFn t (chartX t i q) (chartY t i q ^ 2) + drop t (chartX t i q) =
      bendSq (reach t) (q 2 ^ 2) * (chartZ t q ^ 2 + drop t (chartX t i q)) := by
  rw [torusFn_add_drop, ← alongPart_sq]
  have := (chartY_spec i q).1
  rw [chartProd] at this
  linarith

/-- The inverse of the chart of the `i`-th tunnel. -/
def refChartInv (t : ℕ) (i : Fin t) (p : E3) : E3 :=
  !₂[(unbend (5 / 4) (Complex.equivRealProdCLM.symm
      ((p 0 - gap t i) / √(widthSq t), p 2 / √(heightSq t)))).re,
    (unbend (5 / 4) (Complex.equivRealProdCLM.symm
      ((p 0 - gap t i) / √(widthSq t), p 2 / √(heightSq t)))).im,
    unbend (reach t) (p 1 * √((span t (p 0) - p 1 ^ 2) / (p 2 ^ 2 + drop t (p 0))))]

/-- The longitudinal coordinate recovered from the image. -/
theorem chartY_mul_sqrt (i : Fin t) (q : E3) :
    chartY t i q * √((span t (chartX t i q) - chartY t i q ^ 2) /
      (chartZ t q ^ 2 + drop t (chartX t i q))) = alongPart t q := by
  obtain ⟨hP, hc⟩ := drop_chartX_pos i q
  obtain ⟨hspec, hle⟩ := chartY_spec i q
  have hN : 0 < chartZ t q ^ 2 + drop t (chartX t i q) := by positivity
  have hw : 0 < √(2 / (span t (chartX t i q) + √(span t (chartX t i q) ^ 2 - chartProd t i q))) :=
    Real.sqrt_pos.2 (by positivity)
  rcases eq_or_ne (alongPart t q) 0 with h0 | h0
  · rw [chartY, h0, zero_mul, zero_mul, zero_mul]
  have hy : chartY t i q ^ 2 = alongPart t q ^ 2 * (chartZ t q ^ 2 + drop t (chartX t i q)) *
      √(2 / (span t (chartX t i q) + √(span t (chartX t i q) ^ 2 - chartProd t i q))) ^ 2 := by
    rw [chartY, mul_pow, mul_pow, Real.sq_sqrt hN.le]
  have h1 : √((span t (chartX t i q) - chartY t i q ^ 2) /
      (chartZ t q ^ 2 + drop t (chartX t i q))) =
      (√(chartZ t q ^ 2 + drop t (chartX t i q)) *
        √(2 / (span t (chartX t i q) + √(span t (chartX t i q) ^ 2 - chartProd t i q))))⁻¹ := by
    rw [Real.sqrt_eq_iff_eq_sq (div_nonneg (by linarith) hN.le) (by positivity), inv_pow, mul_pow,
      Real.sq_sqrt hN.le, div_eq_iff hN.ne']
    rw [chartProd] at hspec
    have h2 : alongPart t q ^ 2 * ((span t (chartX t i q) - chartY t i q ^ 2) *
        √(2 / (span t (chartX t i q) + √(span t (chartX t i q) ^ 2 - chartProd t i q))) ^ 2 - 1) *
        (chartZ t q ^ 2 + drop t (chartX t i q)) = 0 := by
      linear_combination hspec / 4 - (span t (chartX t i q) - chartY t i q ^ 2) * hy
    have h3 := (mul_eq_zero.1 h2).resolve_right hN.ne'
    have h4 := (mul_eq_zero.1 h3).resolve_left (pow_ne_zero 2 h0)
    field_simp
    linarith
  rw [h1, chartY, mul_assoc (alongPart t q), mul_assoc,
    mul_inv_cancel₀ (by positivity), mul_one]

/-- The inverse of a chart undoes it. -/
theorem refChartInv_refChart (i : Fin t) (q : E3) : refChartInv t i (refChart t i q) = q := by
  have hw := Real.sqrt_pos.2 (widthSq_pos t)
  have hh := Real.sqrt_pos.2 (heightSq_pos t)
  have hb : Complex.equivRealProdCLM.symm
      ((chartX t i q - gap t i) / √(widthSq t), chartZ t q / √(heightSq t)) = crossPart q := by
    apply Complex.ext <;>
      simp only [Complex.equivRealProdCLM_symm_apply_re, Complex.equivRealProdCLM_symm_apply_im,
        chartX, chartZ]
    · rw [add_sub_cancel_left, mul_div_cancel_left₀ _ hw.ne']
    · rw [mul_div_cancel_left₀ _ hh.ne']
  ext j
  fin_cases j <;> simp only [refChartInv, refChart, PiLp.toLp_apply, Matrix.cons_val,
    Fin.reduceFinMk, hb, chartY_mul_sqrt, crossPart, alongPart]
  · rw [unbend_bend (by norm_num), Complex.equivRealProdCLM_symm_apply_re]
  · rw [unbend_bend (by norm_num), Complex.equivRealProdCLM_symm_apply_im]
  · rw [unbend_bend (one_lt_reach t)]

/-- The chart of a tunnel is smooth. -/
theorem contDiff_refChart (i : Fin t) : ContDiff ℝ ∞ (refChart t i) := by
  have hc : ∀ k : Fin 3, ContDiff ℝ ∞ fun q : E3 => q k := fun k =>
    (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff
  have hb : ContDiff ℝ ∞ crossPart :=
    (contDiff_bend (by norm_num)).comp
      (Complex.equivRealProdCLM.symm.contDiff.comp ((hc 0).prodMk (hc 1)))
  have hξ : ContDiff ℝ ∞ (alongPart t) := (contDiff_bend (one_lt_reach t)).comp (hc 2)
  have hX : ContDiff ℝ ∞ (chartX t i) :=
    contDiff_const.add (contDiff_const.mul (Complex.reCLM.contDiff.comp hb))
  have hZ : ContDiff ℝ ∞ (chartZ t) := contDiff_const.mul (Complex.imCLM.contDiff.comp hb)
  have hspan : ContDiff ℝ ∞ fun q => span t (chartX t i q) :=
    contDiff_const.sub (contDiff_const.mul (hX.pow 2))
  have hN : ContDiff ℝ ∞ fun q => chartZ t q ^ 2 + drop t (chartX t i q) :=
    (hZ.pow 2).add ((contDiff_const.sub (hX.pow 2)).mul (contDiff_const.sub (hX.pow 2)))
  have hprod : ContDiff ℝ ∞ (chartProd t i) := contDiff_const.mul ((hξ.pow 2).mul hN)
  have hden : ∀ q, 0 < span t (chartX t i q) +
      √(span t (chartX t i q) ^ 2 - chartProd t i q) := fun q =>
    add_pos_of_pos_of_nonneg (drop_chartX_pos i q).2 (Real.sqrt_nonneg _)
  have hY : ContDiff ℝ ∞ (chartY t i) :=
    (hξ.mul (hN.sqrt fun q => (add_pos_of_nonneg_of_pos (sq_nonneg _)
      (drop_chartX_pos i q).1).ne')).mul ((contDiff_const.div (hspan.add
        (((hspan.pow 2).sub hprod).sqrt fun q => (sub_pos.2 (chartProd_lt i q)).ne'))
          fun q => (hden q).ne').sqrt fun q => (div_pos two_pos (hden q)).ne')
  rw [contDiff_piLp]
  intro j
  fin_cases j <;> simp only [refChart, PiLp.toLp_apply, Matrix.cons_val, Fin.reduceFinMk]
  exacts [hX, hY, hZ]

/-- The inverse of a chart is smooth near its image. -/
theorem contDiffAt_refChartInv (i : Fin t) (q : E3) :
    ContDiffAt ℝ ∞ (refChartInv t i) (refChart t i q) := by
  obtain ⟨hP, hc⟩ := drop_chartX_pos i q
  obtain ⟨-, hle⟩ := chartY_spec i q
  have hcc : ∀ k : Fin 3, ContDiff ℝ ∞ fun q : E3 => q k := fun k =>
    (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff
  set p := refChart t i q with hp
  have hp0 : p 0 = chartX t i q := by simp [hp, refChart]
  have hp1 : p 1 = chartY t i q := by simp [hp, refChart]
  have hp2 : p 2 = chartZ t q := by simp [hp, refChart]
  have hb : ContDiffAt ℝ ∞ (fun p : E3 => unbend (5 / 4) (Complex.equivRealProdCLM.symm
      ((p 0 - gap t i) / √(widthSq t), p 2 / √(heightSq t)))) p := by
    refine ContDiffAt.comp p (contDiffAt_unbend (by norm_num) ?_)
      (Complex.equivRealProdCLM.symm.contDiff.comp
        ((((hcc 0).sub contDiff_const).div_const _).prodMk ((hcc 2).div_const _))).contDiffAt
    rw [hp0, hp2, chartX, chartZ, add_sub_cancel_left,
      mul_div_cancel_left₀ _ (Real.sqrt_pos.2 (widthSq_pos t)).ne',
      mul_div_cancel_left₀ _ (Real.sqrt_pos.2 (heightSq_pos t)).ne']
    exact norm_bend_sq_lt (by norm_num) _
  have hl : ContDiffAt ℝ ∞ (fun p : E3 =>
      unbend (reach t) (p 1 * √((span t (p 0) - p 1 ^ 2) / (p 2 ^ 2 + drop t (p 0))))) p := by
    refine ContDiffAt.comp p (contDiffAt_unbend (one_lt_reach t) ?_)
      ((hcc 1).contDiffAt.mul ((((contDiff_const.sub (contDiff_const.mul ((hcc 0).pow 2))).sub
        ((hcc 1).pow 2)).contDiffAt.div (((hcc 2).pow 2).add
          ((contDiff_const.sub ((hcc 0).pow 2)).mul
            (contDiff_const.sub ((hcc 0).pow 2)))).contDiffAt ?_).sqrt ?_))
    · rw [hp0, hp1, hp2, chartY_mul_sqrt]
      exact norm_bend_sq_lt (one_lt_reach t) _
    · rw [hp0, hp2]
      show chartZ t q ^ 2 + drop t (chartX t i q) ≠ 0
      positivity
    · simp only [Pi.div_apply]
      rw [hp0, hp1, hp2]
      show (span t (chartX t i q) - chartY t i q ^ 2) /
        (chartZ t q ^ 2 + drop t (chartX t i q)) ≠ 0
      exact (div_pos (by linarith) (by positivity)).ne'
  rw [contDiffAt_piLp]
  intro j
  fin_cases j <;> simp only [refChartInv, PiLp.toLp_apply, Matrix.cons_val, Fin.reduceFinMk]
  exacts [Complex.reCLM.contDiff.contDiffAt.comp p hb, Complex.imCLM.contDiff.contDiffAt.comp p hb,
    hl]

/-- A chart meets the solid torus where the longitudinal coordinate has length at least one. -/
theorem refChart_mem_closedTube_iff (i : Fin t) (q : E3) :
    refChart t i q ∈ (refTube t).closedTube ↔ 1 ≤ |q 2| := by
  have h := torusFn_chart i q
  have hN : 0 < chartZ t q ^ 2 + drop t (chartX t i q) :=
    add_pos_of_nonneg_of_pos (sq_nonneg _) (drop_chartX_pos i q).1
  rw [mem_closedTube_refTube, ← one_le_sq_iff_one_le_abs,
    ← one_le_bendSq_iff (one_lt_reach t)]
  simp only [refChart, PiLp.toLp_apply, Matrix.cons_val]
  rw [← le_mul_iff_one_le_left hN, ← h]
  exact (add_le_add_iff_right _).symm

/-- **The charts of the tunnels of the reference configuration.** -/
theorem isTunnelCharts_refChart (t : ℕ) :
    IsTunnelCharts (refTube t).closedTube (refChart t) := by
  refine ⟨fun i => ⟨fun q => ?_, LeftInverse.injective (refChartInv_refChart i)⟩, ?_,
    fun i => Set.ext fun q => refChart_mem_closedTube_iff i q⟩
  · have hs := contDiff_refChart i
    have hinj : Injective (fderiv ℝ (refChart t i) q) := by
      have h1 : fderiv ℝ (refChartInv t i ∘ refChart t i) q = ContinuousLinearMap.id ℝ E3 := by
        rw [show refChartInv t i ∘ refChart t i = id from funext (refChartInv_refChart i),
          fderiv_id]
      rw [fderiv_comp q ((contDiffAt_refChartInv i q).differentiableAt (by simp))
        (hs.differentiable (by simp) q)] at h1
      exact LeftInverse.injective (g := fderiv ℝ (refChartInv t i) (refChart t i q))
        fun v => DFunLike.congr_fun h1 v
    refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint
      (Eventually.of_forall fun y => contMDiff_iff_contDiff.2 hs y) ?_
    rw [mfderiv_eq_fderiv]
    exact ⟨hinj, (LinearMap.injective_iff_surjective
      (f := (fderiv ℝ (refChart t i) q : E3 →ₗ[ℝ] E3))).1 hinj⟩
  · intro i j hij
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨a, rfl⟩ ⟨b, hb⟩
    have h0 := congrArg (· 0) hb
    simp only [refChart, PiLp.toLp_apply, Matrix.cons_val] at h0
    have h1 := abs_chartX_sub_lt i a
    have h2 := abs_chartX_sub_lt j b
    rw [h0] at h2
    have h3 := abs_sub_le (gap t i) (chartX t i a) (gap t j)
    rw [abs_sub_comm (gap t i) (chartX t i a)] at h3
    linarith [le_abs_gap_sub hij]

/-! ### The union -/

/-- **The reference configuration**: the part of space over the closed unit disc where the
defining function is nonnegative. -/
def refBody (t : ℕ) : Set E3 :=
  {q | q 0 ^ 2 + q 1 ^ 2 ≤ 1 ∧ 0 ≤ refFn t (q 0, q 1, q 2 ^ 2)}

/-- The solid torus is part of the configuration. -/
theorem closedTube_subset_refBody (t : ℕ) : (refTube t).closedTube ⊆ refBody t := by
  intro q hq
  rw [mem_closedTube_refTube] at hq
  have hT : 0 ≤ torusFn t (q 0) (q 1 ^ 2) := (sq_nonneg _).trans hq
  have h1 : q 0 ^ 2 + q 1 ^ 2 ≤ 1 := by
    by_contra h
    rw [not_le] at h
    have : torusFn t (q 0) (q 1 ^ 2) < 0 :=
      mul_neg_of_neg_of_pos (sub_neg.2 h) (by nlinarith [inner_lt_one t, inner_pos t])
    exact hT.not_gt this
  refine ⟨h1, ?_⟩
  have hb := base_pos t (q 0)
  have hu := sq_nonneg (q 2)
  have hω : bendSq (reach t) (level t (q 0) (q 1 ^ 2) (q 2 ^ 2)) ≤ 1 := by
    rw [← bendSq_one (one_lt_reach t)]
    exact (strictMono_bendSq (one_lt_reach t)).monotone (level_mem_Icc hu).2
  have hζ := Real.smoothTransition.nonneg (-2 * level t (q 0) (q 1 ^ 2) (q 2 ^ 2) - 1)
  simp only [refFn, depth_eq hu, sub_nonneg]
  refine hω.trans ?_
  rw [one_le_div (add_pos_of_pos_of_nonneg hb hu)]
  linarith

/-- Away from the inner circle the solid torus is tall. -/
theorem margin_sq_le_torusFn {x s : ℝ} (h : inner t ^ 2 + margin t / 4 < x ^ 2 + s)
    (h' : x ^ 2 + s ≤ inner t ^ 2 + margin t / 2) : margin t ^ 2 / 8 ≤ torusFn t x s := by
  have hm := margin_pos t
  have h1 : margin t / 2 ≤ 1 - (x ^ 2 + s) := by
    unfold margin at *
    linarith
  unfold torusFn
  nlinarith

/-- The sign of the defining function at a tunnel. -/
theorem refFn_nonneg_iff_tunnel {x y z Z : ℝ} {i : Fin t}
    (hi : cover ((x - gap t i) ^ 2 / widthSq t + z ^ 2 / heightSq t) ≠ 0)
    (hv : x ^ 2 + y ^ 2 ≤ inner t ^ 2 + margin t / 4)
    (hZ : y ^ 2 * (span t x - y ^ 2) = bendSq (reach t) (Z ^ 2) * (z ^ 2 + drop t x)) :
    0 ≤ refFn t (x, y, z ^ 2) ↔
      1 - 2 * cover ((x - gap t i) ^ 2 / widthSq t + z ^ 2 / heightSq t) ≤ Z ^ 2 := by
  have hu := sq_nonneg z
  set L := 1 - 2 * cover ((x - gap t i) ^ 2 / widthSq t + z ^ 2 / heightSq t)
  have hsum := coverSum_eq hu hi
  have hx : |x| ≤ 1 - 3 * rad t :=
    (abs_le_of_coverSum_ne_zero hu (hsum ▸ hi)).1
  have hP := drop_pos (hx.trans_lt (show 1 - 3 * rad t < inner t by
    unfold inner; linarith [rad_pos t]))
  have hlev : level t x (y ^ 2) (z ^ 2) = L := by
    rw [level, cutR_eq_one hv, hsum, mul_one]
  simp only [refFn, hlev, depth_eq hu, base_eq_drop hx, torusFn_add_drop, sub_nonneg, hZ]
  rcases le_or_gt L 0 with hL | hL
  · refine iff_of_true ?_ (hL.trans (sq_nonneg Z))
    have h1 : bendSq (reach t) L ≤ 0 := by
      rw [← bendSq_zero (reach t)]
      exact (strictMono_bendSq (one_lt_reach t)).monotone hL
    refine h1.trans (div_nonneg (add_nonneg (mul_nonneg ?_ (by positivity))
      (Real.smoothTransition.nonneg _)) (by positivity))
    exact (bendSq_nonneg_iff (one_lt_reach t)).2 (sq_nonneg Z)
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith), add_zero, add_comm (z ^ 2),
      mul_div_cancel_right₀ _ (by positivity)]
    exact (strictMono_bendSq (one_lt_reach t)).le_iff_le

/-- The squared length of the rescaled transverse coordinates on a chart. -/
theorem crossSq_chart (i : Fin t) (q : E3) :
    (chartX t i q - gap t i) ^ 2 / widthSq t + chartZ t q ^ 2 / heightSq t =
      bendSq (5 / 4) (q 0 ^ 2 + q 1 ^ 2) := by
  rw [← norm_crossPart_sq, Complex.sq_norm, Complex.normSq_apply, chartX, chartZ,
    add_sub_cancel_left, mul_pow, mul_pow, Real.sq_sqrt (widthSq_pos t).le,
    Real.sq_sqrt (heightSq_pos t).le, mul_div_cancel_left₀ _ (widthSq_pos t).ne',
    mul_div_cancel_left₀ _ (heightSq_pos t).ne', sq, sq]

/-- The profile of a tunnel on its chart. -/
theorem cover_chart (i : Fin t) (q : E3) :
    cover ((chartX t i q - gap t i) ^ 2 / widthSq t + chartZ t q ^ 2 / heightSq t) =
      1 - Real.smoothTransition (q 0 ^ 2 + q 1 ^ 2) := by
  rw [crossSq_chart, cover_eq (bendSq_sq_lt (by norm_num) _), unbendSq_bendSq (by norm_num)]

/-- The tunnels are part of the configuration. -/
theorem refChart_mem_refBody (i : Fin t) {q : E3} (hq : q ∈ tunnelModel) :
    refChart t i q ∈ refBody t := by
  rcases le_or_gt 1 |q 2| with h1 | h1
  · exact closedTube_subset_refBody t ((refChart_mem_closedTube_iff i q).2 h1)
  have hZ : q 2 ^ 2 < 1 := by
    rw [← sq_abs]
    exact pow_lt_one₀ (abs_nonneg _) h1 two_ne_zero
  have hT := torusFn_chart i q
  obtain ⟨-, hle⟩ := chartY_spec i q
  have hω : bendSq (reach t) (q 2 ^ 2) < 1 := by
    rw [← bendSq_one (one_lt_reach t)]
    exact strictMono_bendSq (one_lt_reach t) hZ
  have hN : 0 < chartZ t q ^ 2 + drop t (chartX t i q) :=
    add_pos_of_nonneg_of_pos (sq_nonneg _) (drop_chartX_pos i q).1
  have hlow : torusFn t (chartX t i q) (chartY t i q ^ 2) < chartZ t q ^ 2 := by nlinarith
  have hv : chartX t i q ^ 2 + chartY t i q ^ 2 ≤ inner t ^ 2 + margin t / 4 := by
    by_contra hlt
    rw [not_le] at hlt
    have h2 := margin_sq_le_torusFn hlt (by unfold span margin at *; linarith)
    linarith [chartZ_sq_le t q, pow_pos (margin_pos t) 2]
  refine ⟨?_, ?_⟩
  · simp only [refChart, PiLp.toLp_apply, Matrix.cons_val]
    unfold margin at hv
    nlinarith [inner_lt_one t, inner_pos t]
  simp only [refChart, PiLp.toLp_apply, Matrix.cons_val]
  rw [tunnelModel, mem_ofPred_eq] at hq
  have hi : cover ((chartX t i q - gap t i) ^ 2 / widthSq t + chartZ t q ^ 2 / heightSq t) ≠ 0 :=
    fun h0 => by
      rw [cover_chart, sub_eq_zero] at h0
      rw [← h0] at hq
      exact hq.not_gt (add_lt_of_lt_of_nonpos hZ (by norm_num))
  rw [refFn_nonneg_iff_tunnel (Z := q 2) hi hv (by rw [← torusFn_add_drop, hT]), cover_chart]
  exact sub_le_iff_le_add.2 hq

/-- The configuration is covered by the solid torus and the tunnels. -/
theorem exists_refChart_eq {p : E3} (hp : p ∈ refBody t)
    (hout : p ∉ (refTube t).closedTube) : ∃ i, ∃ q ∈ tunnelModel, refChart t i q = p := by
  obtain ⟨hp1, hp2⟩ := hp
  rw [mem_closedTube_refTube, not_le] at hout
  have hu := sq_nonneg (p 2)
  have hb := base_pos t (p 0)
  have hne : cutR t (p 0 ^ 2 + p 1 ^ 2) * coverSum t (p 0) (p 2 ^ 2) ≠ 0 := fun h0 => by
    have hl : level t (p 0) (p 1 ^ 2) (p 2 ^ 2) = 1 := by rw [level, mul_assoc, h0]; ring
    simp only [refFn, hl, depth_eq hu, bendSq_one (one_lt_reach t)] at hp2
    rw [Real.smoothTransition.zero_of_nonpos (by norm_num), add_zero, sub_nonneg,
      one_le_div (by linarith)] at hp2
    linarith
  obtain ⟨hcR, hcS⟩ := mul_ne_zero_iff.1 hne
  obtain ⟨hx, hh⟩ := abs_le_of_coverSum_ne_zero hu hcS
  obtain ⟨i, hi⟩ := exists_of_coverSum_ne_zero hcS
  have hv : p 0 ^ 2 + p 1 ^ 2 ≤ inner t ^ 2 + margin t / 4 := by
    by_contra hlt
    rw [not_le] at hlt
    have h2 := margin_sq_le_torusFn hlt (not_lt.1 fun h => hcR (cutR_eq_zero h.le))
    rw [heightSq] at hh
    linarith [pow_pos (margin_pos t) 2]
  have hP := drop_pos (hx.trans_lt (show 1 - 3 * rad t < inner t by
    unfold inner; exact sub_lt_sub_left (mul_lt_mul_of_pos_right (by norm_num) (rad_pos t)) _))
  have hN : 0 < p 2 ^ 2 + drop t (p 0) := by positivity
  have hle : 2 * p 1 ^ 2 ≤ span t (p 0) := by
    unfold span
    unfold margin at hv
    linarith [margin_pos t, show margin t = 1 - inner t ^ 2 from rfl]
  set b : ℂ := Complex.equivRealProdCLM.symm
    ((p 0 - gap t i) / √(widthSq t), p 2 / √(heightSq t)) with hb_def
  have hb1 : ‖b‖ ^ 2 =
      (p 0 - gap t i) ^ 2 / widthSq t + p 2 ^ 2 / heightSq t := by
    rw [Complex.sq_norm, Complex.normSq_apply, hb_def, Complex.equivRealProdCLM_symm_apply_re,
      Complex.equivRealProdCLM_symm_apply_im, ← sq, ← sq, div_pow, div_pow,
      Real.sq_sqrt (widthSq_pos t).le, Real.sq_sqrt (heightSq_pos t).le]
  have hb2 : ‖b‖ ^ 2 < 5 / 4 := by
    rw [hb1]
    refine lt_trans (not_le.1 fun h1 => hi (cover_eq_zero h1)) (by norm_num)
  set ξ : ℝ := p 1 * √((span t (p 0) - p 1 ^ 2) / (p 2 ^ 2 + drop t (p 0))) with hξ_def
  have hξ : ξ ^ 2 * (p 2 ^ 2 + drop t (p 0)) = p 1 ^ 2 * (span t (p 0) - p 1 ^ 2) := by
    rw [hξ_def, mul_pow, Real.sq_sqrt (div_nonneg (by nlinarith) hN.le), mul_assoc,
      div_mul_cancel₀ _ hN.ne']
  have hξ1 : ξ ^ 2 < 1 := by
    have := torusFn_add_drop t (p 0) (p 1 ^ 2)
    nlinarith
  have hξr : ‖ξ‖ ^ 2 < reach t := by
    rw [Real.norm_eq_abs, sq_abs]
    exact hξ1.trans (one_lt_reach t)
  set q : E3 := !₂[(unbend (5 / 4) b).re, (unbend (5 / 4) b).im, unbend (reach t) ξ] with hq_def
  have hcross : crossPart q = b := by
    rw [crossPart, hq_def]
    simp only [Matrix.cons_val]
    rw [show Complex.equivRealProdCLM.symm ((unbend (5 / 4) b).re, (unbend (5 / 4) b).im) =
        unbend (5 / 4) b by apply Complex.ext <;> simp,
      bend_unbend (by norm_num) hb2]
  have hX : chartX t i q = p 0 := by
    rw [chartX, hcross, hb_def, Complex.equivRealProdCLM_symm_apply_re]
    field_simp [(Real.sqrt_pos.2 (widthSq_pos t)).ne']
    exact add_sub_cancel _ _
  have hZ : chartZ t q = p 2 := by
    rw [chartZ, hcross, hb_def, Complex.equivRealProdCLM_symm_apply_im,
      mul_div_cancel₀ _ (Real.sqrt_pos.2 (heightSq_pos t)).ne']
  have hl : alongPart t q = ξ := by
    rw [alongPart, hq_def]
    simp only [Matrix.cons_val]
    exact bend_unbend (one_lt_reach t) hξr
  have hY : chartY t i q = p 1 := by
    have hsq : √(span t (p 0) ^ 2 - chartProd t i q) = span t (p 0) - 2 * p 1 ^ 2 := by
      rw [chartProd, hl, hX, hZ, hξ, ← Real.sqrt_sq (sub_nonneg.2 hle)]
      congr 1
      ring
    have hd : 0 < span t (p 0) - p 1 ^ 2 := by
      have : 0 < span t (p 0) := hX ▸ (drop_chartX_pos i q).2
      linarith
    rw [chartY, hX, hsq, hl, hZ, hξ_def, mul_assoc, mul_assoc, ← Real.sqrt_mul (by positivity),
      ← Real.sqrt_mul (by positivity)]
    rw [show (span t (p 0) - p 1 ^ 2) / (p 2 ^ 2 + drop t (p 0)) *
        ((p 2 ^ 2 + drop t (p 0)) *
          (2 / (span t (p 0) + (span t (p 0) - 2 * p 1 ^ 2)))) = 1 by
        rw [show span t (p 0) + (span t (p 0) - 2 * p 1 ^ 2) = 2 * (span t (p 0) - p 1 ^ 2) by ring]
        field_simp,
      Real.sqrt_one, mul_one]
  refine ⟨i, q, ?_, ?_⟩
  · have hkey := (refFn_nonneg_iff_tunnel (Z := q 2) hi hv (by
      rw [← alongPart_sq, hl, hξ])).1 hp2
    rw [← hX, ← hZ, cover_chart] at hkey
    rw [tunnelModel, mem_ofPred_eq]
    exact sub_le_iff_le_add.1 hkey
  · ext j
    fin_cases j <;> simp only [refChart, PiLp.toLp_apply, Matrix.cons_val, Fin.reduceFinMk]
    exacts [hX, hY, hZ]

/-- **The reference configuration** is the closed tube with the tunnels. -/
theorem refBody_eq (t : ℕ) :
    (refTube t).closedTube ∪ ⋃ i, refChart t i '' tunnelModel = refBody t := by
  ext p
  constructor
  · rintro (h | h)
    · exact closedTube_subset_refBody t h
    · obtain ⟨i, q, hq, rfl⟩ := mem_iUnion.1 h
      exact refChart_mem_refBody i hq
  · intro h
    by_cases hout : p ∈ (refTube t).closedTube
    · exact Or.inl hout
    · obtain ⟨i, q, hq, rfl⟩ := exists_refChart_eq h hout
      exact Or.inr (mem_iUnion.2 ⟨i, mem_image_of_mem _ hq⟩)

end Manifold3.TunnelFilling
