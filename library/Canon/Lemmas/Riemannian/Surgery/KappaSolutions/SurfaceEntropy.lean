/-
The upper bound for the Harnack integral of a positively curved closed surface.
-/
import Canon.Lemmas.Riemannian.Global.LapIntegral
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.SurfaceEntropy.HeatFlow
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.SurfaceNoncompact.CurvatureMass

/-!
# The Harnack integral of a closed surface

For a closed connected surface with `R > 0`, with `c = ∫ R`, `A` the area and `L = log R`, the
integral `Z = ∫ R (ΔL + R)` is at most `c² / A`: since `Z = ∫ R² - ∫ R |dL|²` this says that the
variance of `R` is at most `∫ R |dL|²`. The variance is tested against Laplacians, which are dense
modulo constants, and Bochner's formula gives `∫ R |dφ|² ≤ ∫ (Δφ)²`.

* `Riemannian.Global.integral_scal_mul_gradInner_le`: `∫ R |df|² ≤ ∫ (Δf)²`.
* `Riemannian.Global.integral_sq_scal_sub_le`: the variance of `R` is at most `∫ R |dL|²`.
* `Riemannian.Global.integral_scal_mul_harnack_le`: `Z ≤ c² / A`.
-/

open scoped Manifold ContDiff Topology
open Bundle MeasureTheory Set Filter

namespace Riemannian.Global

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
  [IsManifold (𝓡 2) ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  (g : ContMDiffRiemannianMetric (𝓡 2) ∞ (EuclideanSpace ℝ (Fin 2))
    (fun x : M => TangentSpace (𝓡 2) x))

/-- **Bochner's inequality integrated**: `∫ R |df|² ≤ ∫ (Δf)²` on a closed surface. -/
theorem integral_scal_mul_gradInner_le {f : M → ℝ} (hf : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ f) :
    ∫ x, scal g x * gradInner g f f x ∂(Riemannian.volumeMeasure g) ≤
      ∫ x, lap g f x ^ 2 ∂(Riemannian.volumeMeasure g) := by
  have ha := contMDiff_lap g hf
  have hP := contMDiff_gradInner g hf hf
  have hi := fun {F : M → ℝ} (hF : Continuous F) => integrable_of_continuous g hF
  have hc1 : Continuous fun x => lap g f x ^ 2 := ha.continuous.pow 2
  have hc2 : Continuous fun x => gradInner g f (lap g f) x :=
    (contMDiff_gradInner g hf ha).continuous
  have hc3 : Continuous fun x => scal g x * gradInner g f f x :=
    (contMDiff_scal g).continuous.mul hP.continuous
  have h1 : ∫ x, gradInner g f (lap g f) x ∂(Riemannian.volumeMeasure g) =
      -∫ x, lap g f x ^ 2 ∂(Riemannian.volumeMeasure g) := by
    have h := integral_mul_lap g ha hf
    have hcomm : ∀ x, gradInner g f (lap g f) x = gradInner g (lap g f) f x := fun x =>
      Coord.gradInner_comm (isMetricOn_chartG g x) _ _ _
    simp only [hcomm, pow_two]
    linarith
  have h2 : ∫ x, (lap g f x ^ 2 + 2 * gradInner g f (lap g f) x + scal g x * gradInner g f f x)
      ∂(Riemannian.volumeMeasure g) ≤ ∫ x, lap g (gradInner g f f) x ∂(Riemannian.volumeMeasure g) :=
    integral_mono (hi (by fun_prop)) (hi (contMDiff_lap g hP).continuous)
      (le_lap_gradInner_self_of_two g hf)
  rw [integral_lap_eq_zero g hP, integral_add (hi (by fun_prop)) (hi hc3),
    integral_add (hi hc1) (hi (by fun_prop)), integral_const_mul, h1] at h2
  linarith

omit [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- The differential of `R` is `R` times that of `log R`. -/
theorem gradInner_scal_eq_mul (hR : ∀ x, 0 < scal g x) (h : M → ℝ) (x : M) :
    gradInner g (scal g) h x = scal g x * gradInner g (Real.log ∘ scal g) h x := by
  set c := chartAt (EuclideanSpace ℝ (Fin 2)) x
  have hd : DifferentiableAt ℝ (scal g ∘ c.symm) (chartPt x) :=
    Coord.differentiableAt_of_contDiffOn c.open_target
      (contDiffOn_comp_symm (chart_mem_atlas _ x) (contMDiff_scal g)) (chartPt_mem x)
  have hx : (scal g ∘ c.symm) (chartPt x) = scal g x :=
    congrArg (scal g) (c.left_inv (mem_chart_source _ x))
  have h := Coord.gradInner_comp_left (g := chartG g x) (h := h ∘ c.symm) hd
    (Real.hasDerivAt_log (hx.trans_ne (hR x).ne'))
  rw [hx] at h
  simp only [gradInner, Function.comp_assoc]
  rw [h, ← mul_assoc, mul_inv_cancel₀ (hR x).ne', one_mul]

variable [ConnectedSpace M] (hR : ∀ x, 0 < scal g x)
include hR

/-- **The variance of the curvature** of a closed connected surface with `R > 0` is at most
`∫ R |d log R|²`. -/
theorem integral_sq_scal_sub_le :
    ∫ x, (scal g x - (∫ y, scal g y ∂(Riemannian.volumeMeasure g)) /
        (Riemannian.volumeMeasure g).real univ) ^ 2 ∂(Riemannian.volumeMeasure g) ≤
      ∫ x, scal g x * gradInner g (Real.log ∘ scal g) (Real.log ∘ scal g) x
        ∂(Riemannian.volumeMeasure g) := by
  set μ := Riemannian.volumeMeasure g with hμ
  have hfin : IsFiniteMeasure μ := isFiniteMeasure_volumeMeasure g
  have hi : ∀ {F : M → ℝ}, Continuous F → Integrable F μ := fun hF => integrable_of_continuous g hF
  set A := μ.real univ
  have hA : 0 < A := ENNReal.toReal_pos (volumeMeasure_pos_of_isOpen g isOpen_univ univ_nonempty).ne'
    (measure_lt_top μ univ).ne
  set r := (∫ y, scal g y ∂μ) / A with hr
  have hL : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (Real.log ∘ scal g) := fun z =>
    (Real.contDiffAt_log.2 (hR z).ne').contMDiffAt.comp z (contMDiff_scal g z)
  set D := ∫ x, scal g x * gradInner g (Real.log ∘ scal g) (Real.log ∘ scal g) x ∂μ
  set w : M → ℝ := fun x => scal g x - r
  have hw : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ w := (contMDiff_scal g).sub contMDiff_const
  have hRc := (contMDiff_scal g).continuous
  have hwc := hw.continuous
  have hw0 : ∫ x, w x ∂μ = 0 := by
    simp only [w]
    rw [integral_sub (hi hRc) (hi continuous_const), integral_const, smul_eq_mul, hr]
    field_simp
    ring
  set W := ∫ x, |w x| ∂μ
  have key : ∀ ε, 0 < ε → ε < 1 → ∫ x, w x ^ 2 ∂μ ≤ ε * W + (D + (D + ε * A) / (1 - ε)) / 2 := by
    intro ε hε hε1
    obtain ⟨φ, κ, hφ, hle⟩ := exists_lap_add_near_const g hR hw hε
    set a := lap g φ
    set e := fun x => a x + w x - κ
    have hac : Continuous a := (contMDiff_lap g hφ).continuous
    have hec : Continuous e := (hac.add hwc).sub continuous_const
    have ha0 : ∫ x, a x ∂μ = 0 := integral_lap_eq_zero g hφ
    set S := ∫ x, a x ^ 2 ∂μ
    -- the test against the Laplacian
    have hwa : -∫ x, w x * a x ∂μ ≤ (D + S) / 2 := by
      have hdw : ∀ x, gradInner g w φ x = scal g x * gradInner g (Real.log ∘ scal g) φ x := by
        intro x
        rw [← gradInner_scal_eq_mul g hR]
        simp only [gradInner, Coord.gradInner]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        congr 2
        simp only [Coord.pd, w, Function.comp_def, fderiv_sub_const]
      rw [integral_mul_lap g hw hφ, neg_neg]
      simp only [hdw]
      have hcL : Continuous fun x =>
          scal g x * gradInner g (Real.log ∘ scal g) (Real.log ∘ scal g) x :=
        hRc.mul (contMDiff_gradInner g hL hL).continuous
      have hcφ : Continuous fun x => scal g x * gradInner g φ φ x :=
        hRc.mul (contMDiff_gradInner g hφ hφ).continuous
      calc ∫ x, scal g x * gradInner g (Real.log ∘ scal g) φ x ∂μ
          ≤ ∫ x, (scal g x * gradInner g (Real.log ∘ scal g) (Real.log ∘ scal g) x / 2 +
              scal g x * gradInner g φ φ x / 2) ∂μ :=
            integral_mono (hi (hRc.mul (contMDiff_gradInner g hL hφ).continuous))
              (hi (by fun_prop)) fun x => by
                have h := (le_abs_self _).trans (abs_gradInner_le g one_pos (Real.log ∘ scal g) φ x)
                have := mul_le_mul_of_nonneg_left h (hR x).le
                linarith
        _ = (D + ∫ x, scal g x * gradInner g φ φ x ∂μ) / 2 := by
            rw [integral_add (hi (by fun_prop)) (hi (by fun_prop)), integral_div, integral_div,
              add_div]
        _ ≤ (D + S) / 2 := by linarith [integral_scal_mul_gradInner_le g hφ]
    -- the square of the Laplacian
    have hS : S = -∫ x, w x * a x ∂μ + ∫ x, a x * e x ∂μ := by
      have : ∀ x, a x * e x = (a x ^ 2 + w x * a x) - κ * a x := fun x => by simp only [e]; ring
      simp only [this]
      rw [integral_sub (hi (by fun_prop)) (hi (by fun_prop)),
        integral_add (hi (by fun_prop)) (hi (by fun_prop)), integral_const_mul, ha0]
      ring
    have hae : ∫ x, a x * e x ∂μ ≤ (ε * S + ε * A) / 2 := by
      calc ∫ x, a x * e x ∂μ ≤ ∫ x, (ε * a x ^ 2 + ε) / 2 ∂μ :=
            integral_mono (hi (by fun_prop)) (hi (by fun_prop)) fun x => by
              have h := abs_le.1 (hle x)
              nlinarith [sq_nonneg (a x - 1), sq_nonneg (a x + 1),
                mul_nonneg (sub_nonneg.2 h.2) (sq_nonneg (a x + 1)),
                mul_nonneg (show 0 ≤ e x + ε by simp only [e]; linarith) (sq_nonneg (a x - 1))]
        _ = _ := by
            rw [integral_div, integral_add (hi (by fun_prop)) (hi continuous_const),
              integral_const_mul, integral_const, smul_eq_mul, mul_comm A]
    have hSle : S ≤ (D + ε * A) / (1 - ε) := by
      rw [le_div_iff₀ (by linarith)]
      linarith
    have hww : ∫ x, w x ^ 2 ∂μ = ∫ x, w x * e x ∂μ - ∫ x, w x * a x ∂μ := by
      have : ∀ x, w x * e x = (w x * a x + w x ^ 2) - κ * w x := fun x => by simp only [e]; ring
      simp only [this]
      rw [integral_sub (hi (by fun_prop)) (hi (by fun_prop)),
        integral_add (hi (by fun_prop)) (hi (by fun_prop)), integral_const_mul, hw0]
      ring
    have hwe : ∫ x, w x * e x ∂μ ≤ ε * W := by
      rw [← integral_const_mul]
      refine integral_mono (hi (by fun_prop)) (hi (by fun_prop)) fun x => ?_
      refine (le_abs_self _).trans ?_
      rw [abs_mul, mul_comm ε]
      exact mul_le_mul_of_nonneg_left (hle x) (abs_nonneg _)
    linarith
  have hlim : Tendsto (fun ε : ℝ => ε * W + (D + (D + ε * A) / (1 - ε)) / 2) (𝓝[>] 0) (𝓝 D) := by
    have : ContinuousAt (fun ε : ℝ => ε * W + (D + (D + ε * A) / (1 - ε)) / 2) 0 := by
      fun_prop (disch := norm_num)
    simpa using this.tendsto.mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one (α := ℝ))] with ε hε using key ε hε.1 hε.2

/-- **The bound for the Harnack integral.** On a closed connected surface with `R > 0`,
`∫ R (Δ log R + R) ≤ (∫ R)² / area`. -/
theorem integral_scal_mul_harnack_le :
    ∫ x, scal g x * (lap g (Real.log ∘ scal g) x + scal g x) ∂(Riemannian.volumeMeasure g) ≤
      (∫ x, scal g x ∂(Riemannian.volumeMeasure g)) ^ 2 /
        (Riemannian.volumeMeasure g).real univ := by
  set μ := Riemannian.volumeMeasure g
  have hfin : IsFiniteMeasure μ := isFiniteMeasure_volumeMeasure g
  have hi : ∀ {F : M → ℝ}, Continuous F → Integrable F μ := fun hF => integrable_of_continuous g hF
  have hA : 0 < μ.real univ := ENNReal.toReal_pos
    (volumeMeasure_pos_of_isOpen g isOpen_univ univ_nonempty).ne' (measure_lt_top μ univ).ne
  have hL : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (Real.log ∘ scal g) := fun z =>
    (Real.contDiffAt_log.2 (hR z).ne').contMDiffAt.comp z (contMDiff_scal g z)
  have hRc := (contMDiff_scal g).continuous
  have hlc := (contMDiff_lap g hL).continuous
  have hgreen := integral_mul_lap g (contMDiff_scal g) hL
  simp only [gradInner_scal_eq_mul g hR] at hgreen
  set c := ∫ x, scal g x ∂μ
  have hsq : ∀ x, (scal g x - c / μ.real univ) ^ 2 =
      (scal g x ^ 2 - 2 * (c / μ.real univ) * scal g x) + (c / μ.real univ) ^ 2 := fun x => by ring
  have h := integral_sq_scal_sub_le g hR
  change ∫ x, (scal g x - c / μ.real univ) ^ 2 ∂μ ≤ _ at h
  simp only [hsq] at h
  rw [integral_add (hi (by fun_prop)) (hi continuous_const),
    integral_sub (hi (by fun_prop)) (hi (by fun_prop)), integral_const_mul, integral_const,
    smul_eq_mul] at h
  have hs : ∀ x, scal g x * (lap g (Real.log ∘ scal g) x + scal g x) =
      scal g x * lap g (Real.log ∘ scal g) x + scal g x ^ 2 := fun x => by ring
  simp only [hs]
  rw [integral_add (hi (by fun_prop)) (hi (by fun_prop)), hgreen]
  have hid : 2 * (c / μ.real univ) * c - μ.real univ * (c / μ.real univ) ^ 2 = c ^ 2 / μ.real univ := by
    field_simp
    ring
  linarith

end Riemannian.Global
