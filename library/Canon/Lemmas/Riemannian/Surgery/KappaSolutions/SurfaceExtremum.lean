/-
The area of small superlevel sets at an umbilic maximum, and superlevel sets at a regular point.
-/
import Canon.Lemmas.Riemannian.Coordinate.Frame
import Canon.Lemmas.Riemannian.Global.CompactSupport
import Canon.Lemmas.Riemannian.LocalModels
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Functions near a critical point with pure-trace Hessian, and near a regular point

* `Riemannian.Coord.volDensity_mul_volume_le`: the ellipsoid `{g y v v ≤ ρ}` has the volume of a
  Euclidean ball of radius `√ρ` for the density at `y`.
* `Riemannian.Coord.eventually_quadratic_expansion`: at a critical point with Hessian `-k g` a
  function is `f y - (k / 2) g y (z - y) (z - y)` up to a small multiple of that form.
* `Riemannian.Global.exists_isOpen_measure_superlevel`: on a surface, the area near such a point of
  `{L p - ε ≤ L}` is asymptotic to `2 V ε / k`, `V` the area of the Euclidean unit disc.
* `Riemannian.Global.exists_preconnected_upper`: near a regular point the part above the level is
  connected and not empty.
-/

open scoped Manifold ContDiff Topology
open Bundle MeasureTheory Set Filter
open Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)

namespace Riemannian

namespace Coord

variable {n : ℕ} {g : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ} {U : Set (Space n)} {y : Space n}

/-- For the density at `y`, the ellipsoid `{g y v v ≤ ρ}` has the volume of the Euclidean ball of
radius `√ρ`. -/
theorem volDensity_mul_volume_le (hg : IsMetricOn g U) (hy : y ∈ U) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    volDensity g y * volume.real {z : Space n | g y (z - y) (z - y) ≤ ρ} =
      √ρ ^ n * volume.real (Metric.closedBall (0 : Space n) 1) := by
  obtain ⟨E, F, hE, hF, hEF⟩ := exists_frame hg hy
  have hdet : F.det ^ 2 = (gram g y).det := by
    have : gram g y = F.transpose * F := Matrix.ext fun i j => by
      simp [Matrix.mul_apply, hF]
    rw [this, Matrix.det_mul, Matrix.det_transpose, sq]
  have hvol : volDensity g y = |F.det| := by
    rw [volDensity, ← hdet, Real.sqrt_sq_eq_abs]
  set A : Space n →ₗ[ℝ] Space n := Matrix.toEuclideanLin F
  have hA : LinearMap.det A = F.det := by
    simp [A, Matrix.toEuclideanLin, Matrix.toLpLin_eq_toLin, LinearMap.det_toLin]
  have hne : F.det ≠ 0 := fun h => by
    have := det_gram_pos hg hy
    rw [← hdet, h] at this
    simp at this
  have hq : ∀ v, g y v v = ‖A v‖ ^ 2 := fun v => by
    rw [apply_self_eq_sum_sq hF, EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg
      fun _ _ => sq_nonneg _)]
    exact Finset.sum_congr rfl fun s _ => by
      simp [A, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct, sq_abs]
  have hset : {z : Space n | g y (z - y) (z - y) ≤ ρ} =
      (fun z => z + -y) ⁻¹' (A ⁻¹' Metric.closedBall 0 √ρ) := by
    ext z
    simp only [mem_ofPred_eq, mem_preimage, mem_closedBall_zero_iff, ← sub_eq_add_neg, hq]
    rw [Real.le_sqrt (norm_nonneg _) hρ]
  rw [measureReal_def, measureReal_def, hset, measure_preimage_add_right,
    Measure.addHaar_preimage_linearMap volume (by rw [hA]; exact hne), hA,
    Measure.addHaar_closedBall volume _ (Real.sqrt_nonneg ρ), Measure.addHaar_unitClosedBall_eq_addHaar_unitBall,
    finrank_euclideanSpace_fin, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg _), ENNReal.toReal_ofReal (by positivity), hvol, abs_inv]
  field_simp

/-- **Second-order expansion.** At a critical point with Hessian `-k g` a smooth function is
`f y - (k / 2) g y (z - y) (z - y)` up to any multiple of that form, near the point. -/
theorem eventually_quadratic_expansion (hg : IsMetricOn g U) (hy : y ∈ U) {f : Space n → ℝ}
    (hf : ContDiffOn ℝ ∞ f U) {k : ℝ} (h1 : ∀ i, pd i f y = 0)
    (h2 : ∀ i j, hess g f i j y = -k * gram g y i j) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ z in 𝓝 y, |f z - f y + k / 2 * g y (z - y) (z - y)| ≤ η * g y (z - y) (z - y) := by
  obtain ⟨m, hm, hmle⟩ := LocalModels.exists_pos_mul_sq_le (g y) (hg.pos y hy)
  have hf1 : fderiv ℝ f y = 0 := ContinuousLinearMap.ext fun v => by
    rw [fderiv_apply_eq_sum f y v]
    simp [h1]
  set G := g y
  have hdd : HasFDerivAt (fderiv ℝ f) (-(k • G)) y := by
    have hd : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) y) y :=
      (((hf.contDiffAt (hg.isOpen.mem_nhds hy)).fderiv_right (m := 1)
        (WithTop.coe_le_coe.2 le_top)).differentiableAt (by simp)).hasFDerivAt
    have e : fderiv ℝ (fderiv ℝ f) y = -(k • G) := by
      have hb : ∀ a b, fderiv ℝ (fderiv ℝ f) y (vec a) (vec b) = -(k * G (vec a) (vec b)) := by
        intro a b
        have h := h2 a b
        simp only [hess, cov1, h1, mul_zero, Finset.sum_const_zero, sub_zero, neg_mul] at h
        refine Eq.trans ?_ h
        show _ = fderiv ℝ (fun z => fderiv ℝ f z (vec b)) y (vec a)
        rw [(hd.clm_apply (hasFDerivAt_const (vec b) y)).fderiv]
        simp
      refine ContinuousLinearMap.ext fun u => ContinuousLinearMap.ext fun w => ?_
      conv_lhs => rw [← sum_smul_vec u, ← sum_smul_vec w]
      conv_rhs => rw [← sum_smul_vec u, ← sum_smul_vec w]
      simp [hb]
    exact e ▸ hd
  set φ : Space n → ℝ := fun z => f z - f y + k / 2 * G (z - y) (z - y)
  have hφ' : ∀ z ∈ U, HasFDerivAt φ (fderiv ℝ f z + k • G (z - y)) z := fun z hz => by
    have hq : HasFDerivAt (fun w => G (w - y) (w - y)) ((2 : ℝ) • G (z - y)) z := by
      have h := (G.hasFDerivAt.comp z ((hasFDerivAt_id z).sub_const y)).clm_apply
        ((hasFDerivAt_id z).sub_const y)
      refine h.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
      simp only [Function.comp_apply, id, ContinuousLinearMap.comp_id, add_apply, smul_apply,
        ContinuousLinearMap.flip_apply, smul_eq_mul]
      rw [show G v (z - y) = G (z - y) v from hg.symm y _ _]
      ring
    have h := ((differentiableAt_of_contDiffOn hg.isOpen hf hz).hasFDerivAt.sub_const (f y)).add
      (hq.const_mul (k / 2))
    refine h.congr_fderiv ?_
    rw [smul_smul, div_mul_cancel₀ k two_ne_zero]
  have hlittle : ∀ᶠ z in 𝓝 y, ‖fderiv ℝ f z + k • G (z - y)‖ ≤ η * m * ‖z - y‖ := by
    filter_upwards [hdd.isLittleO.def (mul_pos hη hm)] with z hz
    simpa [hf1, neg_apply, smul_apply] using hz
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1
    (hlittle.and (hg.isOpen.eventually_mem hy))
  filter_upwards [Metric.ball_mem_nhds y hr] with z hz
  rw [Metric.mem_ball, dist_eq_norm] at hz
  have hsub : Metric.closedBall y ‖z - y‖ ⊆ Metric.ball y r :=
    Metric.closedBall_subset_ball hz
  have hbound := (convex_closedBall y ‖z - y‖).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f := φ) (C := η * m * ‖z - y‖) (fun w hw => (hφ' w (hball w (hsub hw)).2).hasFDerivWithinAt)
    (fun w hw => ((hball w (hsub hw)).1).trans (mul_le_mul_of_nonneg_left
      (by simpa [Metric.mem_closedBall, dist_eq_norm] using hw) (by positivity)))
    (Metric.mem_closedBall_self (norm_nonneg _)) (by simp [Metric.mem_closedBall, dist_eq_norm] :
      z ∈ Metric.closedBall y ‖z - y‖)
  have hy0 : φ y = 0 := by simp [φ]
  rw [Real.norm_eq_abs, hy0, sub_zero] at hbound
  refine hbound.trans ?_
  calc η * m * ‖z - y‖ * ‖z - y‖ = η * (m * ‖z - y‖ ^ 2) := by ring
    _ ≤ η * G (z - y) (z - y) := mul_le_mul_of_nonneg_left (hmle _) hη.le

/-- Where a squared differential vanishes the differential vanishes. -/
theorem pd_eq_zero_of_gradInner_eq_zero (hg : IsMetricOn g U) (hy : y ∈ U) {f : Space n → ℝ}
    (h : gradInner g f f y = 0) (i : Fin n) : pd i f y = 0 := by
  obtain ⟨E, F, hE, -, hEF⟩ := exists_frame hg hy
  rw [gradInner, sum_frame_mul hE, Finset.sum_eq_zero_iff_of_nonneg
    fun p _ => mul_self_nonneg _] at h
  calc pd i f y = ∑ a, (∑ p, E a p * F p i) * pd a f y := by simp [hEF]
    _ = ∑ p, F p i * ∑ a, E a p * pd a f y := by
        simp only [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun a _ => by ring
    _ = 0 := Finset.sum_eq_zero fun p hp => by rw [mul_self_eq_zero.1 (h p hp), mul_zero]

end Coord

namespace Global

section Surface

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
  [IsManifold (𝓡 2) ∞ M] [MeasurableSpace M] [BorelSpace M]
  (g : ContMDiffRiemannianMetric (𝓡 2) ∞ (EuclideanSpace ℝ (Fin 2))
    (fun x : M => TangentSpace (𝓡 2) x))

/-- **Area at a maximum with pure-trace Hessian.** If `dL = 0` and `Hess L = -k g`, `k > 0`, at `p`,
then near `p` the point is a strict maximum and the area of `{L p - ε ≤ L}` is asymptotic to
`2 V ε / k`, with `V` the area of the Euclidean unit disc. -/
theorem exists_isOpen_measure_superlevel {L : M → ℝ} (hL : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ L) {p : M}
    (h1 : gradInner g L L p = 0) {k : ℝ} (hk : 0 < k)
    (h2 : ∀ i j, Coord.hess (chartG g p) (L ∘ (chartAt (EuclideanSpace ℝ (Fin 2)) p).symm) i j
      (chartPt p) = -k * Coord.gram (chartG g p) (chartPt p) i j)
    {η : ℝ} (hη : 0 < η) {W : Set M} (hW : W ∈ 𝓝 p) :
    ∃ O ⊆ W, IsOpen O ∧ p ∈ O ∧ (∀ x ∈ O, x ≠ p → L x < L p) ∧ ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      |(Riemannian.volumeMeasure g).real (O ∩ L ⁻¹' Icc (L p - ε) (L p)) -
        2 * volume.real (Metric.closedBall (0 : Coord.Space 2) 1) / k * ε| ≤ η * ε := by
  set c := chartAt (EuclideanSpace ℝ (Fin 2)) p
  set y₀ : Coord.Space 2 := chartPt p
  set V := volume.real (Metric.closedBall (0 : Coord.Space 2) 1)
  have hc := chart_mem_atlas (EuclideanSpace ℝ (Fin 2)) p
  have hg := isMetricOn_chartMetric g hc
  set G := chartMetric g.inner c
  have hy : y₀ ∈ c.target := c.map_source (mem_chart_source _ p)
  have hcp : c.symm y₀ = p := c.left_inv (mem_chart_source _ p)
  set f := L ∘ c.symm
  have hf : ContDiffOn ℝ ∞ f c.target := contDiffOn_comp_symm hc hL
  have hfy : f y₀ = L p := congrArg L hcp
  set d₀ := Coord.volDensity G y₀
  have hd₀ : 0 < d₀ := Coord.volDensity_pos hg hy
  obtain ⟨m, hm, hmle⟩ := LocalModels.exists_pos_mul_sq_le (G y₀) (hg.pos y₀ hy)
  have hV : 0 ≤ V := measureReal_nonneg
  set δ := min (1 / 3) (η / (6 * V / k + 1)) with hδ
  have hδ0 : 0 < δ := lt_min (by norm_num) (div_pos hη (by positivity))
  have hδ3 : δ ≤ 1 / 3 := min_le_left _ _
  have hδη : 6 * V / k * δ ≤ η := by
    have h : δ * (6 * V / k + 1) ≤ η := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
    nlinarith
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1
    ((Coord.eventually_quadratic_expansion hg hy hf
      (fun i => Coord.pd_eq_zero_of_gradInner_eq_zero hg hy h1 i) h2
      (mul_pos hδ0 (half_pos hk))).and ((c.open_target.eventually_mem hy).and
      (((c.continuousAt_symm hy).eventually_mem (hcp.symm ▸ hW)).and
      (((Coord.contDiffOn_volDensity hg).continuousOn.continuousAt
        (c.open_target.mem_nhds hy)).eventually_mem
        (Icc_mem_nhds (show (1 - δ) * d₀ < d₀ by nlinarith)
          (show d₀ < (1 + δ) * d₀ by nlinarith))))))
  set q : Coord.Space 2 → ℝ := fun z => G y₀ (z - y₀) (z - y₀)
  have hq0 : ∀ z, 0 ≤ q z := fun z => (by positivity : (0 : ℝ) ≤ m * ‖z - y₀‖ ^ 2).trans (hmle _)
  set O := c.symm '' Metric.ball y₀ r
  have hBt : Metric.ball y₀ r ⊆ c.target := fun z hz => (hball z hz).2.1
  have hO : IsOpen O := c.isOpen_image_symm_of_subset_target Metric.isOpen_ball hBt
  have hbd : ∀ z ∈ Metric.ball y₀ r,
      (1 - δ) * (k / 2) * q z ≤ L p - f z ∧ L p - f z ≤ (1 + δ) * (k / 2) * q z := fun z hz => by
    have h := abs_le.1 (hball z hz).1
    rw [hfy] at h
    simp only [q]
    constructor <;> linarith [h.1, h.2]
  refine ⟨O, ?_, hO, ⟨y₀, Metric.mem_ball_self hr, hcp⟩, ?_, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact (hball z hz).2.2.1
  · rintro _ ⟨z, hz, rfl⟩ hzp
    have hz0 : z - y₀ ≠ 0 := fun h => hzp (by rw [sub_eq_zero.1 h, hcp])
    have hq : 0 < q z := hg.pos y₀ hy _ hz0
    have h := (hbd z hz).1
    have hpos : 0 < (1 - δ) * (k / 2) * q z := by
      have : 0 < 1 - δ := by linarith
      positivity
    show f z < L p
    linarith
  have hsmall : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 2 * ε / ((1 - δ) * k) < m * r ^ 2 :=
    ((((continuous_const.mul continuous_id).div_const _).tendsto' (0 : ℝ) 0 (by simp)).mono_left
      nhdsWithin_le_nhds).eventually (eventually_lt_nhds (by positivity))
  filter_upwards [hsmall, self_mem_nhdsWithin] with ε hε (hε0 : 0 < ε)
  have h1δ : 0 < 1 - δ := by linarith
  set ρ₁ := 2 * ε / ((1 + δ) * k)
  set ρ₂ := 2 * ε / ((1 - δ) * k)
  have hρ₁ : 0 ≤ ρ₁ := by positivity
  have hρ₂ : 0 ≤ ρ₂ := by positivity
  have hρ : ρ₁ ≤ ρ₂ := by
    simp only [ρ₁, ρ₂]
    gcongr
    linarith
  have hsub₂ : {z | q z ≤ ρ₂} ⊆ Metric.ball y₀ r := fun z hz => by
    rw [Metric.mem_ball, dist_eq_norm]
    have h := ((hmle (z - y₀)).trans hz).trans_lt hε
    exact lt_of_pow_lt_pow_left₀ 2 hr.le (lt_of_mul_lt_mul_left h hm.le)
  set A := Metric.ball y₀ r ∩ f ⁻¹' Icc (L p - ε) (L p)
  have hA₁ : {z | q z ≤ ρ₁} ⊆ A := fun z (hz : q z ≤ ρ₁) => by
    have hzB := hsub₂ (hz.trans hρ : q z ≤ ρ₂)
    refine ⟨hzB, ?_, ?_⟩
    · have h := (hbd z hzB).2
      have : (1 + δ) * (k / 2) * q z ≤ ε := by
        rw [show ε = (1 + δ) * (k / 2) * ρ₁ by simp only [ρ₁]; field_simp]
        gcongr
      show L p - ε ≤ f z
      linarith
    · have h := (hbd z hzB).1
      have : 0 ≤ (1 - δ) * (k / 2) * q z :=
        mul_nonneg (mul_nonneg h1δ.le (half_pos hk).le) (hq0 z)
      show f z ≤ L p
      linarith
  have hA₂ : A ⊆ {z | q z ≤ ρ₂} := fun z hz => by
    have h := (hbd z hz.1).1
    have h' : L p - ε ≤ f z := hz.2.1
    show q z ≤ ρ₂
    simp only [ρ₂]
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have hA : IsCompact {z | q z ≤ ρ₂} := by
    refine (isCompact_closedBall y₀ √(ρ₂ / m)).of_isClosed_subset
      (isClosed_le (by fun_prop) continuous_const) fun z hz => ?_
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact Real.le_sqrt_of_sq_le ((le_div_iff₀' hm).2 ((hmle _).trans hz))
  have hAm : MeasurableSet A := by
    have h := (hf.continuousOn.mono hBt).isOpen_inter_preimage Metric.isOpen_ball
      (isOpen_Iio (a := L p - ε))
    have h' := (hf.continuousOn.mono hBt).isOpen_inter_preimage Metric.isOpen_ball
      (isOpen_Ioi (a := L p))
    rw [show A = Metric.ball y₀ r \ (Metric.ball y₀ r ∩ f ⁻¹' Iio (L p - ε) ∪
      Metric.ball y₀ r ∩ f ⁻¹' Ioi (L p)) by ext z; simp [A, not_lt]; tauto]
    exact Metric.isOpen_ball.measurableSet.diff (h.measurableSet.union h'.measurableSet)
  have himg : c '' (O ∩ L ⁻¹' Icc (L p - ε) (L p)) = A := by
    ext z
    constructor
    · rintro ⟨_, ⟨⟨w, hw, rfl⟩, hx⟩, rfl⟩
      rw [c.right_inv (hBt hw)]
      exact ⟨hw, hx⟩
    · exact fun hz => ⟨c.symm z, ⟨mem_image_of_mem _ hz.1, hz.2⟩, c.right_inv (hBt hz.1)⟩
  have hμ : (Riemannian.volumeMeasure g).real (O ∩ L ⁻¹' Icc (L p - ε) (L p)) =
      ∫ z in A, Coord.volDensity G z := by
    rw [measureReal_def, volumeMeasure_apply_of_subset_source hc
      (hO.measurableSet.inter (hL.continuous.measurable measurableSet_Icc))
      (fun x hx => by
        obtain ⟨w, hw, rfl⟩ := hx.1
        exact c.map_target (hBt hw)), himg,
      integral_eq_lintegral_of_nonneg_ae ((ae_restrict_mem hAm).mono fun z hz =>
        (Coord.volDensity_pos hg (hBt hz.1)).le)]
    · rfl
    · exact ((Coord.contDiffOn_volDensity hg).continuousOn.mono
        (hA₂.trans (hsub₂.trans hBt))).aestronglyMeasurable hAm
  have hint : IntegrableOn (Coord.volDensity G) A :=
    (((Coord.contDiffOn_volDensity hg).continuousOn.mono
      (hsub₂.trans hBt)).integrableOn_compact hA).mono_set hA₂
  have hfinA : volume A ≠ ⊤ := ((measure_mono hA₂).trans_lt hA.measure_lt_top).ne
  have hup : ∫ z in A, Coord.volDensity G z ≤ (1 + δ) * (d₀ * volume.real {z | q z ≤ ρ₂}) := by
    calc ∫ z in A, Coord.volDensity G z ≤ ∫ _ in A, (1 + δ) * d₀ :=
          setIntegral_mono_on hint (integrableOn_const hfinA) hAm fun z hz =>
            (hball z hz.1).2.2.2.2
      _ = volume.real A * ((1 + δ) * d₀) := by rw [setIntegral_const, smul_eq_mul]
      _ ≤ volume.real {z | q z ≤ ρ₂} * ((1 + δ) * d₀) := by
          gcongr
          exact hA.measure_lt_top.ne
      _ = _ := by ring
  have hlo : (1 - δ) * (d₀ * volume.real {z | q z ≤ ρ₁}) ≤ ∫ z in A, Coord.volDensity G z := by
    calc _ = volume.real {z | q z ≤ ρ₁} * ((1 - δ) * d₀) := by ring
      _ ≤ volume.real A * ((1 - δ) * d₀) := by gcongr
      _ = ∫ _ in A, (1 - δ) * d₀ := by rw [setIntegral_const, smul_eq_mul]
      _ ≤ _ := setIntegral_mono_on (integrableOn_const hfinA) hint hAm fun z hz =>
            (hball z hz.1).2.2.2.1
  rw [Coord.volDensity_mul_volume_le hg hy hρ₂, Real.sq_sqrt hρ₂] at hup
  rw [Coord.volDensity_mul_volume_le hg hy hρ₁, Real.sq_sqrt hρ₁] at hlo
  rw [hμ]
  set X := 2 * V / k * ε
  have hX : 0 ≤ X := by positivity
  have e₂ : (1 + δ) * (ρ₂ * V) ≤ (1 + 3 * δ) * X := by
    rw [show (1 + δ) * (ρ₂ * V) = (1 + δ) / (1 - δ) * X by simp only [ρ₂, X]; field_simp]
    gcongr
    rw [div_le_iff₀ h1δ]
    nlinarith
  have e₁ : (1 - 3 * δ) * X ≤ (1 - δ) * (ρ₁ * V) := by
    rw [show (1 - δ) * (ρ₁ * V) = (1 - δ) / (1 + δ) * X by simp only [ρ₁, X]; field_simp]
    gcongr
    rw [le_div_iff₀ (by linarith)]
    nlinarith
  have e₃ : 3 * δ * X ≤ η * ε := by
    calc 3 * δ * X = 6 * V / k * δ * ε := by simp only [X]; ring
      _ ≤ η * ε := mul_le_mul_of_nonneg_right hδη hε0.le
  rw [abs_le]
  constructor <;> linarith

end Surface

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]
  (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x))

/-- Near a point where `dL ≠ 0` the part above the level is connected and not empty. -/
theorem exists_preconnected_upper {L : M → ℝ} (hL : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ L) {p : M}
    (h1 : gradInner g L L p ≠ 0) {W : Set M} (hW : W ∈ 𝓝 p) :
    ∃ N ∈ 𝓝 p, N ⊆ W ∧ IsPreconnected (N ∩ {x | L p < L x}) ∧
      (N ∩ {x | L p < L x}).Nonempty := by
  set c := chartAt (EuclideanSpace ℝ (Fin n)) p
  set y₀ : Coord.Space n := chartPt p
  have hc := chart_mem_atlas (EuclideanSpace ℝ (Fin n)) p
  have hy : y₀ ∈ c.target := c.map_source (mem_chart_source _ p)
  have hcp : c.symm y₀ = p := c.left_inv (mem_chart_source _ p)
  set f := L ∘ c.symm
  have hf : ContDiffOn ℝ ∞ f c.target := contDiffOn_comp_symm hc hL
  have hfy : f y₀ = L p := congrArg L hcp
  obtain ⟨v, hv⟩ : ∃ v, 0 < fderiv ℝ f y₀ v := by
    by_contra h
    simp only [not_exists, not_lt] at h
    refine h1 ?_
    rw [gradInner, Coord.gradInner]
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    have : Coord.pd i f y₀ = 0 :=
      le_antisymm (h _) (neg_nonpos.1 (by simpa [Coord.pd] using h (-Coord.vec i)))
    simp [f, c, y₀] at this
    simp [this]
  have hcont : ContinuousAt (fun z => fderiv ℝ f z v) y₀ :=
    ((hf.continuousOn_fderiv_of_isOpen c.open_target (by simp)).clm_apply
      continuousOn_const).continuousAt (c.open_target.mem_nhds hy)
  obtain ⟨R, hR, hball⟩ := Metric.eventually_nhds_iff_ball.1
    ((hcont.eventually (eventually_gt_nhds hv)).and ((c.open_target.eventually_mem hy).and
      ((c.continuousAt_symm hy).eventually_mem (hcp.symm ▸ hW))))
  -- along lines in the direction of `v` the function increases inside the ball
  have hmono : ∀ z : Coord.Space n, ∀ a b : ℝ, a ≤ b →
      (∀ t ∈ Icc a b, z + t • v ∈ Metric.ball y₀ R) → f (z + a • v) ≤ f (z + b • v) := by
    intro z a b hab hin
    have hd : ∀ t ∈ Icc a b,
        HasDerivAt (fun t => f (z + t • v)) (fderiv ℝ f (z + t • v) v) t := fun t ht => by
      have hl : HasDerivAt (fun t : ℝ => z + t • v) v t := by
        simpa using ((hasDerivAt_id t).smul_const v).const_add z
      exact (Coord.differentiableAt_of_contDiffOn c.open_target hf
        (hball _ (hin t ht)).2.1).hasFDerivAt.comp_hasDerivAt t hl
    exact (monotoneOn_of_deriv_nonneg (convex_Icc a b)
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [(hd t (interior_subset ht)).deriv]
        exact (hball _ (hin t (interior_subset ht))).1.le)
      (left_mem_Icc.2 hab) (right_mem_Icc.2 hab) hab)
  obtain ⟨δ, hδ, hδR, hδf⟩ : ∃ δ : ℝ, 0 < δ ∧ δ * ‖v‖ < R / 2 ∧ L p < f (y₀ + δ • v) := by
    have hd : HasDerivAt (fun t : ℝ => f (y₀ + t • v)) (fderiv ℝ f y₀ v) 0 := by
      have hl : HasDerivAt (fun t : ℝ => y₀ + t • v) v 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add y₀
      exact (Coord.differentiableAt_of_contDiffOn c.open_target hf hy).hasFDerivAt.comp_hasDerivAt_of_eq
        0 hl (by simp)
    have h0 : ∀ᶠ t in 𝓝[>] (0 : ℝ), L p < f (y₀ + t • v) := by
      filter_upwards [(hasDerivWithinAt_iff_tendsto_slope' (s := Ioi (0 : ℝ)) (by simp)).1
        hd.hasDerivWithinAt (eventually_gt_nhds hv), self_mem_nhdsWithin] with t ht (ht' : 0 < t)
      rw [mem_preimage, slope_def_field, sub_zero, mem_ofPred_eq] at ht
      have := (div_pos_iff_of_pos_right ht').1 ht
      simp only [zero_smul, add_zero, hfy] at this
      linarith
    have hs : ∀ᶠ t in 𝓝[>] (0 : ℝ), t * ‖v‖ < R / 2 :=
      ((continuous_id.mul continuous_const).tendsto' (0 : ℝ) 0 (by simp) |>.mono_left
        nhdsWithin_le_nhds).eventually (eventually_lt_nhds (half_pos hR))
    obtain ⟨t, ⟨hts, ht'⟩, ht⟩ := ((hs.and h0).and self_mem_nhdsWithin).exists
    exact ⟨t, ht, hts, ht'⟩
  have hnear : ∀ᶠ u in 𝓝 y₀, L p < f (u + δ • v) := by
    refine Tendsto.eventually ?_ (eventually_gt_nhds hδf)
    refine (hf.continuousOn.continuousAt (c.open_target.mem_nhds ?_)).comp
      (f := fun u => u + δ • v) (by fun_prop)
    refine (hball _ ?_).2.1
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos hδ]
    linarith
  obtain ⟨ρ, hρ, hρball⟩ := Metric.eventually_nhds_iff_ball.1 hnear
  set σ := min ρ (R / 2)
  have hσ : 0 < σ := lt_min hρ (half_pos hR)
  set Φ : Coord.Space n × ℝ → Coord.Space n := fun p => p.1 + p.2 • v
  set P := Metric.ball y₀ σ ×ˢ Icc (-δ) δ
  have hPball : ∀ p ∈ P, Φ p ∈ Metric.ball y₀ R := by
    rintro ⟨u, t⟩ ⟨hu, ht⟩
    rw [Metric.mem_ball, dist_eq_norm] at hu ⊢
    have htδ : |t| * ‖v‖ ≤ δ * ‖v‖ := mul_le_mul_of_nonneg_right (abs_le.2 ht) (norm_nonneg v)
    calc ‖u + t • v - y₀‖ = ‖(u - y₀) + t • v‖ := by congr 1; abel
      _ ≤ ‖u - y₀‖ + |t| * ‖v‖ := (norm_add_le _ _).trans (by rw [norm_smul, Real.norm_eq_abs])
      _ < R := by linarith [min_le_right ρ (R / 2)]
  have hδσ : ∀ u ∈ Metric.ball y₀ σ, L p < f (u + δ • v) := fun u hu =>
    hρball u (Metric.ball_subset_ball (min_le_left _ _) hu)
  set S : Set (Coord.Space n × ℝ) := P ∩ {q | L p < f (Φ q)}
  have hS : IsPreconnected S := by
    -- the top face is connected and lies above, and so does every segment up to it
    have htop : IsPreconnected ((fun u => (u, δ)) '' Metric.ball y₀ σ) :=
      (convex_ball y₀ σ).isPreconnected.image _ (by fun_prop)
    have hsub : (fun u => (u, δ)) '' Metric.ball y₀ σ ⊆ S := by
      rintro _ ⟨u, hu, rfl⟩
      exact ⟨⟨hu, by linarith, le_refl δ⟩, hδσ u hu⟩
    refine isPreconnected_of_forall (y₀, δ) fun ⟨u, t⟩ ⟨⟨hu, ht⟩, hut⟩ => ?_
    refine ⟨(fun u => (u, δ)) '' Metric.ball y₀ σ ∪ ({u} ×ˢ Icc t δ), union_subset hsub ?_,
      Or.inl (mem_image_of_mem _ (Metric.mem_ball_self hσ)), Or.inr ⟨rfl, left_mem_Icc.2 ht.2⟩,
      htop.union' ⟨(u, δ), mem_image_of_mem _ hu, rfl, right_mem_Icc.2 ht.2⟩
        (isPreconnected_singleton.prod isPreconnected_Icc)⟩
    rintro ⟨u', s⟩ ⟨hu' : u' = u, hs⟩
    subst hu'
    exact ⟨⟨hu, ht.1.trans hs.1, hs.2⟩, lt_of_lt_of_le hut (hmono u' t s hs.1
      fun r hr => hPball (u', r) ⟨hu, ht.1.trans hr.1, hr.2.trans hs.2⟩)⟩
  have hPt : Φ '' P ⊆ c.target := by
    rintro _ ⟨q, hq, rfl⟩
    exact (hball _ (hPball q hq)).2.1
  refine ⟨c.symm '' (Φ '' P), ?_, ?_, ?_, ?_⟩
  · have hsub : Metric.ball y₀ σ ⊆ Φ '' P := fun u hu =>
      ⟨(u, 0), ⟨hu, by linarith, hδ.le⟩, by simp [Φ]⟩
    exact mem_of_superset ((c.isOpen_image_symm_of_subset_target Metric.isOpen_ball
      (hsub.trans hPt)).mem_nhds ⟨y₀, Metric.mem_ball_self hσ, hcp⟩) (image_mono hsub)
  · rintro _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩
    exact (hball _ (hPball q hq)).2.2
  · rw [show c.symm '' (Φ '' P) ∩ {x | L p < L x} = (fun q => c.symm (Φ q)) '' S by
      rw [image_image]; exact (image_inter_preimage _ _ _).symm]
    exact hS.image _ ((c.continuousOn_symm.mono hPt).comp (by fun_prop)
      fun q hq => mem_image_of_mem Φ hq.1)
  · exact ⟨c.symm (Φ (y₀, δ)), mem_image_of_mem _ (mem_image_of_mem Φ
      ⟨Metric.mem_ball_self hσ, by linarith, le_refl δ⟩), hδσ y₀ (Metric.mem_ball_self hσ)⟩

end Global

end Riemannian
