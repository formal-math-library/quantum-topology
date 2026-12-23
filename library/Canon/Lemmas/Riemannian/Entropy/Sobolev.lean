/-
A scaled Sobolev inequality on a closed Riemannian manifold.
-/
import Canon.Lemmas.Riemannian.Entropy.CutoffDensity
import Canon.Lemmas.Riemannian.Entropy.EuclideanSobolev
import Canon.Lemmas.Riemannian.Global.Integral
import Mathlib.Geometry.Manifold.BumpFunction

/-!
# A scaled Sobolev inequality on a closed manifold

The Gagliardo–Nirenberg inequality of `ℝⁿ`, applied in finitely many charts to a function cut off
by bump functions: on a compact manifold of dimension `n ≥ 1` there are `q > 2` and, for every
`τmax`, a constant `D` with
`∫ |w|^q dμ ≤ D (τ^(-n(1/2 - 1/q)) (τ ∫ |dw|² dμ + ∫ w² dμ))^(q/2)` for `τ ∈ (0, τmax]`.

* `Riemannian.Coord.fderiv_sq_le_gradInner_mul`, `Riemannian.Coord.norm_fderiv_sq_le`: the
  Cauchy–Schwarz inequality of a metric in coordinates for a differential.
* `Riemannian.Global.exists_integral_rpow_le`: the inequality.
-/

open scoped Manifold ContDiff Topology ENNReal
open Bundle MeasureTheory Set Filter
open Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)

set_option maxSynthPendingDepth 3

namespace Riemannian

namespace Coord

variable {n : ℕ} {g : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ} {U : Set (Space n)}
  {y : Space n}

/-- The Cauchy–Schwarz inequality of a metric for a differential. -/
theorem fderiv_sq_le_gradInner_mul (hg : IsMetricOn g U) (hy : y ∈ U) (f : Space n → ℝ)
    (v : Space n) : fderiv ℝ f y v ^ 2 ≤ gradInner g f f y * g y v v := by
  obtain ⟨E, F, hE, hF, hEF⟩ := exists_frame hg hy
  have h : fderiv ℝ f y v = ∑ p, (∑ i, E i p * pd i f y) * ∑ l, F p l * v l := by
    calc fderiv ℝ f y v = ∑ i, v i * pd i f y := fderiv_apply_eq_sum f y v
      _ = ∑ l, ∑ i, (∑ p, E i p * F p l) * (pd i f y * v l) := by simp [hEF, mul_comm]
      _ = _ := by
          simp only [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm_cycle]
          exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun l _ =>
            Finset.sum_congr rfl fun i _ => by ring
  rw [h, gradInner, sum_frame_mul hE, apply_self_eq_sum_sq hF]
  simpa only [← pow_two] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun p => ∑ i, E i p * pd i f y) (fun p => ∑ l, F p l * v l)

/-- The Euclidean norm of a differential is bounded by the norm of the metric and its norm in it. -/
theorem norm_fderiv_sq_le (hg : IsMetricOn g U) (hy : y ∈ U) (f : Space n → ℝ) :
    ‖fderiv ℝ f y‖ ^ 2 ≤ ‖g y‖ * gradInner g f f y := by
  have h0 : 0 ≤ ‖g y‖ * gradInner g f f y :=
    mul_nonneg (norm_nonneg _) (gradInner_self_nonneg hg hy f)
  have h : ‖fderiv ℝ f y‖ ≤ √(‖g y‖ * gradInner g f f y) := by
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun v => ?_
    rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (norm_nonneg v),
      ← Real.sqrt_mul h0]
    refine Real.sqrt_le_sqrt ((fderiv_sq_le_gradInner_mul hg hy f v).trans ?_)
    have h2 : g y v v ≤ ‖g y‖ * ‖v‖ * ‖v‖ := (le_abs_self _).trans ((g y).le_opNorm₂ v v)
    calc gradInner g f f y * g y v v ≤ gradInner g f f y * (‖g y‖ * ‖v‖ * ‖v‖) :=
          mul_le_mul_of_nonneg_left h2 (gradInner_self_nonneg hg hy f)
      _ = _ := by ring
  calc ‖fderiv ℝ f y‖ ^ 2 ≤ √(‖g y‖ * gradInner g f f y) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h 2
    _ = _ := Real.sq_sqrt h0

/-- The differential of a product `χ w` where `|χ| ≤ c₀`, `|dχ| ≤ c₁`, `‖g‖ ≤ L` and the volume
density is at least `1/a`. -/
theorem norm_fderiv_mul_sq_le (hg : IsMetricOn g U) (hy : y ∈ U) {χ w : Space n → ℝ}
    (hχ : DifferentiableAt ℝ χ y) (hw : DifferentiableAt ℝ w y) {c₀ c₁ L a : ℝ}
    (h₀ : |χ y| ≤ c₀) (h₁ : ‖fderiv ℝ χ y‖ ≤ c₁) (hL : ‖g y‖ ≤ L)
    (ha : 1 ≤ a * volDensity g y) :
    ‖fderiv ℝ (fun z => χ z * w z) y‖ ^ 2 ≤
      2 * a * (c₀ ^ 2 * L) * (volDensity g y * gradInner g w w y) +
      2 * a * c₁ ^ 2 * (volDensity g y * w y ^ 2) := by
  have hG0 := gradInner_self_nonneg hg hy w
  have hL0 : 0 ≤ L := (norm_nonneg _).trans hL
  have hN : ‖fderiv ℝ w y‖ ^ 2 ≤ L * gradInner g w w y :=
    (norm_fderiv_sq_le hg hy w).trans (mul_le_mul_of_nonneg_right hL hG0)
  have h3 : ‖fderiv ℝ (fun z => χ z * w z) y‖ ≤
      |χ y| * ‖fderiv ℝ w y‖ + |w y| * ‖fderiv ℝ χ y‖ := by
    rw [fderiv_fun_mul hχ hw]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  have hc : 0 ≤ c₀ := (abs_nonneg _).trans h₀
  calc ‖fderiv ℝ (fun z => χ z * w z) y‖ ^ 2
      ≤ (c₀ * ‖fderiv ℝ w y‖ + |w y| * c₁) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (h3.trans (by gcongr)) 2
    _ ≤ 2 * (c₀ ^ 2 * ‖fderiv ℝ w y‖ ^ 2) + 2 * (c₁ ^ 2 * w y ^ 2) := by
        nlinarith [sq_nonneg (c₀ * ‖fderiv ℝ w y‖ - |w y| * c₁), sq_abs (w y)]
    _ ≤ 2 * (c₀ ^ 2 * (L * gradInner g w w y)) + 2 * (c₁ ^ 2 * w y ^ 2) := by gcongr
    _ ≤ (2 * (c₀ ^ 2 * (L * gradInner g w w y)) + 2 * (c₁ ^ 2 * w y ^ 2)) *
          (a * volDensity g y) := le_mul_of_one_le_right (by positivity) ha
    _ = _ := by ring

end Coord

namespace Global

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]
  (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x))

variable [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]

omit [CompactSpace M] in
/-- The integral over a compact subset of the domain of a chart, in coordinates. -/
theorem setIntegral_eq_of_isCompact {e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}
    (he : e ∈ atlas (EuclideanSpace ℝ (Fin n)) M) {B : Set M} (hB : IsCompact B)
    (hBe : B ⊆ e.source) {F : M → ℝ} (hF : Continuous F) :
    ∫ x in B, F x ∂(Riemannian.volumeMeasure g) =
      ∫ y in e '' B, Coord.volDensity (chartMetric g.inner e) y * F (e.symm y) := by
  have hK : IsCompact (e '' B) := hB.image_of_continuousOn (e.continuousOn.mono hBe)
  have hsub : e '' B ⊆ e.target := by
    rintro _ ⟨x, hx, rfl⟩
    exact e.map_source (hBe hx)
  have hres : (Riemannian.volumeMeasure g).restrict B =
      ((volume.withDensity (chartVolumeDensity g e)).restrict (e '' B)).map e.symm := by
    refine Measure.ext fun A hA => ?_
    rw [Measure.restrict_apply hA,
      Measure.map_apply_of_aemeasurable
        ((e.continuousOn_symm.mono hsub).aemeasurable hK.measurableSet) hA,
      Measure.restrict_apply' hK.measurableSet,
      volumeMeasure_apply_of_subset_source he (hA.inter hB.measurableSet)
        (inter_subset_right.trans hBe)]
    have himg : e '' (A ∩ B) = e.symm ⁻¹' A ∩ e '' B := by
      ext y
      constructor
      · rintro ⟨x, ⟨hxA, hxB⟩, rfl⟩
        exact ⟨by simpa [e.left_inv (hBe hxB)] using hxA, x, hxB, rfl⟩
      · rintro ⟨hyA, x, hxB, rfl⟩
        exact ⟨x, ⟨by simpa [e.left_inv (hBe hxB)] using hyA, hxB⟩, rfl⟩
    rw [himg, withDensity_apply' _ _]
  rw [hres, integral_map ((e.continuousOn_symm.mono hsub).aemeasurable hK.measurableSet)
    hF.aestronglyMeasurable]
  have hd : AEMeasurable (chartVolumeDensity g e) (volume.restrict (e '' B)) :=
    (ENNReal.continuous_ofReal.comp_continuousOn
      ((Coord.contDiffOn_volDensity (isMetricOn_chartMetric g he)).continuousOn.mono
        hsub)).aemeasurable hK.measurableSet
  rw [setIntegral_withDensity_eq_setIntegral_toReal_smul₀ hd
    (Eventually.of_forall fun y => ENNReal.ofReal_lt_top) _ hK.measurableSet]
  refine setIntegral_congr_fun hK.measurableSet fun y hy => ?_
  rw [smul_eq_mul, chartVolumeDensity_eq_volDensity, ENNReal.toReal_ofReal]
  exact Real.sqrt_nonneg _

/-- The coordinate integral of a non-negative function over the image of a compact subset of the
domain of a chart is at most its integral over the manifold. -/
theorem integrableOn_and_setIntegral_le {e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}
    (he : e ∈ atlas (EuclideanSpace ℝ (Fin n)) M) {B : Set M} (hB : IsCompact B)
    (hBe : B ⊆ e.source) {F : M → ℝ} (hF : Continuous F) (hF0 : ∀ x, 0 ≤ F x) :
    IntegrableOn (fun y => Coord.volDensity (chartMetric g.inner e) y * F (e.symm y)) (e '' B) ∧
      ∫ y in e '' B, Coord.volDensity (chartMetric g.inner e) y * F (e.symm y) ≤
        ∫ x, F x ∂(Riemannian.volumeMeasure g) := by
  have hK : IsCompact (e '' B) := hB.image_of_continuousOn (e.continuousOn.mono hBe)
  have hsub : e '' B ⊆ e.target := by
    rintro _ ⟨x, hx, rfl⟩
    exact e.map_source (hBe hx)
  refine ⟨(((Coord.contDiffOn_volDensity (isMetricOn_chartMetric g he)).continuousOn.mono
    hsub).mul (hF.comp_continuousOn (e.continuousOn_symm.mono hsub))).integrableOn_compact hK, ?_⟩
  rw [← setIntegral_eq_of_isCompact g he hB hBe hF]
  exact setIntegral_le_integral
    (integrable_of_continuous g hF) (Eventually.of_forall hF0)

omit [T2Space M] [MeasurableSpace M] [BorelSpace M] in
/-- The reading in a chart of the atlas of a smooth function supported inside it, extended by
zero, is a smooth function with compact support. -/
theorem contDiff_indicator_comp_symm {e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}
    (he : e ∈ atlas (EuclideanSpace ℝ (Fin n)) M) {f : M → ℝ}
    (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) (hsupp : tsupport f ⊆ e.source) :
    ContDiff ℝ ∞ (e.target.indicator (f ∘ e.symm)) ∧
      HasCompactSupport (e.target.indicator (f ∘ e.symm)) ∧
      ∀ y, y ∉ e '' tsupport f → e.target.indicator (f ∘ e.symm) =ᶠ[𝓝 y] fun _ => 0 := by
  have hK : IsCompact (e '' tsupport f) :=
    (isClosed_tsupport f).isCompact.image_of_continuousOn (e.continuousOn.mono hsupp)
  have hzero : ∀ y, y ∉ e '' tsupport f → e.target.indicator (f ∘ e.symm) y = 0 := fun y hy =>
    indicator_apply_eq_zero.2 fun hyt =>
      show f (e.symm y) = 0 from image_eq_zero_of_notMem_tsupport fun hs =>
      hy ⟨e.symm y, hs, e.right_inv hyt⟩
  have hev0 : ∀ y, y ∉ e '' tsupport f → e.target.indicator (f ∘ e.symm) =ᶠ[𝓝 y] fun _ => 0 :=
    fun y hy => mem_of_superset (hK.isClosed.isOpen_compl.mem_nhds hy) hzero
  refine ⟨contDiff_iff_contDiffAt.2 fun y => ?_, HasCompactSupport.intro hK hzero, hev0⟩
  rcases em (y ∈ e.target) with hy | hy
  · exact ((contDiffOn_comp_symm he hf).contDiffAt (e.open_target.mem_nhds hy))
      |>.congr_of_eventuallyEq
      (mem_of_superset (e.open_target.mem_nhds hy) fun z hz => indicator_of_mem hz _)
  · refine contDiffAt_const.congr_of_eventuallyEq (hev0 y ?_)
    rintro ⟨x, hx, rfl⟩
    exact hy (e.map_source (hsupp hx))

/-- Bounds for a smooth function cut off inside a chart: for `u = χ w` read in the chart, the
integrals of `|du|²` and of `u²` are bounded by those of `|dw|²` and `w²`, and the integral of
`|χ w|^q` on the manifold by that of `|u|^q`. -/
theorem exists_cutoff_bounds {e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}
    (he : e ∈ atlas (EuclideanSpace ℝ (Fin n)) M) {χ : M → ℝ}
    (hχ : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ χ) (hsupp : tsupport χ ⊆ e.source) {q : ℝ} (hq : 0 < q) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ w : M → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ w →
      ∃ u : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ 1 u ∧ HasCompactSupport u ∧
        ∫ y, ‖fderiv ℝ u y‖ ^ 2 ≤ c * ((∫ x, gradInner g w w x ∂(Riemannian.volumeMeasure g)) +
          ∫ x, w x ^ 2 ∂(Riemannian.volumeMeasure g)) ∧
        ∫ y, u y ^ 2 ≤ c * ∫ x, w x ^ 2 ∂(Riemannian.volumeMeasure g) ∧
        ∫ x, |χ x * w x| ^ q ∂(Riemannian.volumeMeasure g) ≤ c * ∫ y, |u y| ^ q := by
  have hSc : IsCompact (tsupport χ) := (isClosed_tsupport χ).isCompact
  set G := chartMetric g.inner e with hGdef
  have hm : IsMetricOn G e.target := isMetricOn_chartMetric g he
  set K := e '' tsupport χ with hKdef
  have hK : IsCompact K := hSc.image_of_continuousOn (e.continuousOn.mono hsupp)
  have hKt : K ⊆ e.target := by
    rintro _ ⟨x, hx, rfl⟩
    exact e.map_source (hsupp hx)
  have hρc : ContinuousOn (Coord.volDensity G) K :=
    (Coord.contDiffOn_volDensity hm).continuousOn.mono hKt
  obtain ⟨b, hb⟩ := hK.exists_bound_of_continuousOn hρc
  obtain ⟨a, ha⟩ := hK.exists_bound_of_continuousOn
    (hρc.inv₀ fun y hy => (Coord.volDensity_pos hm (hKt hy)).ne')
  obtain ⟨L, hL⟩ := hK.exists_bound_of_continuousOn (hm.contDiffOn.continuousOn.mono hKt)
  have hχc : ContDiffOn ℝ ∞ (χ ∘ e.symm) e.target := contDiffOn_comp_symm he hχ
  obtain ⟨c₀, hc₀⟩ := hK.exists_bound_of_continuousOn (hχc.continuousOn.mono hKt)
  obtain ⟨c₁, hc₁⟩ := hK.exists_bound_of_continuousOn
    ((hχc.continuousOn_fderiv_of_isOpen e.open_target (by simp)).mono hKt)
  have hρa : ∀ y ∈ K, 1 ≤ |a| * Coord.volDensity G y := fun y hy => by
    have h0 := Coord.volDensity_pos hm (hKt hy)
    have h1 : (Coord.volDensity G y)⁻¹ ≤ |a| :=
      (le_abs_self _).trans ((ha y hy).trans (le_abs_self a))
    calc (1 : ℝ) = (Coord.volDensity G y)⁻¹ * Coord.volDensity G y := (inv_mul_cancel₀ h0.ne').symm
      _ ≤ |a| * Coord.volDensity G y := mul_le_mul_of_nonneg_right h1 h0.le
  set k₁ := 2 * |a| * (c₀ ^ 2 * |L|)
  set k₂ := 2 * |a| * c₁ ^ 2
  set k₃ := |a| * c₀ ^ 2
  refine ⟨max (max k₁ k₂) (max k₃ |b|), by positivity, fun w hw => ?_⟩
  set A := ∫ x, gradInner g w w x ∂(Riemannian.volumeMeasure g)
  set W := ∫ x, w x ^ 2 ∂(Riemannian.volumeMeasure g)
  have hA0 : 0 ≤ A := integral_nonneg (gradInner_self_nonneg g w)
  have hW0 : 0 ≤ W := integral_nonneg fun x => sq_nonneg _
  have hsuppw : tsupport (fun x => χ x * w x) ⊆ tsupport χ := tsupport_mul_subset_left
  obtain ⟨hh, hhs, hev0⟩ :=
    contDiff_indicator_comp_symm he (f := fun x => χ x * w x) (hχ.smul hw)
      (hsuppw.trans hsupp)
  set h := e.target.indicator ((fun x => χ x * w x) ∘ e.symm)
  have hev0' : ∀ y, y ∉ K → h =ᶠ[𝓝 y] fun _ => 0 := fun y hy =>
    hev0 y fun hy' => hy (image_mono hsuppw hy')
  have hev : ∀ y ∈ e.target, h =ᶠ[𝓝 y] fun z => (χ ∘ e.symm) z * (w ∘ e.symm) z := fun y hy =>
    mem_of_superset (e.open_target.mem_nhds hy) fun z hz => indicator_of_mem hz _
  have hh1 : ContDiff ℝ 1 h := hh.of_le (WithTop.coe_le_coe.2 le_top)
  have hgc : Continuous (gradInner g w w) := (contMDiff_gradInner g hw hw).continuous
  obtain ⟨hAi, hA⟩ := integrableOn_and_setIntegral_le g he hSc hsupp hgc (gradInner_self_nonneg g w)
  obtain ⟨hWi, hW⟩ := integrableOn_and_setIntegral_le g he hSc hsupp (F := fun x => w x ^ 2)
    (hw.continuous.pow 2) fun x => sq_nonneg _
  refine ⟨h, hh1, hhs, ?_, ?_, ?_⟩
  · have hi : Integrable (fun y => ‖fderiv ℝ h y‖ ^ 2) :=
      ((hh1.continuous_fderiv one_ne_zero).norm.pow 2).integrable_of_hasCompactSupport
        ((hhs.fderiv ℝ).mono fun y hy h0 => hy (by simp [h0]))
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := K) fun y hy => by
      rw [(hev0' y hy).fderiv_eq]; simp]
    refine (setIntegral_mono_on hi.integrableOn ((hAi.const_mul k₁).add (hWi.const_mul k₂))
      hK.measurableSet fun y hy => ?_).trans ?_
    · have hyt := hKt hy
      have hgr : gradInner g w w (e.symm y) =
          Coord.gradInner G (w ∘ e.symm) (w ∘ e.symm) y := by
        rw [gradInner_eq g he (e.map_target hyt) ((hw _).of_le (by simp)) ((hw _).of_le (by simp)),
          e.right_inv hyt]
      simp only [Pi.add_apply]
      rw [(hev y hyt).fderiv_eq, hgr]
      exact Coord.norm_fderiv_mul_sq_le hm hyt
        (Coord.differentiableAt_of_contDiffOn e.open_target hχc hyt)
        (Coord.differentiableAt_of_contDiffOn e.open_target (contDiffOn_comp_symm he hw) hyt)
        (hc₀ y hy) (hc₁ y hy) ((hL y hy).trans (le_abs_self L)) (hρa y hy)
    · simp only [Pi.add_apply]
      rw [integral_add (hAi.const_mul k₁) (hWi.const_mul k₂), integral_const_mul,
        integral_const_mul, mul_add]
      exact add_le_add (mul_le_mul ((le_max_left _ _).trans (le_max_left _ _)) hA
          (setIntegral_nonneg hK.measurableSet fun y hy =>
            mul_nonneg (Real.sqrt_nonneg _) (gradInner_self_nonneg g w _)) (by positivity))
        (mul_le_mul ((le_max_right _ _).trans (le_max_left _ _)) hW
          (setIntegral_nonneg hK.measurableSet fun y hy =>
            mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _)) (by positivity))
  · have hi : Integrable (fun y => h y ^ 2) :=
      (hh1.continuous.pow 2).integrable_of_hasCompactSupport
        (hhs.mono fun y hy h0 => hy (by simp [h0]))
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := K) fun y hy => by
      rw [(hev0' y hy).self_of_nhds]; simp]
    refine (setIntegral_mono_on hi.integrableOn (hWi.const_mul k₃) hK.measurableSet
      fun y hy => ?_).trans ?_
    · have h1 : h y = χ (e.symm y) * w (e.symm y) := (hev y (hKt hy)).self_of_nhds
      have h2 : χ (e.symm y) ^ 2 ≤ c₀ ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hc₀ y hy) 2
      calc h y ^ 2 = χ (e.symm y) ^ 2 * w (e.symm y) ^ 2 * 1 := by rw [h1]; ring
        _ ≤ c₀ ^ 2 * w (e.symm y) ^ 2 * (|a| * Coord.volDensity G y) :=
            mul_le_mul (mul_le_mul_of_nonneg_right h2 (sq_nonneg _)) (hρa y hy) zero_le_one
              (by positivity)
        _ = _ := by ring
    · rw [integral_const_mul]
      exact mul_le_mul ((le_max_left _ _).trans (le_max_right _ _)) hW
        (setIntegral_nonneg hK.measurableSet fun y hy =>
          mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _)) (by positivity)
  · have hFc : Continuous fun x => |χ x * w x| ^ q :=
      ((hχ.continuous.mul hw.continuous).abs).rpow_const fun _ => Or.inr hq.le
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := tsupport χ) fun x hx => by
      simp [image_eq_zero_of_notMem_tsupport hx, Real.zero_rpow hq.ne'],
      setIntegral_eq_of_isCompact g he hSc hsupp hFc, ← integral_const_mul]
    have hhc : Continuous fun y => |h y| ^ q :=
      hh1.continuous.abs.rpow_const fun _ => Or.inr hq.le
    have hi : Integrable fun y => max (max k₁ k₂) (max k₃ |b|) * |h y| ^ q :=
      (hhc.integrable_of_hasCompactSupport
        (hhs.mono fun y hy h0 => hy (by simp [h0, Real.zero_rpow hq.ne']))).const_mul _
    obtain ⟨hil, -⟩ := integrableOn_and_setIntegral_le g he hSc hsupp hFc fun x =>
      Real.rpow_nonneg (abs_nonneg _) q
    refine (setIntegral_mono_on hil hi.integrableOn hK.measurableSet fun y hy => ?_).trans
      (setIntegral_le_integral hi (Eventually.of_forall fun y => by positivity))
    rw [(hev y (hKt hy)).self_of_nhds]
    exact mul_le_mul_of_nonneg_right
      ((le_abs_self _).trans ((hb y hy).trans ((le_abs_self b).trans
        ((le_max_right _ _).trans (le_max_right _ _)))))
      (Real.rpow_nonneg (abs_nonneg _) q)

/-- The inequality for a function cut off inside a chart. -/
theorem exists_integral_cutoff_rpow_le {e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}
    (he : e ∈ atlas (EuclideanSpace ℝ (Fin n)) M) {χ : M → ℝ}
    (hχ : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ χ) (hsupp : tsupport χ ⊆ e.source)
    {q C θ : ℝ} (hq : 2 < q) (hC : 0 ≤ C)
    (hGN : ∀ τ : ℝ, 0 < τ → ∀ h : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ 1 h →
      HasCompactSupport h → (∫ y, |h y| ^ q) ^ (2 / q) ≤
        C * τ ^ (-θ) * (τ * (∫ y, ‖fderiv ℝ h y‖ ^ 2) + ∫ y, h y ^ 2)) (τmax : ℝ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ τ ∈ Ioc 0 τmax, ∀ w : M → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ w →
      ∫ x, |χ x * w x| ^ q ∂(Riemannian.volumeMeasure g) ≤
        D * (τ ^ (-θ) * (τ * (∫ x, gradInner g w w x ∂(Riemannian.volumeMeasure g)) +
          ∫ x, w x ^ 2 ∂(Riemannian.volumeMeasure g))) ^ (q / 2) := by
  have hq0 : 0 < q := by linarith
  obtain ⟨c, hc, hcw⟩ := exists_cutoff_bounds g he hχ hsupp hq0
  refine ⟨c * (C * (c * (|τmax| + 1))) ^ (q / 2), by positivity, fun τ hτ w hw => ?_⟩
  obtain ⟨u, hu, hus, h1, h2, h3⟩ := hcw w hw
  set A := ∫ x, gradInner g w w x ∂(Riemannian.volumeMeasure g)
  set W := ∫ x, w x ^ 2 ∂(Riemannian.volumeMeasure g)
  have hA0 : 0 ≤ A := integral_nonneg (gradInner_self_nonneg g w)
  have hW0 : 0 ≤ W := integral_nonneg fun x => sq_nonneg _
  have hY : 0 ≤ τ ^ (-θ) * (τ * A + W) :=
    mul_nonneg (Real.rpow_nonneg hτ.1.le _) (add_nonneg (mul_nonneg hτ.1.le hA0) hW0)
  set J := ∫ y, |u y| ^ q with hJdef
  have hJ0 : 0 ≤ J := integral_nonneg fun y => Real.rpow_nonneg (abs_nonneg _) q
  have hX : τ * (∫ y, ‖fderiv ℝ u y‖ ^ 2) + ∫ y, u y ^ 2 ≤
      c * (|τmax| + 1) * (τ * A + W) := by
    have e1 : τ * (c * W) ≤ |τmax| * (c * W) :=
      mul_le_mul_of_nonneg_right (hτ.2.trans (le_abs_self _)) (mul_nonneg hc hW0)
    have e2 : 0 ≤ |τmax| * (c * (τ * A)) :=
      mul_nonneg (abs_nonneg _) (mul_nonneg hc (mul_nonneg hτ.1.le hA0))
    have e3 := mul_le_mul_of_nonneg_left h1 hτ.1.le
    linarith
  have hR : J ^ (2 / q) ≤ C * (c * (|τmax| + 1)) * (τ ^ (-θ) * (τ * A + W)) :=
    ((hGN τ hτ.1 u hu hus).trans (mul_le_mul_of_nonneg_left hX
      (mul_nonneg hC (Real.rpow_nonneg hτ.1.le _)))).trans_eq (by ring)
  calc ∫ x, |χ x * w x| ^ q ∂(Riemannian.volumeMeasure g) ≤ c * J := h3
    _ = c * (J ^ (2 / q)) ^ (q / 2) := by
        rw [← Real.rpow_mul hJ0, show 2 / q * (q / 2) = 1 by field_simp, Real.rpow_one]
    _ ≤ c * (C * (c * (|τmax| + 1)) * (τ ^ (-θ) * (τ * A + W))) ^ (q / 2) :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (Real.rpow_nonneg hJ0 _) hR (by linarith)) hc
    _ = _ := by
        rw [Real.mul_rpow (by positivity) hY, mul_assoc c]

/-- **A scaled Sobolev inequality.** On a compact manifold of dimension `n ≥ 1` there are `q > 2`
and, for each `τmax`, `D > 0` with
`∫ |w|^q ≤ D (τ^(-n(1/2 - 1/q)) (τ ∫ |dw|² + ∫ w²))^(q/2)` for `τ ∈ (0, τmax]` and smooth `w`. -/
theorem exists_integral_rpow_le (hn : 1 ≤ n) :
    ∃ q : ℝ, 2 < q ∧ ∀ τmax : ℝ, ∃ D : ℝ, 0 < D ∧ ∀ τ ∈ Ioc 0 τmax,
      ∀ w : M → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ w →
        ∫ x, |w x| ^ q ∂(Riemannian.volumeMeasure g) ≤
          D * (τ ^ (-((n : ℝ) * (1 / 2 - 1 / q))) *
            (τ * (∫ x, gradInner g w w x ∂(Riemannian.volumeMeasure g)) +
              ∫ x, w x ^ 2 ∂(Riemannian.volumeMeasure g))) ^ (q / 2) := by
  obtain ⟨q, hq, C, hC, hGN⟩ := Entropy.exists_gagliardoNirenberg hn
  refine ⟨q, hq, fun τmax => ?_⟩
  have hq0 : 0 < q := by linarith
  let φ : ∀ x : M, SmoothBumpFunction (𝓡 n) x := fun _ => Classical.arbitrary _
  obtain ⟨s, hs⟩ := isCompact_univ.elim_nhds_subcover (fun x => {y | φ x y = 1})
    (fun x _ => (φ x).eventuallyEq_one)
  choose D hD hDb using fun x : M => exists_integral_cutoff_rpow_le g
    (chart_mem_atlas (EuclideanSpace ℝ (Fin n)) x) (φ x).contMDiff
    (φ x).tsupport_subset_chartAt_source hq hC hGN τmax
  refine ⟨∑ x ∈ s, D x + 1, by have := Finset.sum_nonneg fun x (_ : x ∈ s) => hD x; linarith,
    fun τ hτ w hw => ?_⟩
  have hint : ∀ x : M, Integrable (fun y => |φ x y * w y| ^ q) (Riemannian.volumeMeasure g) :=
    fun x => integrable_of_continuous g
      (((φ x).continuous.mul hw.continuous).abs.rpow_const fun _ => Or.inr hq0.le)
  have hle : ∀ y, |w y| ^ q ≤ ∑ x ∈ s, |φ x y * w y| ^ q := fun y => by
    obtain ⟨x, hxs, hx⟩ : ∃ x ∈ s, φ x y = 1 := by simpa using hs.2 (mem_univ y)
    refine le_trans (le_of_eq ?_)
      (Finset.single_le_sum (fun z _ => Real.rpow_nonneg (abs_nonneg (φ z y * w y)) q) hxs)
    simp [hx]
  calc ∫ y, |w y| ^ q ∂(Riemannian.volumeMeasure g)
      ≤ ∫ y, ∑ x ∈ s, |φ x y * w y| ^ q ∂(Riemannian.volumeMeasure g) :=
        integral_mono_of_nonneg (Eventually.of_forall fun y => by positivity)
          (integrable_finsetSum s fun x _ => hint x) (Eventually.of_forall hle)
    _ = ∑ x ∈ s, ∫ y, |φ x y * w y| ^ q ∂(Riemannian.volumeMeasure g) :=
        integral_finsetSum s fun x _ => hint x
    _ ≤ ∑ x ∈ s, D x * _ := Finset.sum_le_sum fun x _ => hDb x τ hτ w hw
    _ ≤ _ := by
        rw [← Finset.sum_mul]
        refine mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (mul_nonneg
          (Real.rpow_nonneg hτ.1.le _) (add_nonneg (mul_nonneg hτ.1.le (integral_nonneg
            (gradInner_self_nonneg g w))) (integral_nonneg fun y => sq_nonneg _))) _)

end Global

end Riemannian
