/-
The functionals of the entropy of surfaces along smoothly converging metrics.
-/
import Canon.Lemmas.Riemannian.Coordinate.TensorConvergence
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.SurfaceCompact.Evolution

/-!
# Continuity of the entropy functionals

* `Riemannian.Coord.tendstoNear_lap`, `tendstoNear_gradInner`, `tendstoNear_volDensity`: along
  converging metrics `Δf`, `⟨df, dh⟩` and `√(det g_ij)` converge with all derivatives.
* `Riemannian.Global.tendsto_integral_of_tendstoNear`: integrals converge along converging
  metrics and integrands on a closed manifold.
* `Riemannian.Global.eventually_scal_pos`, `tendsto_surfaceFunctionals`: positive scalar curvature
  persists, and the area, `∫ R`, `∫ R log R`, `∫ R Q`, `∫ R Q²` and `∫ R E` converge.
-/

open scoped Manifold ContDiff Topology
open Bundle MeasureTheory Set Filter
open Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)
open SmoothConvergence (TendstoNear)

set_option maxSynthPendingDepth 5

namespace Riemannian

namespace Coord

variable {n : ℕ} {ι : Type*} {l : Filter ι} {G : ι → Space n → Form n} {g : Space n → Form n}
  {U : Set (Space n)} {y : Space n} {f e : ι → Space n → ℝ} {f₀ e₀ : Space n → ℝ}
  (hG : ∀ᶠ m in l, IsMetricOn (G m) U) (hg : IsMetricOn g U) (hy : y ∈ U)
  (h : TendstoNear l G g y)
include hg hy h

/-- The inner products of converging differentials converge with all derivatives. -/
theorem tendstoNear_gradInner (hf : TendstoNear l f f₀ y) (he : TendstoNear l e e₀ y) :
    TendstoNear l (fun m => gradInner (G m) (f m) (e m)) (gradInner g f₀ e₀) y :=
  tendstoNear_sum _ fun i _ => tendstoNear_sum _ fun j _ =>
    tendstoNear_mul (tendstoNear_ginv h hg hy i j)
      (tendstoNear_mul (tendstoNear_pd i hf) (tendstoNear_pd j he))

include hG

/-- The Laplacians of converging functions converge with all derivatives. -/
theorem tendstoNear_lap (hf : TendstoNear l f f₀ y) :
    TendstoNear l (fun m => lap (G m) (f m)) (lap g f₀) y :=
  tendstoNear_sum _ fun i _ => tendstoNear_sum _ fun j _ =>
    tendstoNear_mul (tendstoNear_ginv h hg hy i j)
      (tendstoNear_sub (tendstoNear_pd i (tendstoNear_pd j hf))
        (tendstoNear_sum _ fun k _ =>
          tendstoNear_mul (tendstoNear_gamma h hG hg hy k i j) (tendstoNear_pd k hf)))

omit hG in
/-- The densities of the volume converge with all derivatives. -/
theorem tendstoNear_volDensity :
    TendstoNear l (fun m => volDensity (G m)) (volDensity g) y := by
  have hdet : TendstoNear l (fun m z => (gram (G m) z).det) (fun z => (gram g z).det) y := by
    simp only [Matrix.det_apply']
    exact tendstoNear_sum _ fun σ _ => tendstoNear_mul
      (SmoothConvergence.tendstoNear_const isOpen_univ (mem_univ y) contDiffOn_const)
      (tendstoNear_prod _ fun i _ => tendstoNear_gram h (σ i) i)
  exact hdet.comp isOpen_Ioi (Φ := Real.sqrt)
    (fun _ ht => (Real.contDiffAt_sqrt (ne_of_gt ht)).contDiffWithinAt) (det_gram_pos hg hy)

/-- The logarithms of the scalar curvature converge where it is positive. -/
theorem tendstoNear_log_scal (hpos : 0 < scal g y) :
    TendstoNear l (fun m => Real.log ∘ scal (G m)) (Real.log ∘ scal g) y :=
  (tendstoNear_scal h hG hg hy).comp isOpen_Ioi (Φ := Real.log)
    (fun _ ht => (Real.contDiffAt_log.2 (ne_of_gt ht)).contDiffWithinAt) hpos

end Coord

namespace Global

section Integral

variable {n : ℕ} {H : Type*} [TopologicalSpace H] [ChartedSpace (EuclideanSpace ℝ (Fin n)) H]
  [IsManifold (𝓡 n) ∞ H] [CompactSpace H]
  {ι : Type*} {l : Filter ι}
  {h : ι → ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : H => TangentSpace (𝓡 n) x)}
  {g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : H => TangentSpace (𝓡 n) x)}
  (hconv : ∀ e ∈ atlas (EuclideanSpace ℝ (Fin n)) H, ∀ y ∈ e.target,
    TendstoNear l (fun k => chartMetric (h k).inner e) (chartMetric g.inner e) y)

include hconv in
/-- Positive scalar curvature persists along converging metrics of a closed manifold. -/
theorem eventually_scal_pos (hpos : ∀ x, 0 < scal g x) :
    ∀ᶠ k in l, ∀ x, 0 < scal (h k) x := by
  refine (isCompact_univ.induction_on (p := fun S => ∀ᶠ k in l, ∀ x ∈ S, 0 < scal (h k) x)
    (by simp) (fun S T hST hT => hT.mono fun k hk x hx => hk x (hST hx))
    (fun S T hS hT => ?_) fun x _ => ?_).mono fun k hk x => hk x (mem_univ x)
  · filter_upwards [hS, hT] with k h1 h2 x hx
    exact hx.elim (h1 x) (h2 x)
  set e := chartAt (EuclideanSpace ℝ (Fin n)) x
  have he := chart_mem_atlas (EuclideanSpace ℝ (Fin n)) x
  have hy : chartPt x ∈ e.target := chartPt_mem x
  have hm : ∀ᶠ k in l, IsMetricOn (chartMetric (h k).inner e) e.target :=
    Eventually.of_forall fun k => isMetricOn_chartMetric (h k) he
  have hg := isMetricOn_chartMetric g he
  obtain ⟨V, hV, hxV, -, hgV, hd⟩ := Coord.tendstoNear_scal (hconv e he _ hy) hm hg hy
  have hp : 0 < Coord.scal (chartMetric g.inner e) (chartPt x) := hpos x
  set W := (V ∩ e.target) ∩ {z | Coord.scal (chartMetric g.inner e) (chartPt x) / 2 <
    Coord.scal (chartMetric g.inner e) z}
  have hW : W ∈ 𝓝 (chartPt x) := inter_mem (inter_mem (hV.mem_nhds hxV) (e.open_target.mem_nhds hy))
    ((hgV.continuousOn.continuousAt (hV.mem_nhds hxV)).eventually_const_lt (half_lt_self hp))
  refine ⟨e.source ∩ e ⁻¹' W, ?_, ?_⟩
  · rw [nhdsWithin_univ]
    exact inter_mem (e.open_source.mem_nhds (mem_chart_source _ x))
      ((e.continuousAt (mem_chart_source _ x)).preimage_mem_nhds hW)
  · filter_upwards [(hd 0).eventually_norm_sub_lt (half_pos hp)] with k hk z hz
    rw [scal_eq (h k) he hz.1]
    have h1 : |Coord.scal (chartMetric (h k).inner e) (e z) -
        Coord.scal (chartMetric g.inner e) (e z)| <
          Coord.scal (chartMetric g.inner e) (chartPt x) / 2 := by
      simpa [Real.norm_eq_abs] using hk (e z) hz.2.1.1
    have h2 : Coord.scal (chartMetric g.inner e) (chartPt x) / 2 <
        Coord.scal (chartMetric g.inner e) (e z) := hz.2.2
    show 0 < Coord.scal (chartMetric (h k).inner e) (e z)
    linarith [(abs_lt.1 h1).1]

variable [T2Space H] [MeasurableSpace H] [BorelSpace H] {f : ι → H → ℝ} {f₀ : H → ℝ}

include hconv in
/-- **Integrals converge** along converging metrics and integrands on a closed manifold. -/
theorem tendsto_integral_of_tendstoNear (hf : ∀ᶠ k in l, Continuous (f k)) (hf₀ : Continuous f₀)
    (hfconv : ∀ e ∈ atlas (EuclideanSpace ℝ (Fin n)) H, ∀ y ∈ e.target,
      TendstoNear l (fun k => f k ∘ e.symm) (f₀ ∘ e.symm) y) :
    Tendsto (fun k => ∫ x, f k x ∂(Riemannian.volumeMeasure (h k))) l
      (𝓝 (∫ x, f₀ x ∂(Riemannian.volumeMeasure g))) := by
  classical
  obtain ⟨t, χ, hχ, hsum⟩ := exists_chartCutoffs (n := n) (M := H)
  have hdec : ∀ (m : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : H => TangentSpace (𝓡 n) x)) (u : H → ℝ), Continuous u →
      ∫ x, u x ∂(Riemannian.volumeMeasure m) =
        ∑ c ∈ t, ∫ x, χ c x * u x ∂(Riemannian.volumeMeasure m) := fun m u hu => by
    rw [← integral_finsetSum t (f := fun c x => χ c x * u x) fun c hc =>
      integrable_of_continuous m ((hχ c hc).1.continuous.mul hu)]
    simp only [← Finset.sum_mul, hsum, one_mul]
  rw [hdec g f₀ hf₀]
  refine (tendsto_finsetSum t fun c hc => ?_).congr'
    (hf.mono fun k hk => (hdec (h k) (f k) hk).symm)
  obtain ⟨hχc, -, hsupp⟩ := hχ c hc
  set e := chartAt (EuclideanSpace ℝ (Fin n)) c
  have he := chart_mem_atlas (EuclideanSpace ℝ (Fin n)) c
  set K := e '' tsupport (χ c)
  have hK : IsCompact K :=
    ((isClosed_tsupport _).isCompact).image_of_continuousOn (e.continuousOn.mono hsupp)
  have hKe : K ⊆ e.target := image_subset_iff.2 fun x hx => e.map_source (hsupp hx)
  have hmet : ∀ m : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : H => TangentSpace (𝓡 n) x),
      IsMetricOn (chartMetric m.inner e) e.target := fun m => isMetricOn_chartMetric m he
  set I : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : H => TangentSpace (𝓡 n) x) → (H → ℝ) → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun m u y => Coord.volDensity (chartMetric m.inner e) y * (χ c (e.symm y) * u (e.symm y))
  have hval : ∀ m u, Continuous u →
      ∫ x, χ c x * u x ∂(Riemannian.volumeMeasure m) = ∫ y in K, I m u y := fun m u hu => by
    rw [integral_eq_setIntegral_chart m he (f := fun x => χ c x * u x) (hχc.continuous.mul hu)
      fun x hx =>
      hsupp (subset_tsupport _ fun h0 => hx (by simp [h0]))]
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero e.open_target.measurableSet hKe
      fun y hy => ?_
    have h0 : χ c (e.symm y) = 0 := by_contra fun h0 => hy.2
      ⟨e.symm y, subset_tsupport _ h0, e.right_inv hy.1⟩
    show _ * (χ c (e.symm y) * _) = 0
    rw [h0]
    ring
  have hint : ∀ m u, Continuous u → IntegrableOn (I m u) K := fun m u hu =>
    (((Coord.contDiffOn_volDensity (hmet m)).continuousOn.mul
      ((hχc.continuous.mul hu).comp_continuousOn e.continuousOn_symm)).mono hKe).integrableOn_compact hK
  have hunif : TendstoUniformlyOn (fun k => I (h k) (f k)) (I g f₀) l K := by
    refine (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).1 fun u hu y hy => ?_
    obtain ⟨V, hV, hyV, -, -, hd⟩ :=
      Coord.tendstoNear_mul (Coord.tendstoNear_volDensity (hmet g) (hKe hy) (hconv e he y (hKe hy)))
        (Coord.tendstoNear_mul (SmoothConvergence.tendstoNear_const e.open_target (hKe hy)
          (contDiffOn_comp_symm he hχc)) (hfconv e he y (hKe hy)))
    obtain ⟨ε, hε, hεu⟩ := Metric.mem_uniformity_dist.1 hu
    refine ⟨V, nhdsWithin_le_nhds (hV.mem_nhds hyV), ?_⟩
    filter_upwards [(hd 0).eventually_norm_sub_lt hε] with k hk z hz
    exact hεu (by rw [dist_comm, dist_eq_norm]; exact hk z hz)
  rw [hval g f₀ hf₀]
  refine Tendsto.congr' (hf.mono fun k hk => (hval (h k) (f k) hk).symm) ?_
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 hunif (ε / (volume.real K + 1)) (by positivity),
    hf] with k hk hkc
  rw [dist_eq_norm, ← integral_sub (hint (h k) (f k) hkc) (hint g f₀ hf₀)]
  refine lt_of_le_of_lt (norm_setIntegral_le_of_norm_le_const hK.measure_lt_top
    fun y hy => (by rw [← dist_eq_norm, dist_comm]; exact (hk y hy).le)) ?_
  rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
  exact mul_lt_mul_of_pos_left (lt_add_one _) hε

end Integral

section Surface

/-- The defect of the Hessian in a chart, without its tensor form. -/
theorem hessDefect_symm {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] [IsManifold (𝓡 2) ∞ M]
    {g : ContMDiffRiemannianMetric (𝓡 2) ∞ (EuclideanSpace ℝ (Fin 2))
      (fun x : M => TangentSpace (𝓡 2) x)} (hpos : ∀ x, 0 < scal g x)
    {e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 2))}
    (he : e ∈ atlas (EuclideanSpace ℝ (Fin 2)) M) {y : EuclideanSpace ℝ (Fin 2)}
    (hy : y ∈ e.target) :
    let m := chartMetric g.inner e
    let L := Real.log ∘ Coord.scal m
    hessDefect g (e.symm y) = Coord.lap m (Coord.gradInner m L L) y
      - 2 * Coord.gradInner m L (Coord.lap m L) y - Coord.scal m y * Coord.gradInner m L L y
      - Coord.lap m L y * Coord.lap m L y := by
  intro m L
  have hL := contMDiff_log_scal hpos
  have hLeq : ∀ z ∈ e.target, (Real.log ∘ scal g) (e.symm z) = L z := fun z hz =>
    log_scal_symm he hz
  have hlap : ∀ z ∈ e.target, lap g (Real.log ∘ scal g) (e.symm z) = Coord.lap m L z :=
    fun z hz => lap_symm_eq g he hL hLeq hz
  have hP : ∀ z ∈ e.target, gradInner g (Real.log ∘ scal g) (Real.log ∘ scal g) (e.symm z) =
      Coord.gradInner m L L z := fun z hz => gradInner_symm_eq g he hL hLeq hL hLeq hz
  rw [hessDefect, lap_symm_eq g he (contMDiff_gradInner g hL hL) hP hy,
    gradInner_symm_eq g he hL hLeq (contMDiff_lap g hL) hlap hy, hP y hy, hlap y hy,
    scal_eq g he (e.map_target hy), e.right_inv hy, sq]

variable {H : Type*} [TopologicalSpace H] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) H]
  [IsManifold (𝓡 2) ∞ H] [CompactSpace H] [T2Space H] [MeasurableSpace H] [BorelSpace H]
  {ι : Type*} {l : Filter ι}
  {h : ι → ContMDiffRiemannianMetric (𝓡 2) ∞ (EuclideanSpace ℝ (Fin 2))
    (fun x : H => TangentSpace (𝓡 2) x)}
  {g : ContMDiffRiemannianMetric (𝓡 2) ∞ (EuclideanSpace ℝ (Fin 2))
    (fun x : H => TangentSpace (𝓡 2) x)}

/-- **The functionals of the entropy are continuous** at closed surfaces of positive curvature. -/
theorem tendsto_surfaceFunctionals (hpos : ∀ x, 0 < scal g x)
    (hconv : ∀ e ∈ atlas (EuclideanSpace ℝ (Fin 2)) H, ∀ y ∈ e.target,
      TendstoNear l (fun k => chartMetric (h k).inner e) (chartMetric g.inner e) y) :
    Tendsto (fun k => (Riemannian.volumeMeasure (h k)).real univ) l
        (𝓝 ((Riemannian.volumeMeasure g).real univ)) ∧
      Tendsto (fun k => ∫ x, scal (h k) x ∂(Riemannian.volumeMeasure (h k))) l
        (𝓝 (∫ x, scal g x ∂(Riemannian.volumeMeasure g))) ∧
      Tendsto (fun k => ∫ x, scal (h k) x * Real.log (scal (h k) x)
          ∂(Riemannian.volumeMeasure (h k))) l
        (𝓝 (∫ x, scal g x * Real.log (scal g x) ∂(Riemannian.volumeMeasure g))) ∧
      Tendsto (fun k => ∫ x, scal (h k) x * surfaceHarnack (h k) x
          ∂(Riemannian.volumeMeasure (h k))) l
        (𝓝 (∫ x, scal g x * surfaceHarnack g x ∂(Riemannian.volumeMeasure g))) ∧
      Tendsto (fun k => ∫ x, scal (h k) x * surfaceHarnack (h k) x ^ 2
          ∂(Riemannian.volumeMeasure (h k))) l
        (𝓝 (∫ x, scal g x * surfaceHarnack g x ^ 2 ∂(Riemannian.volumeMeasure g))) ∧
      Tendsto (fun k => ∫ x, scal (h k) x * hessDefect (h k) x
          ∂(Riemannian.volumeMeasure (h k))) l
        (𝓝 (∫ x, scal g x * hessDefect g x ∂(Riemannian.volumeMeasure g))) := by
  have hev := eventually_scal_pos hconv hpos
  have hL := contMDiff_log_scal hpos
  have hR : ∀ e ∈ atlas (EuclideanSpace ℝ (Fin 2)) H, ∀ y ∈ e.target,
      TendstoNear l (fun k => scal (h k) ∘ e.symm) (scal g ∘ e.symm) y := fun e he y hy => by
    refine (Coord.tendstoNear_scal (hconv e he y hy)
      (Eventually.of_forall fun k => isMetricOn_chartMetric (h k) he)
      (isMetricOn_chartMetric g he) hy).congr (e.open_target.mem_nhds hy)
      (Eventually.of_forall fun k z hz => ?_) fun z hz => ?_ <;>
    rw [Function.comp_apply, scal_eq _ he (e.map_target hz), e.right_inv hz]
  have hP : ∀ e ∈ atlas (EuclideanSpace ℝ (Fin 2)) H, ∀ y ∈ e.target,
      TendstoNear l (fun k => Real.log ∘ Coord.scal (chartMetric (h k).inner e))
        (Real.log ∘ Coord.scal (chartMetric g.inner e)) y := fun e he y hy =>
    Coord.tendstoNear_log_scal (Eventually.of_forall fun k => isMetricOn_chartMetric (h k) he)
      (isMetricOn_chartMetric g he) hy (hconv e he y hy) (by
        have := hpos (e.symm y)
        rwa [scal_eq g he (e.map_target hy), e.right_inv hy] at this)
  have hLog : ∀ e ∈ atlas (EuclideanSpace ℝ (Fin 2)) H, ∀ y ∈ e.target,
      TendstoNear l (fun k => (fun x => Real.log (scal (h k) x)) ∘ e.symm)
        ((fun x => Real.log (scal g x)) ∘ e.symm) y := fun e he y hy =>
    (hP e he y hy).congr (e.open_target.mem_nhds hy)
      (Eventually.of_forall fun k z hz => log_scal_symm he hz) fun z hz => log_scal_symm he hz
  have hQ : ∀ e ∈ atlas (EuclideanSpace ℝ (Fin 2)) H, ∀ y ∈ e.target,
      TendstoNear l (fun k => surfaceHarnack (h k) ∘ e.symm) (surfaceHarnack g ∘ e.symm) y :=
    fun e he y hy => by
    have hm := Eventually.of_forall (f := l) fun k => isMetricOn_chartMetric (h k) he
    have hg := isMetricOn_chartMetric g he
    refine (Coord.tendstoNear_add (Coord.tendstoNear_lap hm hg hy (hconv e he y hy) (hP e he y hy))
      (Coord.tendstoNear_scal (hconv e he y hy) hm hg hy)).congr (e.open_target.mem_nhds hy)
      (hev.mono fun k hk z hz => ?_) fun z hz => ?_
    · exact surfaceHarnack_symm hk he hz
    · exact surfaceHarnack_symm hpos he hz
  have hE : ∀ e ∈ atlas (EuclideanSpace ℝ (Fin 2)) H, ∀ y ∈ e.target,
      TendstoNear l (fun k => hessDefect (h k) ∘ e.symm) (hessDefect g ∘ e.symm) y :=
    fun e he y hy => by
    have hm := Eventually.of_forall (f := l) fun k => isMetricOn_chartMetric (h k) he
    have hg := isMetricOn_chartMetric g he
    have hc := hconv e he y hy
    have hl := Coord.tendstoNear_lap hm hg hy hc (hP e he y hy)
    have hgi := Coord.tendstoNear_gradInner hg hy hc (hP e he y hy) (hP e he y hy)
    have two : TendstoNear l (fun _ _ => (2 : ℝ)) (fun _ => (2 : ℝ)) y :=
      SmoothConvergence.tendstoNear_const isOpen_univ (mem_univ y) contDiffOn_const
    refine (Coord.tendstoNear_sub (Coord.tendstoNear_sub (Coord.tendstoNear_sub
      (Coord.tendstoNear_lap hm hg hy hc hgi)
      (Coord.tendstoNear_mul two (Coord.tendstoNear_gradInner hg hy hc (hP e he y hy) hl)))
      (Coord.tendstoNear_mul (Coord.tendstoNear_scal hc hm hg hy) hgi))
      (Coord.tendstoNear_mul hl hl)).congr (e.open_target.mem_nhds hy) ?_ ?_
    · filter_upwards [hev] with k hk z hz
      exact hessDefect_symm hk he hz
    · exact fun z hz => hessDefect_symm hpos he hz
  have hRc := (contMDiff_scal g).continuous
  have hQc := (contMDiff_surfaceHarnack hpos).continuous
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using tendsto_integral_of_tendstoNear hconv (f := fun _ _ => (1 : ℝ))
      (f₀ := fun _ => 1) (Eventually.of_forall fun _ => continuous_const) continuous_const
      fun e he y hy => SmoothConvergence.tendstoNear_const e.open_target hy contDiffOn_const
  · exact tendsto_integral_of_tendstoNear hconv
      (Eventually.of_forall fun k => (contMDiff_scal (h k)).continuous) hRc hR
  · exact tendsto_integral_of_tendstoNear hconv
      (hev.mono fun k hk => (contMDiff_scal (h k)).continuous.mul
        (contMDiff_log_scal hk).continuous) (hRc.mul hL.continuous)
      fun e he y hy => Coord.tendstoNear_mul (hR e he y hy) (hLog e he y hy)
  · exact tendsto_integral_of_tendstoNear hconv
      (hev.mono fun k hk => (contMDiff_scal (h k)).continuous.mul
        (contMDiff_surfaceHarnack hk).continuous) (hRc.mul hQc)
      fun e he y hy => Coord.tendstoNear_mul (hR e he y hy) (hQ e he y hy)
  · exact tendsto_integral_of_tendstoNear hconv
      (hev.mono fun k hk => (contMDiff_scal (h k)).continuous.mul
        ((contMDiff_surfaceHarnack hk).continuous.pow 2)) (hRc.mul (hQc.pow 2))
      fun e he y hy => by
        simpa only [Function.comp_def, sq] using
          Coord.tendstoNear_mul (hR e he y hy)
            (Coord.tendstoNear_mul (hQ e he y hy) (hQ e he y hy))
  · exact tendsto_integral_of_tendstoNear hconv
      (hev.mono fun k hk => (contMDiff_scal (h k)).continuous.mul
        (contMDiff_hessDefect hk).continuous) (hRc.mul (contMDiff_hessDefect hpos).continuous)
      fun e he y hy => Coord.tendstoNear_mul (hR e he y hy) (hE e he y hy)

end Surface

end Global

end Riemannian
